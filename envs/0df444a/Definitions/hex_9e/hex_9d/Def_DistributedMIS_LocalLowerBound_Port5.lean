-- Prove2me | Definitions.hex_9e.hex_9d.Def_DistributedMIS_LocalLowerBound_Port5
-- name    : DistributedMIS_LocalLowerBound_Port5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:40:10.88373+00:00
-- url     : https://prove2.me/theorems/9e9d1de8-cfd5-4daa-ad0a-9bf94fdaaf01
-- title:
--   MIS LOCAL lower bound library, part 5 of 5
-- statement:
--   Part 5 of 5 of a machine-checked library proving the randomized LOCAL lower bound for maximal independent set of Seri Khoury and Aaron Schild, *No Truly Sublogarithmic-Round Algorithm for Distributed MIS in the LOCAL Model*: every randomized LOCAL algorithm that outputs an MIS with probability at least $\sigma$ needs
--
--   $$
--   T \ge \frac{\sigma}{100000}\cdot\frac{\log n}{\log\log n}
--   $$
--
--   rounds on all sufficiently large $n$.
--
--   The library is a port, to Lean 4.33 and Mathlib 0df444a, of the authors' Lean 4 development of the paper (modules `MISLocal.*`), followed by a bridge (`MISBridge.*`) to the platform's `LocalProgram` model. It covers finite probability spaces, entropy and conflict budgets, the occupancy bound, tree geometry of regular skeletons, clique blowups with random bipartite edges, tentative identifiers, the repaired simulation and the finite LOCAL obstruction. The modules in this part, in dependency order: LocalBallCounts, ExtractedCollisions, ConcreteOccupancyReduction, InfiniteTapes, BlowupIDCompletion, MatrixUnitProbability, FairBitProjection, FairRowDomination, CliqueDomination, ConcreteFiniteObstruction, EmbeddedLocalExecution, LocalGraphRealization, SuccessObstruction, LocalSizeObstruction, Bridge.LocalSize, Bridge.Translate, Bridge.Params, PrefixTree, FiniteTreePermutations, FiniteRegularSkeleton, PowerSizeParameters, Bridge.Final.
--
--   Each part imports the previous one. Part 5 ends with `MISBridge.main_lower_bound`, which is exactly the mission's main theorem.
--
--   **Formalization Note** The parts are published as definition units only for packaging reasons. Every unit is sorry-free and every lemma in it is fully proved.
-- source:
--   Mission source paper (LOCAL MIS lower bound), port of the authors' Lean development

import Definitions.hex_53.hex_4e.Def_DistributedMIS_LocalLowerBound_Port4
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
def ballFinset (t : ℕ) (v : V) : Finset V := Finset.univ.filter (InBall G t v)
omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp] theorem mem_ballFinset (t : ℕ) (v w : V) :
    w ∈ ballFinset G t v ↔ InBall G t v w := by simp [ballFinset]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem ballFinset_zero (v : V) : ballFinset G 0 v = {v} := by
  ext w; simp [InBall]
theorem ballFinset_succ (t : ℕ) (v : V) :
    ballFinset G (t+1) v = insert v ((G.neighborFinset v).biUnion (ballFinset G t)) := by
  ext w
  simp [InBall]
theorem ballFinset_card_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (t : ℕ) (v : V) :
    (ballFinset G t v).card ≤ (D+1)^t := by
  induction t generalizing v with
  | zero => simp [ballFinset_zero G v]
  | succ t ih =>
    rw [ballFinset_succ G t v]
    have hsum : (∑ w ∈ G.neighborFinset v, (ballFinset G t w).card) ≤ D*(D+1)^t := by
      calc
        _ ≤ ∑ _w ∈ G.neighborFinset v, (D+1)^t := Finset.sum_le_sum (fun w _ => ih w)
        _ = G.degree v * (D+1)^t := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (hD v)
    have hp : 1 ≤ (D+1)^t := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ ((G.neighborFinset v).biUnion (ballFinset G t)).card+1 := Finset.card_insert_le _ _
      _ ≤ D*(D+1)^t+1 := Nat.add_le_add_right ((Finset.card_biUnion_le).trans hsum) _
      _ ≤ (D+1)^(t+1) := by rw [pow_succ]; nlinarith
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem cliqueBall_card {k t : ℕ} (v : V) :
    Fintype.card {z : V × Fin k // InBall G t v z.1} = (ballFinset G t v).card*k := by
  let e : {z : V × Fin k // InBall G t v z.1} ≃
      {w : V // w ∈ ballFinset G t v} × Fin k :=
    { toFun z := (⟨z.val.1,(mem_ballFinset G t v z.val.1).mpr z.property⟩,z.val.2)
      invFun z := ⟨(z.1.val,z.2),(mem_ballFinset G t v z.1.val).mp z.1.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def coordinateDifference {I A : Type*} [AddCommGroup A] (i j : I) : (I → A) →+ A where
  toFun x := x i-x j
  map_zero' := by simp
  map_add' := by intros; simp; abel
theorem coordinateDifference_surjective {I A : Type*} [AddCommGroup A]
    {i j : I} (hij : i ≠ j) : Function.Surjective (coordinateDifference (A := A) i j) := by
  intro a
  refine ⟨Function.update (fun _ => 0) i a,?_⟩
  simp [coordinateDifference,hij.symm]
namespace FiniteProb
theorem uniform_point {A : Type*} [Fintype A] [Nonempty A] (a : A) :
    (uniform A).prob (fun x => x = a) = (Fintype.card A : ℝ)⁻¹ := by
  simp [prob,expect,uniform,bit]
theorem uniform_group_collision {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq I] [AddCommGroup A] {i j : I} (hij : i ≠ j) :
    (uniform (I → A)).prob (fun x => x i = x j) = (Fintype.card A : ℝ)⁻¹ := by
  have hd := uniform_map_surjective_addHom (coordinateDifference (A := A) i j)
    (coordinateDifference_surjective hij)
  have hp := congrArg (fun μ : FiniteProb A => μ.prob (fun a => a = 0)) hd
  try dsimp only at hp
  rw [prob_map,uniform_point] at hp
  simpa only [coordinateDifference,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_eq_zero] using hp
theorem uniform_identifier_collision {I : Type*} [Fintype I] [DecidableEq I] (b : ℕ)
    {i j : I} (hij : i ≠ j) :
    (uniform (I → Fin (2^b))).prob (fun x => x i = x j) = 1/(2^b : ℕ) := by
  have hm := uniform_map_equiv (wordsIdentifierEquiv (X := I) b)
  have hp := congrArg (fun μ : FiniteProb (I → Fin (2^b)) => μ.prob (fun x => x i = x j)) hm
  try dsimp only at hp
  rw [prob_map] at hp
  have he (x : I → Fin b → ZMod 2) :
      wordsIdentifierEquiv b x i = wordsIdentifierEquiv b x j ↔ x i = x j :=
    (wordIdentifierEquiv b).injective.eq_iff
  rw [prob_congr _ he,uniform_group_collision hij] at hp
  rw [← hp]
  simp [ZMod.card,one_div]
end FiniteProb
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
theorem extractedIdentifier_collision (hdegree : ∀ v, 0 < G.degree v)
    {x y : V × Fin (2*m)} (hxy : x ≠ y) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m)))).prob
      (fun M => extractedIdentifiers G pack M x = extractedIdentifiers G pack M y) = 1/(2^b : ℕ) := by
  have hp := congrArg (fun μ : FiniteProb ((V × Fin (2*m)) → Fin (2^b)) =>
    μ.prob (fun ids => ids x = ids y)) (extractedIdentifiers_jointly_uniform G pack hdegree)
  try dsimp only at hp
  rw [FiniteProb.prob_map,FiniteProb.uniform_identifier_collision b hxy] at hp
  exact hp
theorem extracted_local_collision_bound (hdegree : ∀ v, 0 < G.degree v)
    (t : ℕ) (root : V) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m)))).prob
      (fun M => ¬Set.InjOn (extractedIdentifiers G pack M) {z | InBall G t root z.1}) ≤
      ((ballFinset G t root).card*(2*m) : ℕ) *
        (((ballFinset G t root).card*(2*m) : ℕ) - (1:ℝ)) / (2^b : ℕ) := by
  let I := {z : V × Fin (2*m) // InBall G t root z.1}
  have hn : 0 < 2^b := by positivity
  have hi := local_collision_bound
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin (2*m) × Fin (2*m))))
    (fun i : I => fun M => extractedIdentifiers G pack M i.val) (2^b) hn
    (fun i j hij => by
      rw [extractedIdentifier_collision G pack hdegree (fun h => hij (Subtype.ext h))]
      have hp : (0:ℝ) < (2^b : ℕ) := by positivity
      exact div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) hp.le)
  have he (M : G.edgeSet → EdgeMatrix (2*m)) :
      Function.Injective (fun i : I => extractedIdentifiers G pack M i.val) ↔
        Set.InjOn (extractedIdentifiers G pack M) {z | InBall G t root z.1} := by
    constructor
    · intro h x hx y hy hxy
      exact congrArg Subtype.val (h (show extractedIdentifiers G pack M (⟨x,hx⟩ : I) =
        extractedIdentifiers G pack M (⟨y,hy⟩ : I) from hxy))
    · intro h x y hxy
      exact Subtype.ext (h x.property y.property hxy)
  rw [FiniteProb.prob_congr _ (fun M => not_congr (he M)),cliqueBall_card G root] at hi
  exact hi
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    {Tape State : Type*} (A : UniformLocalProtocol (2^b) Tape State)
    (W : Fin (2^b) → Tape) (T : ℕ)
theorem localAnonymousRule_noConflict (e : G.edgeSet)
    (ω : ∀ i, matrixPrivateType G (2*m) (fun _ => Unit) i) :
    ¬selectedConflict (fun M a b => M (a,b)=true)
      (ω (Sum.inl e),runAnonymous G (localAnonymousRule pack A W T) (T+3) (edgeLeft G e) ω,
        runAnonymous G (localAnonymousRule pack A W T) (T+3) (edgeRight G e) ω) := by
  rw [localAnonymousRule_representation G pack A W T ω (edgeLeft G e),
    localAnonymousRule_representation G pack A W T ω (edgeRight G e),
    snapshotCandidates_root_irrelevant G pack A W T (fun i => ω (Sum.inl i)) (edgeRight G e) (edgeLeft G e)]
  exact repairedLabel_noConflict G _ _ e
variable [Nonempty V]
theorem concrete_fixed_table_occupancy {d : ℕ}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (T+3))).IsTree) (e : G.edgeSet)
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ 2*m)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log ((2*m:ℕ):ℝ))
    (hupper : Real.log ((2*m:ℕ):ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (FiniteProb.pi (matrixPrivateProbability G (2*m) (fun _ => FiniteProb.uniform Unit))).prob
      (fun ω => Occupies (vertexClique (edgeLeft G e))
        (repair (cliqueBlowup G (fun i => ω (Sum.inl i)))
          (snapshotCandidates pack A W T
            (fullEdgeSnapshot G (fun i => ω (Sum.inl i)) (edgeLeft G e))))) ≤
      occupancyCap (T+3) ((d+1:ℕ):ℝ) := by
  have hz : (FiniteProb.pi (matrixPrivateProbability G (2*m) (fun _ => FiniteProb.uniform Unit))).prob
      (fun ω => selectedConflict (fun M a b => M (a,b)=true)
        (ω (Sum.inl e),runAnonymous G (localAnonymousRule pack A W T) (T+3) (edgeLeft G e) ω,
          runAnonymous G (localAnonymousRule pack A W T) (T+3) (edgeRight G e) ω)) = 0 := by
    simp only [FiniteProb.prob,FiniteProb.expect,bit,
      if_neg (localAnonymousRule_noConflict G pack A W T e _),mul_zero,Finset.sum_const_zero]
  have h := anonymous_graph_occupancy G (n := T+2) hreg ht (FiniteProb.uniform Unit)
    (localAnonymousRule pack A W T) e hz hD hk hlower hupper
  rw [FiniteProb.prob_congr _ (fun ω => by
    rw [localAnonymousRule_representation G pack A W T ω (edgeLeft G e),
      repairedLabel_occupies G (fun i => ω (Sum.inl i))])] at h
  exact h
end TreeGeometry
end
end MISLocal
end
section
open MeasureTheory
namespace MISLocal
noncomputable section
theorem tape_reindex_measurePreserving {V ID Tape : Type*}
    [Fintype V] [Fintype ID] [MeasurableSpace Tape]
    (ρ : Measure Tape) [IsProbabilityMeasure ρ] (ids : V ≃ ID) :
    MeasurePreserving (reindexTapes (Tape := Tape) ids)
      (Measure.pi (fun _ : ID => ρ)) (Measure.pi (fun _ : V => ρ)) := by
  convert measurePreserving_piCongrLeft (fun _ : V => ρ) ids.symm using 1
  funext W v
  simp [reindexTapes, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    Equiv.piCongrLeft']
theorem graph_dependent_tape_reindex {Ω V ID Tape : Type*}
    [Fintype V] [Fintype ID] [MeasurableSpace Tape]
    (ρ : Measure Tape) [IsProbabilityMeasure ρ] (ids : Ω → V ≃ ID) (g : Ω) :
    (Measure.pi (fun _ : ID => ρ)).map (reindexTapes (Tape := Tape) (ids g)) =
      Measure.pi (fun _ : V => ρ) :=
  (tape_reindex_measurePreserving ρ (ids g)).map_eq
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
def completeVertexIDs {X : Type*} {n : ℕ} (enumeration : X ≃ Fin n)
    (U : Set X) (ids : X → Fin n) : X ≃ Fin n :=
  enumeration.trans (completeIDs {i | enumeration.symm i ∈ U}
    (fun i => ids (enumeration.symm i)))
theorem completeVertexIDs_agrees {X : Type*} {n : ℕ} (enumeration : X ≃ Fin n)
    (U : Set X) (ids : X → Fin n) (hinj : Set.InjOn ids U) (x : X) (hx : x ∈ U) :
    completeVertexIDs enumeration U ids x = ids x := by
  have hi : Set.InjOn (fun i => ids (enumeration.symm i)) {i | enumeration.symm i ∈ U} := by
    intro i hi j hj hij
    exact enumeration.symm.injective (hinj hi hj hij)
  change completeIDs _ _ (enumeration x) = _
  have ha := completeIDs_agrees {i | enumeration.symm i ∈ U}
    (fun i => ids (enumeration.symm i)) hi (enumeration x) (by simpa using hx)
  simpa only [enumeration.symm_apply_apply] using ha
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {m b : ℕ} (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (enumeration : (V × Fin (2*m)) ≃ Fin (2^b))
    {Tape State : Type*} (A : UniformLocalProtocol (2^b) Tape State)
    (W : Fin (2^b) → Tape) (T : ℕ)
def locallyUniqueIDs (root : V) (M : G.edgeSet → EdgeMatrix (2*m)) : Prop :=
  Set.InjOn (extractedIdentifiers G pack M) {z | InBall G (T+2) root z.1}
def completedBlowupIDs (root : V) (M : G.edgeSet → EdgeMatrix (2*m)) :
    (V × Fin (2*m)) ≃ Fin (2^b) :=
  completeVertexIDs enumeration {z | InBall G (T+2) root z.1} (extractedIdentifiers G pack M)
omit [DecidableEq V] in
theorem completedBlowupIDs_agrees (root : V) (M : G.edgeSet → EdgeMatrix (2*m))
    (h : locallyUniqueIDs G pack T root M) (z : V × Fin (2*m))
    (hz : InBall G (T+2) root z.1) :
    completedBlowupIDs G pack enumeration T root M z = extractedIdentifiers G pack M z :=
  completeVertexIDs_agrees enumeration _ _ h z hz
theorem completed_candidate_simulation (root : V) (M : G.edgeSet → EdgeMatrix (2*m))
    (h : locallyUniqueIDs G pack T root M) (z : V × Fin (2*m))
    (hz : InBall G 1 root z.1) :
    z ∈ snapshotCandidates pack A W T (fullEdgeSnapshot G M root) ↔
      z ∈ A.candidates (cliqueBlowup G M)
        (completedBlowupIDs G pack enumeration T root M) W T := by
  have hc (u : V × Fin (2*m)) (hu : InBall G (T+1) z.1 u.1) :
      InBall G (T+2) root u.1 := by
    simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using inBall_trans G hz hu
  have hu : snapshotUnique pack T (fullEdgeSnapshot G M root) z.1 := by
    unfold snapshotUnique
    rw [fullSnapshotIdentifiers G pack M root,fullSnapshotSkeleton G M root]
    exact fun u huu v hvv huv => h (hc u huu) (hc v hvv) huv
  change (_ ∧ _) ↔ _
  simp only [hu,true_and]
  rw [fullSnapshotIdentifiers G pack M root,fullSnapshotBlowup G M root]
  apply A.candidates_local
  intro u huu
  exact (completedBlowupIDs_agrees G pack enumeration T root M h u
    (hc u (blowup_ball_skeleton G M (T+1) z u huu))).symm
end TreeGeometry
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
def matrixUnitEquiv : (G.edgeSet → EdgeMatrix k) ≃
    (∀ i, matrixPrivateType G k (fun _ => Unit) i) where
  toFun M i := match i with
    | Sum.inl e => M e
    | Sum.inr _ => ()
  invFun ω e := ω (Sum.inl e)
  left_inv M := rfl
  right_inv ω := by
    funext i
    cases i with
    | inl e => rfl
    | inr v => exact @Subsingleton.elim Unit _ _ _
theorem matrixUnitProbability_map :
    (FiniteProb.pi (matrixPrivateProbability G k (fun _ => FiniteProb.uniform Unit))).map
      (matrixUnitEquiv G k).symm =
      FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin k × Fin k)) := by
  ext M
  rw [FiniteProb.map_equiv_weight]
  change (∏ i : G.edgeSet ⊕ V,
    (matrixPrivateProbability G k (fun _ => FiniteProb.uniform Unit) i).weight
      (matrixUnitEquiv G k M i)) = _
  rw [Fintype.prod_sum_type]
  simp only [matrixPrivateProbability,FiniteProb.sumProb,matrixUnitEquiv,Equiv.coe_fn_mk,
    Sum.elim_inl,Sum.elim_inr,FiniteProb.uniform,Fintype.card_unit,Nat.cast_one,inv_one,
    Finset.prod_const_one,mul_one]
  rfl
theorem matrixUnitProbability_prob (P : (G.edgeSet → EdgeMatrix k) → Prop) :
    (FiniteProb.pi (matrixPrivateProbability G k (fun _ => FiniteProb.uniform Unit))).prob
      (fun ω => P (fun e => ω (Sum.inl e))) =
      (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin k × Fin k))).prob P := by
  have h := congrArg (fun μ : FiniteProb (G.edgeSet → EdgeMatrix k) => μ.prob P)
    (matrixUnitProbability_map G k)
  try dsimp only at h
  rw [FiniteProb.prob_map] at h
  exact h
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
def bitVectorGroupEquiv (I : Type*) : (I → Bool) ≃ (I → ZMod 2) :=
  Equiv.piCongrRight (fun _ => bitGroupEquiv)
def coordinateRestriction {I J : Type*} (f : I ↪ J) : (J → ZMod 2) →+ (I → ZMod 2) where
  toFun x i := x (f i)
  map_zero' := rfl
  map_add' _ _ := rfl
theorem coordinateRestriction_surjective {I J : Type*} (f : I ↪ J) :
    Function.Surjective (coordinateRestriction f) := by
  intro x
  refine ⟨Function.extend f x (fun _ => 0),?_⟩
  funext i
  exact f.injective.extend_apply x (fun _ => 0) i
namespace FiniteProb
theorem fairBits_map_restriction {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (f : I ↪ J) :
    (fairBits J).map (fun x => fun i => x (f i)) = fairBits I := by
  have hJ : fairBits J = uniform (J → Bool) := pi_uniform
  have hI : fairBits I = uniform (I → Bool) := pi_uniform
  rw [hJ,hI]
  calc
    _ = (((uniform (J → Bool)).map (bitVectorGroupEquiv J)).map
        (coordinateRestriction f)).map (bitVectorGroupEquiv I).symm := by
      rw [map_comp,map_comp]
      congr 1
      funext x i
      exact (bitGroupEquiv.symm_apply_apply (x (f i))).symm
    _ = _ := by
      rw [uniform_map_equiv,uniform_map_surjective_addHom _ (coordinateRestriction_surjective f),
        uniform_map_equiv]
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
namespace FiniteProb
def curryBitEquiv (A B : Type*) : ((A × B) → Bool) ≃ (A → B → Bool) where
  toFun x a b := x (a,b)
  invFun x p := x p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
theorem fairBits_row_hit {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    (fairBits (A × B)).prob (fun x => ∀ a, ∃ b, x (a,b) = true) =
      (1-(2:ℝ)^(-(Fintype.card B:ℤ)))^(Fintype.card A) := by
  have hfalse : (fairBits B).prob (fun x => ∀ b, x b = false) =
      (2:ℝ)^(-(Fintype.card B:ℤ)) := by
    have he (x : B → Bool) : (∀ b, x b = false) ↔ x = fun _ => false := by
      constructor
      · exact fun h => funext h
      · intro h b; simp only [h]
    rw [prob_congr _ he]
    have hu : fairBits B = uniform (B → Bool) := pi_uniform
    rw [hu,uniform_point]
    simp [zpow_neg,Fintype.card_fun]
  have hrow : (fairBits B).prob (fun x => ∃ b, x b = true) =
      1-(2:ℝ)^(-(Fintype.card B:ℤ)) := by
    have he (x : B → Bool) : (∃ b, x b = true) ↔ ¬(∀ b, x b = false) := by
      simp only [not_forall,Bool.not_eq_false]
    rw [prob_congr _ he,prob_not,hfalse]
  have hm : (fairBits (A × B)).map (curryBitEquiv A B) = pi (fun _ : A => fairBits B) := by
    have huAB : fairBits (A × B) = uniform ((A × B) → Bool) := pi_uniform
    have huB : fairBits B = uniform (B → Bool) := pi_uniform
    rw [huAB,uniform_map_equiv,huB,pi_uniform]
  have he (x : A → B → Bool) : bit (∀ a, ∃ b, x a b = true) =
      ∏ a, bit (∃ b, x a b = true) := by
    by_cases h : ∀ a, ∃ b, x a b = true
    · simp [bit,h]
    · obtain ⟨a,ha⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [bit,ha])]
      simp [bit,h]
  have hp := congrArg (fun μ : FiniteProb (A → B → Bool) => μ.prob (fun x => ∀ a, ∃ b, x a b=true)) hm
  try dsimp only at hp
  rw [prob_map] at hp
  change (fairBits (A × B)).prob (fun x => ∀ a, ∃ b, x (a,b)=true) = _ at hp
  rw [hp]
  change (pi (fun _ : A => fairBits B)).expect (fun x => bit (∀ a, ∃ b, x a b=true)) = _
  rw [expect_congr _ he,expect_pi_prod (fun _ : A => fairBits B)
    (fun _ row => bit (∃ b, row b=true))]
  change (∏ _a : A, (fairBits B).prob (fun x => ∃ b, x b=true)) = _
  simp [hrow]
theorem fixed_domination_probability {A B J : Type*} [Fintype A] [Fintype B] [Fintype J]
    [DecidableEq A] [DecidableEq B] [DecidableEq J] (f : (A × B) ↪ J)
    {D : ℕ} (hB : Fintype.card B ≤ D) :
    (fairBits J).prob (fun x => ∀ a, ∃ b, x (f (a,b))=true) ≤
      Real.exp (-(Fintype.card A:ℝ)*(2:ℝ)^(-(D:ℤ))) := by
  have hm := fairBits_map_restriction f
  have hp := congrArg (fun μ : FiniteProb ((A × B) → Bool) =>
    μ.prob (fun x => ∀ a, ∃ b, x (a,b)=true)) hm
  try dsimp only at hp
  rw [prob_map,fairBits_row_hit] at hp
  rw [hp]
  have hq : (2:ℝ)^(-(D:ℤ)) ≤ (2:ℝ)^(-(Fintype.card B:ℤ)) := by
    apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    exact neg_le_neg (by exact_mod_cast hB)
  have hn : 0 ≤ 1-(2:ℝ)^(-(Fintype.card B:ℤ)) := by
    have hu : (2:ℝ)^(-(Fintype.card B:ℤ)) ≤ (2:ℝ)^(0:ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
    exact sub_nonneg.mpr (by simpa only [zpow_zero] using hu)
  have he : 1-(2:ℝ)^(-(Fintype.card B:ℤ)) ≤ Real.exp (-(2:ℝ)^(-(D:ℤ))) := by
    linarith [Real.add_one_le_exp (-(2:ℝ)^(-(D:ℤ)))]
  calc
    _ ≤ (Real.exp (-(2:ℝ)^(-(D:ℤ))))^(Fintype.card A) := pow_le_pow_left₀ hn he _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
end FiniteProb
end
end MISLocal
end
section
open scoped BigOperators Classical
namespace MISLocal
noncomputable section
def flatMatrixEquiv (E : Type*) (k : ℕ) :
    (E → EdgeMatrix k) ≃ ((E × (Fin k × Fin k)) → Bool) where
  toFun M z := M z.1 z.2
  invFun x e p := x (e,p)
  left_inv _ := rfl
  right_inv _ := rfl
namespace FiniteProb
theorem fairMatrices_map_flat {E : Type*} [Fintype E] [DecidableEq E] (k : ℕ) :
    (pi (fun _ : E => fairBits (Fin k × Fin k))).map (flatMatrixEquiv E k) =
      fairBits (E × (Fin k × Fin k)) := by
  have hmatrix : fairBits (Fin k × Fin k) = uniform (EdgeMatrix k) := pi_uniform
  have hflat : fairBits (E × (Fin k × Fin k)) = uniform ((E × (Fin k × Fin k)) → Bool) := pi_uniform
  rw [hmatrix,pi_uniform,uniform_map_equiv,hflat]
end FiniteProb
namespace TreeGeometry
variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
def neighborEdge (v : V) (w : G.neighborSet v) : G.edgeSet := ⟨s(v,w.val),w.property⟩
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem neighborEdge_ends (v : V) (w : G.neighborSet v) :
    (edgeLeft G (neighborEdge G v w) = v ∧ edgeRight G (neighborEdge G v w) = w.val) ∨
      (edgeLeft G (neighborEdge G v w) = w.val ∧ edgeRight G (neighborEdge G v w) = v) :=
  Sym2.eq_iff.mp (edge_endpoints G (neighborEdge G v w))
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem neighborEdge_injective (v : V) : Function.Injective (neighborEdge G v) := by
  intro w z h
  have he : s(v,w.val) = s(v,z.val) := congrArg Subtype.val h
  exact Subtype.ext (Sym2.congr_right.mp he)
def neighborPosition (v : V) (w : G.neighborSet v) (a b : Fin k) : Fin k × Fin k :=
  if edgeLeft G (neighborEdge G v w) = v then (a,b) else (b,a)
omit [Fintype V] [DecidableRel G.Adj] in
theorem adjacent_neighbor_entry (M : G.edgeSet → EdgeMatrix k) (v : V)
    (w : G.neighborSet v) (a b : Fin k)
    (h : (cliqueBlowup G M).Adj (v,a) (w.val,b)) :
    M (neighborEdge G v w) (neighborPosition G v w a b) = true := by
  rcases h with h | ⟨e,h⟩
  · exact False.elim (w.property.ne h.1)
  · have hi : edgeIncident (edgeLeft G) (edgeRight G) v e :=
      h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hw : edgeIncident (edgeLeft G) (edgeRight G) w.val e :=
      h.elim (fun h => Or.inr h.2.1) (fun h => Or.inl h.2.1)
    have he : e = neighborEdge G v w := Subtype.ext (edge_eq_of_incident G w.property.ne e hi hw)
    subst e
    rcases h with ⟨hl,_,hm⟩ | ⟨hr,hl,hm⟩
    · simpa [neighborPosition,hl] using hm
    · have hn : edgeLeft G (neighborEdge G v w) ≠ v := by
        intro heq
        exact (endpoint_adj G (neighborEdge G v w)).ne (heq.trans hr.symm)
      simpa [neighborPosition,hn] using hm
abbrev ActiveNeighbor {v : V} (f : G.neighborSet v → Option (Fin k)) :=
  {w : G.neighborSet v // ∃ b, f w = some b}
def activeLabel {v : V} (f : G.neighborSet v → Option (Fin k)) (w : ActiveNeighbor G f) : Fin k :=
  w.property.choose
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem activeLabel_spec {v : V} (f : G.neighborSet v → Option (Fin k)) (w : ActiveNeighbor G f) :
    f w.val = some (activeLabel G f w) := w.property.choose_spec
def neighborRowPosition {v : V} (f : G.neighborSet v → Option (Fin k))
    (z : Fin k × ActiveNeighbor G f) : G.edgeSet × (Fin k × Fin k) :=
  (neighborEdge G v z.2.val,neighborPosition G v z.2.val z.1 (activeLabel G f z.2))
omit [Fintype V] [DecidableRel G.Adj] in
theorem neighborRowPosition_injective {v : V} (f : G.neighborSet v → Option (Fin k)) :
    Function.Injective (neighborRowPosition G f) := by
  rintro ⟨a,w⟩ ⟨b,z⟩ h
  have he : neighborEdge G v w.val = neighborEdge G v z.val := congrArg Prod.fst h
  have hw : w = z := Subtype.ext ((neighborEdge_injective G v) he)
  subst z
  have hp := congrArg Prod.snd h
  change neighborPosition G v w.val a (activeLabel G f w) =
    neighborPosition G v w.val b (activeLabel G f w) at hp
  unfold neighborPosition at hp
  split_ifs at hp
  · have hab : a = b := congrArg (fun p : Fin k × Fin k => p.1) hp
    exact Prod.ext hab rfl
  · have hab : a = b := congrArg (fun p : Fin k × Fin k => p.2) hp
    exact Prod.ext hab rfl
def neighborRowEmbedding {v : V} (f : G.neighborSet v → Option (Fin k)) :
    (Fin k × ActiveNeighbor G f) ↪ (G.edgeSet × (Fin k × Fin k)) :=
  ⟨neighborRowPosition G f,neighborRowPosition_injective G f⟩
def choiceDominates {v : V} (f : G.neighborSet v → Option (Fin k))
    (M : G.edgeSet → EdgeMatrix k) : Prop :=
  ∀ a, ∃ w : ActiveNeighbor G f,
    M (neighborEdge G v w.val) (neighborPosition G v w.val a (activeLabel G f w)) = true
theorem choice_domination_probability (v : V) (f : G.neighborSet v → Option (Fin k)) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin k × Fin k))).prob
      (choiceDominates G f) ≤ Real.exp (-(k:ℝ)*(2:ℝ)^(-(G.degree v:ℤ))) := by
  have hc : Fintype.card (ActiveNeighbor G f) ≤ G.degree v := by
    have h := Fintype.card_le_of_injective (fun w : ActiveNeighbor G f => w.val) Subtype.val_injective
    simpa only [G.card_neighborSet_eq_degree] using h
  have h := FiniteProb.fixed_domination_probability (neighborRowEmbedding G f) hc
  have hm := FiniteProb.fairMatrices_map_flat (E := G.edgeSet) k
  have hp := congrArg (fun μ : FiniteProb ((G.edgeSet × (Fin k × Fin k)) → Bool) =>
    μ.prob (fun x => ∀ a, ∃ w : ActiveNeighbor G f, x (neighborRowEmbedding G f (a,w))=true)) hm
  try dsimp only at hp
  rw [FiniteProb.prob_map] at hp
  rw [← hp] at h
  simp only [Fintype.card_fin,neighborRowEmbedding,neighborRowPosition,flatMatrixEquiv,
    Equiv.coe_fn_mk,Function.Embedding.coeFn_mk] at h
  exact h
omit [Fintype V] [DecidableRel G.Adj] in
theorem external_domination_has_choice (M : G.edgeSet → EdgeMatrix k) (v : V)
    (h : ExternallyDominatable (cliqueBlowup G M) (vertexClique v)) :
    ∃ f : G.neighborSet v → Option (Fin k), choiceDominates G f M := by
  obtain ⟨S,hS,hdis,hdom⟩ := h
  let f : G.neighborSet v → Option (Fin k) := fun w => chooseLabel (fun b => (w.val,b) ∈ S)
  refine ⟨f,fun a => ?_⟩
  obtain ⟨⟨w,b⟩,hwb,hadj⟩ := hdom (v,a) rfl
  have hwv : w ≠ v := by
    intro he
    exact Set.disjoint_left.mp hdis (show (w,b) ∈ vertexClique v from he) hwb
  have hsk : G.Adj v w :=
    (blowup_adj_skeleton G M hadj).resolve_left (Ne.symm hwv)
  let wn : G.neighborSet v := ⟨w,hsk⟩
  have hf : f wn = some b := by
    change chooseLabel (fun c => (w,c) ∈ S) = some b
    unfold chooseLabel
    have hp : ∃ c, (w,c) ∈ S := ⟨b,hwb⟩
    rw [dif_pos hp]
    apply congrArg some
    have heq := clique_independent_at_most_one (cliqueBlowup G M)
      (vertexClique_isClique G M w) hS (show (w,hp.choose) ∈ vertexClique w from rfl)
      hp.choose_spec (show (w,b) ∈ vertexClique w from rfl) hwb
    exact congrArg Prod.snd heq
  let wa : ActiveNeighbor G f := ⟨wn,⟨b,hf⟩⟩
  refine ⟨wa,?_⟩
  have he : activeLabel G f wa = b := Option.some.inj ((activeLabel_spec G f wa).symm.trans hf)
  rw [he]
  exact adjacent_neighbor_entry G M v wn a b hadj
theorem external_domination_probability (v : V) :
    (FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin k × Fin k))).prob
      (fun M => ExternallyDominatable (cliqueBlowup G M) (vertexClique v)) ≤
      ((k+1:ℕ):ℝ)^(G.degree v) * Real.exp (-(k:ℝ)*(2:ℝ)^(-(G.degree v:ℤ))) := by
  let μ := FiniteProb.pi (fun _ : G.edgeSet => FiniteProb.fairBits (Fin k × Fin k))
  calc
    _ ≤ μ.prob (fun M => ∃ f : G.neighborSet v → Option (Fin k), choiceDominates G f M) :=
      μ.prob_mono (fun M h => external_domination_has_choice G M v h)
    _ ≤ ∑ f : G.neighborSet v → Option (Fin k), μ.prob (choiceDominates G f) :=
      μ.prob_exists_le_sum _
    _ ≤ ∑ _f : G.neighborSet v → Option (Fin k),
        Real.exp (-(k:ℝ)*(2:ℝ)^(-(G.degree v:ℤ))) :=
      Finset.sum_le_sum (fun f _ => choice_domination_probability G v f)
    _ = _ := by simp [Fintype.card_fun,G.card_neighborSet_eq_degree]
end TreeGeometry
end
end MISLocal
end
section
open MeasureTheory
open scoped Classical
namespace MISLocal
noncomputable section
theorem repaired_occupancy_measurable {X W : Type*} [Fintype X] [MeasurableSpace W]
    (G : SimpleGraph X) (C : Set X) (S : W → Set X)
    (hS : ∀ x, MeasurableSet {w | x ∈ S w}) :
    MeasurableSet {w | Occupies C (repair G (S w))} := by
  have hr (x : X) : MeasurableSet {w | x ∈ repair G (S w)} := by
    have hn (y : X) : MeasurableSet {w | G.Adj x y → y ∉ S w} := by
      by_cases hxy : G.Adj x y
      · convert (hS y).compl using 1
        ext w; simp [hxy]
      · convert MeasurableSet.univ using 1
        ext w; simp [hxy]
    have hi := (hS x).inter (MeasurableSet.iInter hn)
    have he : {w | x ∈ repair G (S w)} = {w | x ∈ S w} ∩ ⋂ y, {w | G.Adj x y → y ∉ S w} := by
      ext w; simp only [repair, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rw [he]; exact hi
  have hu := MeasurableSet.iUnion (fun x : X => (hr x).inter
    (show MeasurableSet {_w : W | x ∈ C} from by
      by_cases hx : x ∈ C
      · convert MeasurableSet.univ using 1; ext w; simp [hx]
      · convert MeasurableSet.empty using 1; ext w; simp [hx]))
  convert hu using 1
  ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x,hx,hr⟩; exact ⟨x,hr,hx⟩
  · rintro ⟨x,hr,hx⟩; exact ⟨x,hx,hr⟩
namespace TreeGeometry
variable {V Tape State : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (enumeration : (V × Fin (2*m)) ≃ Fin (2^b))
    (A : UniformLocalProtocol (2^b) Tape State) [MeasurableSpace Tape]
    (ν : Measure (Fin (2^b) → Tape)) [IsProbabilityMeasure ν] (T : ℕ)
def localCollisionError (v : V) : ℝ :=
  (((ballFinset G (T+2) v).card*(2*m) : ℕ):ℝ) *
    ((((ballFinset G (T+2) v).card*(2*m) : ℕ):ℝ)-1) / ((2^b:ℕ):ℝ)
def localDominationError (D : ℕ) : ℝ :=
  ((2*m+1:ℕ):ℝ)^D * Real.exp (-((2*m:ℕ):ℝ)*(2:ℝ)^(-(D:ℤ)))
theorem concrete_finite_obstruction {d : ℕ}
    (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (T+3))).IsTree) (e : G.edgeSet)
    (ε : ℝ) (hε : ε ≤ 1)
    (hcorrect : ∀ M : G.edgeSet → EdgeMatrix (2*m), 1-ε ≤ ν.real {W |
      Maximal (cliqueBlowup G M).IsIndepSet
        (A.candidates (cliqueBlowup G M)
          (completedBlowupIDs G pack enumeration T (edgeLeft G e) M) W T)})
    (hmeas : ∀ (M : G.edgeSet → EdgeMatrix (2*m)) (z : V × Fin (2*m)),
      MeasurableSet {W | z ∈ A.candidates (cliqueBlowup G M) (extractedIdentifiers G pack M) W T})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ 2*m)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log ((2*m:ℕ):ℝ))
    (hupper : Real.log ((2*m:ℕ):ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (1-ε)*(1-localCollisionError G (m := m) (b := b) T (edgeLeft G e)-
      localDominationError (m := m) (d+1)) ≤ occupancyCap (T+3) ((d+1:ℕ):ℝ) := by
  let μ := FiniteProb.pi (matrixPrivateProbability G (2*m) (fun _ => FiniteProb.uniform Unit))
  let matrix := fun ω : ∀ i, matrixPrivateType G (2*m) (fun _ => Unit) i => fun e => ω (Sum.inl e)
  let root := edgeLeft G e
  let H := fun ω => cliqueBlowup G (matrix ω)
  let S := fun ω W => snapshotCandidates pack A W T (fullEdgeSnapshot G (matrix ω) root)
  let out := fun ω W => A.candidates (H ω)
    (completedBlowupIDs G pack enumeration T root (matrix ω)) W T
  let unique := fun ω => locallyUniqueIDs G pack T root (matrix ω)
  apply finite_obstruction μ ν H (vertexClique root) out S unique ε
    (localCollisionError G (m := m) (b := b) T root)
    (localDominationError (m := m) (d+1)) _ hε
  · dsimp only [μ,unique,locallyUniqueIDs,matrix]
    rw [matrixUnitProbability_prob G (2*m)
      (fun M => ¬Set.InjOn (extractedIdentifiers G pack M) {z | InBall G (T+2) root z.1})]
    exact extracted_local_collision_bound G pack (by intro v; rw [hreg]; omega) (T+2) root
  · dsimp only [μ,H,matrix]
    rw [matrixUnitProbability_prob G (2*m)
      (fun M => ExternallyDominatable (cliqueBlowup G M) (vertexClique root))]
    have h := external_domination_probability G (k := 2*m) root
    rw [hreg root] at h
    exact h
  · exact fun ω => hcorrect (matrix ω)
  · intro ω hu W z hz w hw
    have hzroot : z.1 = root := hz
    have hb : InBall G 1 root w.1 := by
      rcases hw with hw | hw
      · exact Or.inl ((congrArg Prod.fst hw).trans hzroot)
      · rcases blowup_adj_skeleton G (matrix ω) hw with he | ha
        · exact Or.inl (he.symm.trans hzroot)
        · exact Or.inr ⟨w.1,hzroot ▸ ha,rfl⟩
    exact completed_candidate_simulation G pack enumeration A W T root (matrix ω) hu w hb
  · intro ω
    apply repaired_occupancy_measurable (H ω) (vertexClique root) (S ω)
    intro z
    by_cases hu : snapshotUnique pack T (fullEdgeSnapshot G (matrix ω) root) z.1
    · have h := hmeas (matrix ω) z
      simpa only [S,snapshotCandidates,Set.mem_setOf_eq,hu,true_and,
        fullSnapshotBlowup G (matrix ω) root,fullSnapshotIdentifiers G pack (matrix ω) root] using h
    · simp only [S,snapshotCandidates,Set.mem_setOf_eq,hu,false_and]
      exact MeasurableSet.empty
  · intro W
    exact concrete_fixed_table_occupancy G pack A W T hreg ht e hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
theorem inBall_hom {X Y : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)
    (f : G →g H) (t : ℕ) {v w : X} (h : InBall G t v w) : InBall H t (f v) (f w) := by
  induction t generalizing v w with
  | zero => exact congrArg f h
  | succ t ih =>
    rcases h with h | ⟨u,hvu,huw⟩
    · exact Or.inl (congrArg f h)
    · exact Or.inr ⟨f u,f.map_adj hvu,ih huw⟩
namespace UniformLocalProtocol
variable {n : ℕ} {Tape State X Y B : Type*} [Fintype X] [Fintype Y]
theorem neighborImage_embedding [DecidableEq B] (G : SimpleGraph X) (H : SimpleGraph Y)
    (φ : X → Y) (v : X) (f : X → B) (g : Y → B)
    (hrow : ∀ u, G.Adj v u ↔ H.Adj (φ v) (φ u))
    (hclosed : ∀ u, H.Adj (φ v) u → ∃ w, φ w = u)
    (hdata : ∀ u, G.Adj v u → f u = g (φ u)) :
    (Finset.univ.filter (G.Adj v)).image f = (Finset.univ.filter (H.Adj (φ v))).image g := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,huz⟩ := Finset.mem_image.mp hz
    have ha := (Finset.mem_filter.mp hu).2
    exact Finset.mem_image.mpr ⟨φ u,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(hrow u).mp ha⟩,(hdata u ha).symm.trans huz⟩
  · intro hz
    obtain ⟨u,hu,huz⟩ := Finset.mem_image.mp hz
    have ha := (Finset.mem_filter.mp hu).2
    obtain ⟨w,rfl⟩ := hclosed u ha
    have haw := (hrow w).mpr ha
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,haw⟩,(hdata w haw).trans huz⟩
theorem run_embedding (A : UniformLocalProtocol n Tape State)
    (G : SimpleGraph X) (H : SimpleGraph Y) (φ : X → Y)
    (ids : X → Fin n) (ids' : Y → Fin n) (W : Fin n → Tape) (t : ℕ) (v : X)
    (hids : ∀ u, InBall G (t+1) v u → ids u = ids' (φ u))
    (hrows : ∀ u, InBall G t v u → ∀ w, G.Adj u w ↔ H.Adj (φ u) (φ w))
    (hclosed : ∀ u, InBall G t v u → ∀ w, H.Adj (φ u) w → ∃ z, φ z = w) :
    A.run G ids W t v = A.run H ids' W t (φ v) := by
  induction t generalizing v with
  | zero =>
    have hv := hids v (inBall_self G 1 v)
    have hn : neighbors G ids v = neighbors H ids' (φ v) :=
      neighborImage_embedding G H φ v ids ids' (hrows v rfl) (hclosed v rfl)
        (fun u hu => hids u (Or.inr ⟨u,hu,rfl⟩))
    simp only [run,hv,hn]
  | succ t ih =>
    have hv := hids v (inBall_self G (t+1+1) v)
    have hr := hrows v (inBall_self G (t+1) v)
    have hc := hclosed v (inBall_self G (t+1) v)
    have hs := ih v
      (fun u hu => hids u (inBall_mono_succ G (t+1) v u hu))
      (fun u hu => hrows u (inBall_mono_succ G t v u hu))
      (fun u hu => hclosed u (inBall_mono_succ G t v u hu))
    have hn : (Finset.univ.filter (G.Adj v)).image (fun u => (ids u,A.run G ids W t u)) =
        (Finset.univ.filter (H.Adj (φ v))).image (fun u => (ids' u,A.run H ids' W t u)) := by
      apply neighborImage_embedding G H φ v _ _ hr hc
      intro u hu
      refine Prod.ext (hids u (Or.inr ⟨u,hu,inBall_self G (t+1) u⟩)) ?_
      exact ih u (fun w hw => hids w (Or.inr ⟨u,hu,hw⟩))
        (fun w hw => hrows w (Or.inr ⟨u,hu,hw⟩)) (fun w hw => hclosed w (Or.inr ⟨u,hu,hw⟩))
    simp only [run,hv,hs,hn]
theorem run_induce (A : UniformLocalProtocol n Tape State) (G : SimpleGraph X)
    (U : Set X) (ids : X → Fin n) (W : Fin n → Tape) (t : ℕ) (v : U)
    (hball : ∀ w, InBall G (t+1) v.val w → w ∈ U) :
    A.run (G.induce U) (fun w => ids w.val) W t v = A.run G ids W t v.val := by
  apply A.run_embedding (G.induce U) G Subtype.val _ _ W t v
  · exact fun _ _ => rfl
  · exact fun _ _ _ => Iff.rfl
  · intro u hu w huw
    let inclusion : (G.induce U) →g G := ⟨Subtype.val,fun h => h⟩
    have hb : InBall G t v.val u.val := inBall_hom _ _ inclusion t hu
    exact ⟨⟨w,hball w (inBall_append G t hb huw)⟩,rfl⟩
end UniformLocalProtocol
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
def localIDEmbedding {X : Type*} [Fintype X] {n : ℕ} (U : Set X)
    (ids : X → Fin n) (hn : Fintype.card U ≤ n) : U ↪ Fin n :=
  if h : Set.InjOn ids U then
    ⟨fun u => ids u.val,fun u v huv => Subtype.ext (h u.property v.property huv)⟩
  else Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using hn))
theorem localIDEmbedding_agrees {X : Type*} [Fintype X] {n : ℕ} (U : Set X)
    (ids : X → Fin n) (hn : Fintype.card U ≤ n) (hi : Set.InjOn ids U) (u : U) :
    localIDEmbedding U ids hn u = ids u.val := by
  rw [localIDEmbedding, dif_pos hi]; rfl
def localRealization {X : Type*} [Fintype X] {n : ℕ} (H : SimpleGraph X)
    (U : Set X) (ids : X → Fin n) (hn : Fintype.card U ≤ n) : SimpleGraph (Fin n) :=
  (H.induce U).map (localIDEmbedding U ids hn)
namespace UniformLocalProtocol
variable {n : ℕ} {Tape State X : Type*} [Fintype X]
theorem run_map (A : UniformLocalProtocol n Tape State) (G : SimpleGraph X)
    (φ : X ↪ Fin n) (ids : X → Fin n) (W : Fin n → Tape) (t : ℕ) (v : X)
    (hi : ∀ u, ids u = φ u) : A.run G ids W t v = A.run (G.map φ) id W t (φ v) := by
  apply A.run_embedding G (G.map φ) φ ids id W t v
  · exact fun u _ => hi u
  · exact fun _ _ _ => SimpleGraph.map_adj_apply.symm
  · intro u _ w hw
    obtain ⟨_,a,b,_,_,hb⟩ := hw
    exact ⟨b,hb⟩
theorem candidates_realization (A : UniformLocalProtocol n Tape State)
    (H : SimpleGraph X) (U : Set X) (ids : X → Fin n) (hn : Fintype.card U ≤ n)
    (W : Fin n → Tape) (t : ℕ) (z : U) (hi : Set.InjOn ids U)
    (hball : ∀ w, InBall H (t+1) z.val w → w ∈ U) :
    z.val ∈ A.candidates H ids W t ↔ localIDEmbedding U ids hn z ∈
      A.candidates (localRealization H U ids hn) id W t := by
  have he := (A.run_induce H U ids W t z hball).symm.trans
    (A.run_map (H.induce U) (localIDEmbedding U ids hn) (fun u => ids u.val)
      W t z (localIDEmbedding_agrees U ids hn hi · |>.symm))
  simp only [candidates,Set.mem_setOf_eq,localRealization,localIDEmbedding_agrees U ids hn hi,he,id_eq]
end UniformLocalProtocol
theorem realization_forces_repaired_occupancy {n : ℕ} {Tape State X : Type*} [Fintype X]
    (A : UniformLocalProtocol n Tape State) (H : SimpleGraph X) (C U : Set X)
    (ids : X → Fin n) (hn : Fintype.card U ≤ n) (W : Fin n → Tape) (T : ℕ)
    (candidates : Set X) (hi : Set.InjOn ids U) (hno : ¬ExternallyDominatable H C)
    (hlocal : ∀ v ∈ C, ∀ z, z = v ∨ H.Adj v z → z ∈ U ∧
      (∀ w, InBall H (T+1) z w → w ∈ U) ∧ (z ∈ candidates ↔ z ∈ A.candidates H ids W T))
    (hcorrect : Maximal (localRealization H U ids hn).IsIndepSet
      (A.candidates (localRealization H U ids hn) id W T)) : Occupies C (repair H candidates) := by
  let φ := localIDEmbedding U ids hn
  let K := localRealization H U ids hn
  let out := A.candidates K id W T
  let S : Set X := {x | ∃ u : U, u.val = x ∧ φ u ∈ out}
  have hind : H.IsIndepSet S := by
    rintro x ⟨u,rfl,hu⟩ y ⟨v,rfl,hv⟩ hxy hAdj
    have ha : K.Adj (φ u) (φ v) := SimpleGraph.map_adj_apply.mpr hAdj
    exact hcorrect.1 hu hv ha.ne ha
  have hsim : ∀ v ∈ C, ∀ z, z = v ∨ H.Adj v z → (z ∈ candidates ↔ z ∈ S) := by
    intro v hv z hz
    obtain ⟨hzu,hball,hcand⟩ := hlocal v hv z hz
    let zu : U := ⟨z,hzu⟩
    have hrun := A.candidates_realization H U ids hn W T zu hi hball
    constructor
    · intro hs; exact ⟨zu,rfl,hrun.mp (hcand.mp hs)⟩
    · rintro ⟨u,hu,hs⟩
      have he : u = zu := Subtype.ext hu
      subst u
      exact hcand.mpr (hrun.mpr hs)
  have hoc : Occupies C S := by
    by_contra hnocc
    apply hno
    refine ⟨S,hind,Set.disjoint_left.mpr (fun x hx hs => hnocc ⟨x,hx,hs⟩),?_⟩
    intro v hv
    have hvu := (hlocal v hv v (Or.inl rfl)).1
    let vu : U := ⟨v,hvu⟩
    have hvnot : φ vu ∉ out := fun hs => hnocc ⟨v,hv,vu,rfl,hs⟩
    obtain ⟨w,hw,hvw⟩ := maximal_independent_dominates K hcorrect hvnot
    obtain ⟨_,a,b,hab,ha,hb⟩ := hvw
    have hav : a = vu := φ.injective ha
    subst a
    exact ⟨b.val,⟨b,rfl,hb ▸ hw⟩,hab⟩
  exact (repair_occupancy_agrees H hind hsim).mpr hoc
end
end MISLocal
end
section
open MeasureTheory
namespace MISLocal
noncomputable section
theorem success_obstruction {Ω W : Type*} [Fintype Ω] [MeasurableSpace W]
    (μ : FiniteProb Ω) (ν : Measure W) [IsProbabilityMeasure ν]
    (unique bad : Ω → Prop) (success occupied : Ω → W → Prop)
    (ε δ γ β : ℝ) (hε : ε ≤ 1)
    (hcollision : μ.prob (fun g => ¬unique g) ≤ δ) (hbad : μ.prob bad ≤ γ)
    (hcorrect : ∀ g, 1-ε ≤ ν.real {w | success g w})
    (hforce : ∀ g, unique g → ¬bad g → ∀ w, success g w → occupied g w)
    (hmeas : ∀ g, MeasurableSet {w | occupied g w})
    (hfixed : ∀ w, μ.prob (fun g => occupied g w) ≤ β) : (1-ε)*(1-δ-γ) ≤ β := by
  classical
  let good := fun g => unique g ∧ ¬bad g
  have hlower : 1-δ-γ ≤ μ.prob good := by
    have hi := μ.prob_and_lower unique (fun g => ¬bad g)
    rw [μ.prob_not] at hi
    have hu := μ.prob_not unique
    dsimp only [good]
    linarith
  have hpoint : ∀ g, (1-ε)*bit (good g) ≤ ν.real {w | occupied g w} := by
    intro g
    by_cases hg : good g
    · have hs : {w | success g w} ⊆ {w | occupied g w} := hforce g hg.1 hg.2
      simpa [bit,hg] using (hcorrect g).trans (measureReal_mono hs)
    · simp [bit,hg,measureReal_nonneg]
  have hmean := μ.expect_mono hpoint
  rw [μ.expect_mul] at hmean
  have hupper := average_fixed_tape_bound μ ν (fun g => {w | occupied g w}) hmeas β hfixed
  exact (mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hε)).trans (hmean.trans hupper)
end
end MISLocal
end
section
open MeasureTheory
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V Tape State : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (A : UniformLocalProtocol (2^b) Tape State) [MeasurableSpace Tape]
    (ν : Measure (Fin (2^b) → Tape)) [IsProbabilityMeasure ν] (T : ℕ)
theorem local_size_obstruction {d : ℕ} (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (T+3))).IsTree) (e : G.edgeSet)
    (hfit : (ballFinset G (T+2) (edgeLeft G e)).card*(2*m) ≤ 2^b)
    (ε : ℝ) (hε : ε ≤ 1)
    (hcorrect : ∀ K : SimpleGraph (Fin (2^b)), 1-ε ≤ ν.real {W | Maximal K.IsIndepSet (A.candidates K id W T)})
    (hmeas : ∀ (M : G.edgeSet → EdgeMatrix (2*m)) (z : V × Fin (2*m)),
      MeasurableSet {W | z ∈ A.candidates (cliqueBlowup G M) (extractedIdentifiers G pack M) W T})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ 2*m)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log ((2*m:ℕ):ℝ))
    (hupper : Real.log ((2*m:ℕ):ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (1-ε)*(1-localCollisionError G (m := m) (b := b) T (edgeLeft G e)-
      localDominationError (m := m) (d+1)) ≤ occupancyCap (T+3) ((d+1:ℕ):ℝ) := by
  let μ := FiniteProb.pi (matrixPrivateProbability G (2*m) (fun _ => FiniteProb.uniform Unit))
  let matrix := fun ω : ∀ i, matrixPrivateType G (2*m) (fun _ => Unit) i => fun e => ω (Sum.inl e)
  let root := edgeLeft G e
  let H := fun ω => cliqueBlowup G (matrix ω)
  let U : Set (V × Fin (2*m)) := {z | InBall G (T+2) root z.1}
  have hn : Fintype.card U ≤ 2^b := by
    calc
      Fintype.card U = Fintype.card {z : V × Fin (2*m) // InBall G (T+2) root z.1} := Fintype.card_congr (Equiv.refl _)
      _ = (ballFinset G (T+2) root).card*(2*m) := cliqueBall_card G root
      _ ≤ 2^b := hfit
  let ids := fun ω => extractedIdentifiers G pack (matrix ω)
  let K := fun ω => localRealization (H ω) U (ids ω) hn
  let S := fun ω W => snapshotCandidates pack A W T (fullEdgeSnapshot G (matrix ω) root)
  let unique := fun ω => locallyUniqueIDs G pack T root (matrix ω)
  apply success_obstruction μ ν unique (fun ω => ExternallyDominatable (H ω) (vertexClique root))
    (fun ω W => Maximal (K ω).IsIndepSet (A.candidates (K ω) id W T))
    (fun ω W => Occupies (vertexClique root) (repair (H ω) (S ω W))) ε
    (localCollisionError G (m := m) (b := b) T root) (localDominationError (m := m) (d+1)) _ hε
  · dsimp only [μ,unique,locallyUniqueIDs,matrix]
    rw [matrixUnitProbability_prob G (2*m)
      (fun M => ¬Set.InjOn (extractedIdentifiers G pack M) {z | InBall G (T+2) root z.1})]
    exact extracted_local_collision_bound G pack (by intro v; rw [hreg]; omega) (T+2) root
  · dsimp only [μ,H,matrix]
    rw [matrixUnitProbability_prob G (2*m) (fun M => ExternallyDominatable (cliqueBlowup G M) (vertexClique root))]
    have h := external_domination_probability G (k := 2*m) root
    rw [hreg root] at h
    exact h
  · exact fun ω => hcorrect (K ω)
  · intro ω hu hno W hc
    apply realization_forces_repaired_occupancy A (H ω) (vertexClique root) U (ids ω) hn W T (S ω W) hu hno _ hc
    intro v hv z hz
    have hvr : v.1 = root := hv
    have hzr : InBall G 1 root z.1 := by
      rcases hz with hz | hz
      · exact Or.inl ((congrArg Prod.fst hz).trans hvr)
      · rcases blowup_adj_skeleton G (matrix ω) hz with he | ha
        · exact Or.inl (he.symm.trans hvr)
        · exact Or.inr ⟨z.1,hvr ▸ ha,rfl⟩
    have hball (w : V × Fin (2*m)) (hw : InBall G (T+1) z.1 w.1) : w ∈ U := by
      have h := inBall_trans G hzr hw
      show InBall G (T+2) root w.1
      have he : ∀ k, k = T+2 → InBall G k root w.1 → InBall G (T+2) root w.1 := by
        rintro k rfl h; exact h
      exact he _ (by omega) h
    have hzu : z ∈ U := hball z (inBall_self G (T+1) z.1)
    refine ⟨hzu,fun w hw => hball w (blowup_ball_skeleton G (matrix ω) (T+1) z w hw),?_⟩
    have huniq : snapshotUnique pack T (fullEdgeSnapshot G (matrix ω) root) z.1 := by
      unfold snapshotUnique
      rw [fullSnapshotIdentifiers G pack (matrix ω) root,fullSnapshotSkeleton G (matrix ω) root]
      exact fun a ha b hb hab => hu (hball a ha) (hball b hb) hab
    simp only [S,snapshotCandidates,Set.mem_setOf_eq,huniq,true_and,
      fullSnapshotBlowup G (matrix ω) root,fullSnapshotIdentifiers G pack (matrix ω) root]
    rfl
  · intro ω
    apply repaired_occupancy_measurable (H ω) (vertexClique root) (S ω)
    intro z
    by_cases hu : snapshotUnique pack T (fullEdgeSnapshot G (matrix ω) root) z.1
    · have h := hmeas (matrix ω) z
      simpa only [S,snapshotCandidates,Set.mem_setOf_eq,hu,true_and,
        fullSnapshotBlowup G (matrix ω) root,fullSnapshotIdentifiers G pack (matrix ω) root] using h
    · simp only [S,snapshotCandidates,Set.mem_setOf_eq,hu,false_and]; exact MeasurableSet.empty
  · exact fun W => concrete_fixed_table_occupancy G pack A W T hreg ht e hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
open MeasureTheory
open scoped Classical
namespace MISLocal
noncomputable section
namespace TreeGeometry
variable {V Tape State : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m b : ℕ}
    (pack : (Fin (2*m) × Fin b) ↪ (Fin m × Fin m))
    (A : UniformLocalProtocol (2^b) Tape State) [MeasurableSpace Tape]
    (ν : Measure (Fin (2^b) → Tape)) [IsProbabilityMeasure ν] (T : ℕ)
theorem local_size_obstruction' {d : ℕ} (hreg : ∀ v, G.degree v = d+1)
    (ht : ∀ e : G.edgeSet, (G.induce (edgeRegion G e (T+3))).IsTree) (e : G.edgeSet)
    (hfit : (ballFinset G (T+2) (edgeLeft G e)).card*(2*m) ≤ 2^b)
    (ε : ℝ) (hε : ε ≤ 1)
    (hcorrect : ∀ K : SimpleGraph (Fin (2^b)), 1-ε ≤ ν.real {W | Maximal K.IsIndepSet (A.candidates K id W T)})
    (hmeas : ∀ (M : G.edgeSet → EdgeMatrix (2*m)) (z : V × Fin (2*m)),
      Set.InjOn (extractedIdentifiers G pack M) {a | InBall G (T+1) z.1 a.1} →
      MeasurableSet {W | z ∈ A.candidates (cliqueBlowup G M) (extractedIdentifiers G pack M) W T})
    (hD : 1048576 ≤ d+1) (hk : 1 ≤ 2*m)
    (hlower : ((d+1:ℕ):ℝ) ≤ Real.log ((2*m:ℕ):ℝ))
    (hupper : Real.log ((2*m:ℕ):ℝ) ≤ ((d+1:ℕ):ℝ)^2) :
    (1-ε)*(1-localCollisionError G (m := m) (b := b) T (edgeLeft G e)-
      localDominationError (m := m) (d+1)) ≤ occupancyCap (T+3) ((d+1:ℕ):ℝ) := by
  let μ := FiniteProb.pi (matrixPrivateProbability G (2*m) (fun _ => FiniteProb.uniform Unit))
  let matrix := fun ω : ∀ i, matrixPrivateType G (2*m) (fun _ => Unit) i => fun e => ω (Sum.inl e)
  let root := edgeLeft G e
  let H := fun ω => cliqueBlowup G (matrix ω)
  let U : Set (V × Fin (2*m)) := {z | InBall G (T+2) root z.1}
  have hn : Fintype.card U ≤ 2^b := by
    calc
      Fintype.card U = Fintype.card {z : V × Fin (2*m) // InBall G (T+2) root z.1} := Fintype.card_congr (Equiv.refl _)
      _ = (ballFinset G (T+2) root).card*(2*m) := cliqueBall_card G root
      _ ≤ 2^b := hfit
  let ids := fun ω => extractedIdentifiers G pack (matrix ω)
  let K := fun ω => localRealization (H ω) U (ids ω) hn
  let S := fun ω W => snapshotCandidates pack A W T (fullEdgeSnapshot G (matrix ω) root)
  let unique := fun ω => locallyUniqueIDs G pack T root (matrix ω)
  apply success_obstruction μ ν unique (fun ω => ExternallyDominatable (H ω) (vertexClique root))
    (fun ω W => Maximal (K ω).IsIndepSet (A.candidates (K ω) id W T))
    (fun ω W => Occupies (vertexClique root) (repair (H ω) (S ω W))) ε
    (localCollisionError G (m := m) (b := b) T root) (localDominationError (m := m) (d+1)) _ hε
  · dsimp only [μ,unique,locallyUniqueIDs,matrix]
    rw [matrixUnitProbability_prob G (2*m)
      (fun M => ¬Set.InjOn (extractedIdentifiers G pack M) {z | InBall G (T+2) root z.1})]
    exact extracted_local_collision_bound G pack (by intro v; rw [hreg]; omega) (T+2) root
  · dsimp only [μ,H,matrix]
    rw [matrixUnitProbability_prob G (2*m) (fun M => ExternallyDominatable (cliqueBlowup G M) (vertexClique root))]
    have h := external_domination_probability G (k := 2*m) root
    rw [hreg root] at h
    exact h
  · exact fun ω => hcorrect (K ω)
  · intro ω hu hno W hc
    apply realization_forces_repaired_occupancy A (H ω) (vertexClique root) U (ids ω) hn W T (S ω W) hu hno _ hc
    intro v hv z hz
    have hvr : v.1 = root := hv
    have hzr : InBall G 1 root z.1 := by
      rcases hz with hz | hz
      · exact Or.inl ((congrArg Prod.fst hz).trans hvr)
      · rcases blowup_adj_skeleton G (matrix ω) hz with he | ha
        · exact Or.inl (he.symm.trans hvr)
        · exact Or.inr ⟨z.1,hvr ▸ ha,rfl⟩
    have hball (w : V × Fin (2*m)) (hw : InBall G (T+1) z.1 w.1) : w ∈ U := by
      have h := inBall_trans G hzr hw
      show InBall G (T+2) root w.1
      have he : ∀ k, k = T+2 → InBall G k root w.1 → InBall G (T+2) root w.1 := by
        rintro k rfl h; exact h
      exact he _ (by omega) h
    have hzu : z ∈ U := hball z (inBall_self G (T+1) z.1)
    refine ⟨hzu,fun w hw => hball w (blowup_ball_skeleton G (matrix ω) (T+1) z w hw),?_⟩
    have huniq : snapshotUnique pack T (fullEdgeSnapshot G (matrix ω) root) z.1 := by
      unfold snapshotUnique
      rw [fullSnapshotIdentifiers G pack (matrix ω) root,fullSnapshotSkeleton G (matrix ω) root]
      exact fun a ha b hb hab => hu (hball a ha) (hball b hb) hab
    simp only [S,snapshotCandidates,Set.mem_setOf_eq,huniq,true_and,
      fullSnapshotBlowup G (matrix ω) root,fullSnapshotIdentifiers G pack (matrix ω) root]
    rfl
  · intro ω
    apply repaired_occupancy_measurable (H ω) (vertexClique root) (S ω)
    intro z
    by_cases hu : snapshotUnique pack T (fullEdgeSnapshot G (matrix ω) root) z.1
    · have hinj : Set.InjOn (extractedIdentifiers G pack (matrix ω)) {a | InBall G (T+1) z.1 a.1} := by
        have hu' := hu
        unfold snapshotUnique at hu'
        rw [fullSnapshotIdentifiers G pack (matrix ω) root, fullSnapshotSkeleton G (matrix ω) root] at hu'
        exact hu'
      have h := hmeas (matrix ω) z hinj
      simpa only [S,snapshotCandidates,Set.mem_setOf_eq,hu,true_and,
        fullSnapshotBlowup G (matrix ω) root,fullSnapshotIdentifiers G pack (matrix ω) root] using h
    · simp only [S,snapshotCandidates,Set.mem_setOf_eq,hu,false_and]; exact MeasurableSet.empty
  · exact fun W => concrete_fixed_table_occupancy G pack A W T hreg ht e hD hk hlower hupper
end TreeGeometry
end
end MISLocal
end
section
open scoped Classical
namespace MISBridge
open DistributedMIS.LocalLowerBound MISLocal
noncomputable section
section Lists
theorem idxOf_map_of_injOn {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y) :
    ∀ (l : List X) (x : X), x ∈ l → Set.InjOn f {y | y ∈ l} →
      (l.map f).idxOf (f x) = l.idxOf x
  | [], x, hx, _ => by simp at hx
  | a :: l, x, hx, hinj => by
    by_cases hax : a = x
    · subst hax; simp
    · have hfa : f a ≠ f x := by
        intro h
        exact hax (hinj (by simp) (by simpa using hx) h)
      have hxl : x ∈ l := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hax
        · exact h
      rw [List.map_cons, List.idxOf_cons_ne _ hfa, List.idxOf_cons_ne _ hax]
      rw [idxOf_map_of_injOn f l x hxl (fun y hy z hz h => hinj (List.mem_cons_of_mem a hy) (List.mem_cons_of_mem a hz) h)]
def sortedNbrs {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (G : SimpleGraph X)
    (ids : X → Fin N) (v : X) : List X :=
  (Finset.univ.filter (G.Adj v)).toList.mergeSort (fun a b => decide (ids a ≤ ids b))
theorem mem_sortedNbrs {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (G : SimpleGraph X)
    (ids : X → Fin N) (v u : X) : u ∈ sortedNbrs G ids v ↔ G.Adj v u := by
  unfold sortedNbrs
  rw [List.mem_mergeSort]
  simp
theorem sortedNbrs_nodup {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (G : SimpleGraph X)
    (ids : X → Fin N) (v : X) : (sortedNbrs G ids v).Nodup := by
  unfold sortedNbrs
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
theorem sortedNbrs_map {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (G : SimpleGraph X)
    (ids : X → Fin N) (v : X) (hinj : Set.InjOn ids {u | G.Adj v u}) :
    (sortedNbrs G ids v).map ids =
      (UniformLocalProtocol.neighbors G ids v).sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · unfold sortedNbrs
    rw [List.pairwise_map]
    exact (List.pairwise_mergeSort (le := fun a b : X => decide (ids a ≤ ids b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; exact le_trans hab hbc)
      (fun a b => by simp only [decide_eq_true_eq, Bool.or_eq_true]; exact le_total _ _)
      ((Finset.univ.filter (G.Adj v)).toList)).imp (fun h => by simpa using h)
  · exact Finset.pairwise_sort _ _
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · apply List.Nodup.map_on
      · intro x hx y hy h
        exact hinj ((mem_sortedNbrs G ids v x).mp hx) ((mem_sortedNbrs G ids v y).mp hy) h
      · exact sortedNbrs_nodup G ids v
    · exact Finset.sort_nodup _ _
    · ext y
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, UniformLocalProtocol.neighbors,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_sortedNbrs]
end Lists
section Translate
variable (P : LocalProgram) (n adv N : ℕ)
abbrev TState := P.State × Finset (Fin N) × PrivateTape
noncomputable instance (priority := high) instDecEqTState : DecidableEq (TState P N) :=
  fun a b => Classical.propDecidable (a = b)
def sortedIds (S : Finset (Fin N)) : List (Fin N) := S.sort (· ≤ ·)
def pick (M : Finset (Fin N × TState P N)) (j : Fin N) (d : TState P N) : TState P N :=
  if h : ∃ p ∈ M, p.1 = j then (Classical.choose h).2 else d
def tInit (i : Fin N) (S : Finset (Fin N)) (w : PrivateTape) : TState P N :=
  (P.initState n adv (i.val+1) w
    ((sortedIds N S).map (fun j => ((sortedIds N S).idxOf j, j.val+1))), S, w)
def tStep (_t : ℕ) (i : Fin N) (w : PrivateTape) (s : TState P N)
    (M : Finset (Fin N × TState P N)) : TState P N :=
  (P.transition n adv (i.val+1) w s.1 ((sortedIds N s.2.1).map (fun j =>
      ((sortedIds N s.2.1).idxOf j, (sortedIds N (pick P N M j s).2.1).idxOf i,
        (pick P N M j s).1))), s.2.1, w)
def tOutput (i : Fin N) (s : TState P N) : Bool := P.select n adv (i.val+1) s.2.2 s.1
def translate : UniformLocalProtocol N PrivateTape (TState P N) where
  init := tInit P n adv N
  step := tStep P n adv N
  output := tOutput P n adv N
theorem pick_eq {X : Type*} (G : SimpleGraph X) (ids : X → Fin N) (v u : X)
    (f : X → TState P N) (d : TState P N) (M : Finset (Fin N × TState P N))
    (hM : ∀ p ∈ M, ∃ w, G.Adj v w ∧ p = (ids w, f w)) (hu : (ids u, f u) ∈ M) (hvu : G.Adj v u)
    (hinj : Set.InjOn ids {w | G.Adj v w}) :
    pick P N M (ids u) d = f u := by
  unfold pick
  have hex : ∃ p ∈ M, p.1 = ids u := ⟨(ids u, f u), hu, rfl⟩
  rw [dif_pos hex]
  obtain ⟨hm, h1⟩ := Classical.choose_spec hex
  obtain ⟨w, hw, hwe⟩ := hM _ hm
  rw [hwe] at h1 ⊢
  have : w = u := hinj hw hvu h1
  subst this
  rfl
theorem run_translate {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    (ids : X → Fin N) (W : Fin N → PrivateTape) (t : ℕ) (v : X)
    (hinj : Set.InjOn ids {u | InBall G (t+1) v u}) :
    (translate P n adv N).run G ids W t v =
      (localState P n adv (sortedNbrs G ids) (fun x => (ids x).val+1) (fun x => W (ids x)) t v,
        UniformLocalProtocol.neighbors G ids v, W (ids v)) := by
  induction t generalizing v with
  | zero =>
    have hnb : Set.InjOn ids {u | G.Adj v u} := fun x hx y hy h =>
      hinj (Or.inr ⟨x, hx, rfl⟩) (Or.inr ⟨y, hy, rfl⟩) h
    simp only [UniformLocalProtocol.run, translate, tInit, localState]
    congr 2
    rw [sortedIds, ← sortedNbrs_map G ids v hnb, List.map_map]
    apply List.map_congr_left
    intro u hu
    simp only [Function.comp_apply]
    rw [idxOf_map_of_injOn ids _ u hu (fun x hx y hy h =>
      hnb ((mem_sortedNbrs G ids v x).mp hx) ((mem_sortedNbrs G ids v y).mp hy) h)]
  | succ t ih =>
    have hnb : Set.InjOn ids {u | G.Adj v u} := fun x hx y hy h =>
      hinj (Or.inr ⟨x, hx, inBall_self G _ x⟩) (Or.inr ⟨y, hy, inBall_self G _ y⟩) h
    have hsub : ∀ u, G.Adj v u → ∀ w, InBall G (t+1) u w → InBall G (t+1+1) v w :=
      fun u hu w hw => Or.inr ⟨u, hu, hw⟩
    have ihu : ∀ u, G.Adj v u → (translate P n adv N).run G ids W t u =
        (localState P n adv (sortedNbrs G ids) (fun x => (ids x).val+1) (fun x => W (ids x)) t u,
          UniformLocalProtocol.neighbors G ids u, W (ids u)) := fun u hu =>
      ih u (fun x hx y hy h => hinj (hsub u hu x hx) (hsub u hu y hy) h)
    have ihv := ih v (fun x hx y hy h =>
      hinj (inBall_mono_succ G _ v x hx) (inBall_mono_succ G _ v y hy) h)
    have hnbu : ∀ u, G.Adj v u → Set.InjOn ids {w | G.Adj u w} := fun u hu x hx y hy h =>
      hinj (Or.inr ⟨u, hu, by cases t <;> exact Or.inr ⟨x, hx, inBall_self G _ x⟩⟩)
        (Or.inr ⟨u, hu, by cases t <;> exact Or.inr ⟨y, hy, inBall_self G _ y⟩⟩) h
    simp only [UniformLocalProtocol.run]
    rw [ihv]
    change tStep P n adv N t (ids v) (W (ids v)) _ _ = _
    simp only [tStep, localState]
    congr 2
    rw [sortedIds, ← sortedNbrs_map G ids v hnb, List.map_map]
    apply List.map_congr_left
    intro u hu
    have hadj : G.Adj v u := (mem_sortedNbrs G ids v u).mp hu
    simp only [Function.comp_apply]
    rw [pick_eq P N G ids v u (fun w => (translate P n adv N).run G ids W t w) _ _ ?hM ?hu hadj hnb]
    case hM =>
      intro p hp
      obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hp
      exact ⟨w, (Finset.mem_filter.mp hw).2, hwe.symm⟩
    case hu =>
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [ihu u hadj]
    simp only
    rw [idxOf_map_of_injOn ids _ u hu (fun x hx y hy h =>
      hnb ((mem_sortedNbrs G ids v x).mp hx) ((mem_sortedNbrs G ids v y).mp hy) h)]
    rw [sortedIds, ← sortedNbrs_map G ids u (hnbu u hadj)]
    rw [idxOf_map_of_injOn ids _ v ((mem_sortedNbrs G ids u v).mpr hadj.symm) (fun x hx y hy h =>
      hnbu u hadj ((mem_sortedNbrs G ids u x).mp hx) ((mem_sortedNbrs G ids u y).mp hy) h)]
theorem candidates_translate {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X)
    (ids : X → Fin N) (W : Fin N → PrivateTape) (T : ℕ) (v : X)
    (hinj : Set.InjOn ids {u | InBall G (T+1) v u}) :
    v ∈ (translate P n adv N).candidates G ids W T ↔
      localOutput P n adv T (sortedNbrs G ids) (fun x => (ids x).val+1) (fun x => W (ids x)) v
        = true := by
  have h := run_translate P n adv N G ids W T v hinj
  simp only [UniformLocalProtocol.candidates, Set.mem_setOf_eq, localOutput]
  rw [h]
  rfl
end Translate
section Transport
variable (P : LocalProgram) (n adv : ℕ)
theorem idxOf_map_inj {X Y : Type*} [DecidableEq X] [DecidableEq Y] (f : X → Y)
    (hf : Function.Injective f) : ∀ (l : List X) (x : X), (l.map f).idxOf (f x) = l.idxOf x
  | [], _ => by simp
  | a :: l, x => by
    by_cases hax : a = x
    · subst hax; simp
    · have hfa : f a ≠ f x := fun h => hax (hf h)
      rw [List.map_cons, List.idxOf_cons_ne _ hfa, List.idxOf_cons_ne _ hax, idxOf_map_inj f hf l x]
theorem localState_map {X Y : Type} [DecidableEq X] [DecidableEq Y] (φ : X → Y)
    (hφ : Function.Injective φ) (nX : X → List X) (nY : Y → List Y) (iX : X → ℕ) (iY : Y → ℕ)
    (tX : X → PrivateTape) (tY : Y → PrivateTape) (hn : ∀ x, nY (φ x) = (nX x).map φ)
    (hi : ∀ x, iY (φ x) = iX x) (ht : ∀ x, tY (φ x) = tX x) (t : ℕ) (x : X) :
    localState P n adv nY iY tY t (φ x) = localState P n adv nX iX tX t x := by
  induction t generalizing x with
  | zero =>
    simp only [localState, hn, hi, ht, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply, idxOf_map_inj φ hφ, hi]
  | succ t ih =>
    simp only [localState, hn, hi, ht, List.map_map, ih]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply, idxOf_map_inj φ hφ, hn, ih]
theorem localOutput_map {X Y : Type} [DecidableEq X] [DecidableEq Y] (φ : X → Y)
    (hφ : Function.Injective φ) (nX : X → List X) (nY : Y → List Y) (iX : X → ℕ) (iY : Y → ℕ)
    (tX : X → PrivateTape) (tY : Y → PrivateTape) (hn : ∀ x, nY (φ x) = (nX x).map φ)
    (hi : ∀ x, iY (φ x) = iX x) (ht : ∀ x, tY (φ x) = tX x) (T : ℕ) (x : X) :
    localOutput P n adv T nY iY tY (φ x) = localOutput P n adv T nX iX tX x := by
  simp only [localOutput, hi, ht, localState_map P n adv φ hφ nX nY iX iY tX tY hn hi ht]
end Transport
section Pad
def padGraph (n N : ℕ) (K : SimpleGraph (Fin N)) : SimpleGraph (Fin n) where
  Adj i j := (∃ (hi : i.val < N) (hj : j.val < N), K.Adj ⟨i.val, hi⟩ ⟨j.val, hj⟩) ∨
    (N ≤ i.val ∧ i.val < 2*N ∧ N ≤ j.val ∧ j.val < 2*N ∧ i ≠ j)
  symm := ⟨by
    intro i j h
    rcases h with ⟨hi, hj, h⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨hj, hi, h.symm⟩
    · exact Or.inr ⟨h3, h4, h1, h2, Ne.symm h5⟩⟩
  loopless := ⟨by
    intro i h
    rcases h with ⟨hi, _, h⟩ | ⟨_, _, _, _, h⟩
    · exact K.irrefl h
    · exact h rfl⟩
def padNbrs (n N : ℕ) (K : SimpleGraph (Fin N)) (i : Fin n) : List (Fin n) :=
  (Finset.univ.filter ((padGraph n N K).Adj i)).sort (· ≤ ·)
theorem padNbrs_legal (n N : ℕ) (K : SimpleGraph (Fin N)) :
    LegalPorts (padGraph n N K) (padNbrs n N K) := by
  intro v
  refine ⟨Finset.sort_nodup _ _, fun u => ?_⟩
  simp [padNbrs, Finset.mem_sort]
theorem padNbrs_castLE {n N : ℕ} (h : N ≤ n) (K : SimpleGraph (Fin N)) (x : Fin N) :
    padNbrs n N K (Fin.castLE h x) = (sortedNbrs K id x).map (Fin.castLE h) := by
  have hinj : Set.InjOn (id : Fin N → Fin N) {u | K.Adj x u} := fun a _ b _ hab => hab
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · exact Finset.pairwise_sort _ _
  · have hs := sortedNbrs_map K id x hinj
    rw [List.map_id] at hs
    rw [hs, List.pairwise_map]
    exact (Finset.pairwise_sort _ _).imp (fun hab => by simpa using hab)
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · exact Finset.sort_nodup _ _
    · exact (sortedNbrs_nodup K id x).map (Fin.castLE_injective h)
    · ext j
      simp only [padNbrs, List.mem_toFinset, Finset.mem_sort, Finset.mem_filter, Finset.mem_univ,
        true_and, List.mem_map, mem_sortedNbrs]
      constructor
      · rintro (⟨hi, hj, hadj⟩ | ⟨h1, _⟩)
        · exact ⟨⟨j.val, hj⟩, by simpa using hadj, Fin.ext (by simp)⟩
        · simp at h1; omega
      · rintro ⟨u, hu, rfl⟩
        exact Or.inl ⟨by simp, by simp, by simpa using hu⟩
theorem padGraph_degree_le {n N : ℕ} (h2 : 2*N ≤ n) (K : SimpleGraph (Fin N)) (i : Fin n) :
    (padGraph n N K).degree i ≤ N - 1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hi : i.val < N
  · have hsub : (padGraph n N K).neighborFinset i ⊆
        (Finset.univ.filter (fun j : Fin n => j.val < N)).erase i := by
      intro j hj
      rw [SimpleGraph.mem_neighborFinset] at hj
      rcases hj with ⟨_, hj, _⟩ | ⟨h1, _⟩
      · refine Finset.mem_erase.mpr ⟨fun hji => ?_, by simp [hj]⟩
        subst hji
        exact (padGraph n N K).irrefl (Or.inl ⟨hj, hj, by assumption⟩)
      · omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem (by simp [hi])]
    have : (Finset.univ.filter (fun j : Fin n => j.val < N)).card = N := by
      rw [Fin.card_filter_val_lt]; omega
    omega
  · by_cases hi2 : i.val < 2*N
    · have hsub : (padGraph n N K).neighborFinset i ⊆
          (Finset.univ.filter (fun j : Fin n => N ≤ j.val ∧ j.val < 2*N)).erase i := by
        intro j hj
        rw [SimpleGraph.mem_neighborFinset] at hj
        rcases hj with ⟨hi', _, _⟩ | ⟨_, _, h3, h4, h5⟩
        · exact absurd hi' hi
        · exact Finset.mem_erase.mpr ⟨Ne.symm h5, by simp [h3, h4]⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_erase_of_mem (by simp; omega)]
      have : (Finset.univ.filter (fun j : Fin n => N ≤ j.val ∧ j.val < 2*N)).card ≤ N := by
        have h := Finset.card_le_card_of_injOn (fun j : Fin n => j.val - N)
          (s := Finset.univ.filter (fun j : Fin n => N ≤ j.val ∧ j.val < 2*N)) (t := Finset.range N)
          (fun j hj => by simp at hj ⊢; omega)
          (fun a ha b hb hab => by simp at ha hb hab; exact Fin.ext (by omega))
        simpa using h
      omega
    · have : (padGraph n N K).neighborFinset i = ∅ := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro (⟨hi', _, _⟩ | ⟨_, h2', _, _, _⟩)
        · exact hi hi'
        · exact hi2 h2'
      rw [this]; simp
theorem padGraph_gadget_degree {n N : ℕ} (hN : 1 ≤ N) (h2 : 2*N ≤ n) (K : SimpleGraph (Fin N)) :
    N - 1 ≤ (padGraph n N K).degree ⟨N, by omega⟩ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let g : Fin n := ⟨N, by omega⟩
  have hsub : (Finset.univ.filter (fun j : Fin n => N ≤ j.val ∧ j.val < 2*N)).erase g ⊆
      (padGraph n N K).neighborFinset g := by
    intro j hj
    rw [Finset.mem_erase] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [SimpleGraph.mem_neighborFinset]
    exact Or.inr ⟨le_refl _, by simp [g]; omega, hj.2.1, hj.2.2, Ne.symm hj.1⟩
  refine le_trans ?_ (Finset.card_le_card hsub)
  rw [Finset.card_erase_of_mem (by simp [g]; omega)]
  have hdiff : (Finset.univ.filter (fun j : Fin n => N ≤ j.val ∧ j.val < 2*N)) =
      (Finset.univ.filter (fun j : Fin n => j.val < 2*N)) \
        (Finset.univ.filter (fun j : Fin n => j.val < N)) := by
    ext j; simp; omega
  rw [hdiff, Finset.card_sdiff_of_subset (by intro j; simp; omega)]
  have h1 := Fin.card_filter_val_lt (n := n) (m := 2*N)
  have h2' := Fin.card_filter_val_lt (n := n) (m := N)
  rw [h1, h2']
  omega
theorem padGraph_maxDegree {n N : ℕ} (hN : 1 ≤ N) (h2 : 2*N ≤ n) (K : SimpleGraph (Fin N)) :
    maximumDegree (padGraph n N K) = N - 1 := by
  classical
  apply le_antisymm
  · unfold maximumDegree
    apply Finset.sup_le
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact padGraph_degree_le h2 K i
  · refine le_trans (padGraph_gadget_degree hN h2 K) ?_
    unfold maximumDegree
    have hm : (padGraph n N K).degree ⟨N, by omega⟩ ∈
        Finset.univ.image (fun v => (padGraph n N K).degree v) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.le_sup (f := id) hm
theorem padGraph_legalAdvice {n N : ℕ} (hN : 1 ≤ N) (h2 : 2*N ≤ n) (K : SimpleGraph (Fin N)) :
    LegalAdvice (padGraph n N K) (N - 1) := by
  rw [LegalAdvice, padGraph_maxDegree hN h2 K]; omega
end Pad
section Correct
open MeasureTheory
instance tapeMeasure_isProb : IsProbabilityMeasure tapeMeasure := by
  unfold tapeMeasure; infer_instance
def restrictTapes {n N : ℕ} (h : N ≤ n) (w : Fin n → PrivateTape) : Fin N → PrivateTape :=
  fun i => w (Fin.castLE h i)
theorem restrictTapes_measurable {n N : ℕ} (h : N ≤ n) : Measurable (restrictTapes h) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply _)
theorem map_restrictTapes {n N : ℕ} (h : N ≤ n) :
    (privateTapes n).map (restrictTapes h) = Measure.pi (fun _ : Fin N => tapeMeasure) := by
  symm
  apply Measure.pi_eq
  intro t ht
  rw [Measure.map_apply (restrictTapes_measurable h) (MeasurableSet.univ_pi ht)]
  have hpre : restrictTapes h ⁻¹' Set.univ.pi t =
      Set.univ.pi (fun i : Fin n => if hi : i.val < N then t ⟨i.val, hi⟩ else Set.univ) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, restrictTapes]
    constructor
    · intro hw i
      split_ifs with hi
      · have := hw ⟨i.val, hi⟩
        simpa [Fin.castLE] using this
      · trivial
    · intro hw i
      have := hw (Fin.castLE h i)
      simpa [Fin.castLE, i.isLt] using this
  rw [hpre, privateTapes, Measure.pi_pi]
  rw [← Finset.prod_subset (s₁ := Finset.univ.map (Fin.castLEEmb h)) (Finset.subset_univ _)]
  · rw [Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    simp [Fin.castLEEmb, i.isLt]
  · intro i _ hi
    have hi' : ¬ i.val < N := by
      intro hlt
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext (by simp)⟩
    simp [hi']
theorem mis_restrict {n N : ℕ} (h : N ≤ n) (K : SimpleGraph (Fin N)) (out : Fin n → Bool)
    (C : Set (Fin N)) (hC : ∀ v, v ∈ C ↔ out (Fin.castLE h v) = true)
    (hmis : IsMIS (padGraph n N K) out) : Maximal K.IsIndepSet C := by
  refine ⟨?_, ?_⟩
  · intro v hv w hw _ hadj
    apply hmis.1 (Fin.castLE h v) (Fin.castLE h w) (Or.inl ⟨by simp, by simp, by simpa using hadj⟩)
    exact ⟨(hC v).mp hv, (hC w).mp hw⟩
  · intro t ht hCt x hx
    by_contra hxC
    rcases hmis.2 (Fin.castLE h x) with hox | ⟨u, hadj, hu⟩
    · exact hxC ((hC x).mpr hox)
    · rcases hadj with ⟨_, hu', hadj'⟩ | ⟨h1, _⟩
      · let u' : Fin N := ⟨u.val, hu'⟩
        have hcu : Fin.castLE h u' = u := Fin.ext (by simp [u'])
        have hu'C : u' ∈ C := (hC u').mpr (by rw [hcu]; exact hu)
        have hxu : x ≠ u' := by
          intro hxu; rw [hxu] at hxC; exact hxC hu'C
        exact ht hx (hCt hu'C) hxu (by simpa [u'] using hadj')
      · simp at h1; omega
theorem translate_correct (P : LocalProgram) (n T N : ℕ) (σ : ℝ) (hN : 1 ≤ N) (h2N : 2*N ≤ n)
    (hc : CorrectWithAdvice P n T σ) (K : SimpleGraph (Fin N)) :
    σ ≤ (Measure.pi (fun _ : Fin N => tapeMeasure)).real
      {W | Maximal K.IsIndepSet ((translate P n (N-1) N).candidates K id W T)} := by
  have hNn : N ≤ n := by omega
  have h0 := hc (padGraph n N K) (padNbrs n N K) (Equiv.refl _) (N-1) (padNbrs_legal n N K)
    (padGraph_legalAdvice hN h2N K)
  unfold successProbability at h0
  set S := {W : Fin N → PrivateTape | Maximal K.IsIndepSet ((translate P n (N-1) N).candidates K id W T)}
  have hsub : {tapes : Fin n → PrivateTape | IsMIS (padGraph n N K)
      (localOutput P n (N-1) T (padNbrs n N K) (fun v => ((Equiv.refl (Fin n)) v).val + 1) tapes)}
      ⊆ restrictTapes hNn ⁻¹' S := by
    intro tapes htapes
    simp only [Set.mem_setOf_eq] at htapes
    simp only [Set.mem_preimage, S, Set.mem_setOf_eq]
    apply mis_restrict hNn K _ _ _ htapes
    intro v
    rw [candidates_translate P n (N-1) N K id (restrictTapes hNn tapes) T v
      (fun a _ b _ hab => hab)]
    rw [← localOutput_map P n (N-1) (Fin.castLE hNn) (Fin.castLE_injective hNn)
      (sortedNbrs K id) (padNbrs n N K) (fun x => (id x).val + 1)
      (fun v => ((Equiv.refl (Fin n)) v).val + 1) (fun x => restrictTapes hNn tapes (id x)) tapes
      (fun x => padNbrs_castLE hNn K x) (fun x => by simp) (fun x => rfl) T v]
  have hprob : IsProbabilityMeasure (privateTapes n) := by
    unfold privateTapes; infer_instance
  calc σ ≤ _ := h0
    _ ≤ (privateTapes n (restrictTapes hNn ⁻¹' S)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ ((privateTapes n).map (restrictTapes hNn) S).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          (Measure.le_map_apply (restrictTapes_measurable hNn).aemeasurable S)
    _ = _ := by rw [map_restrictTapes hNn]; rfl
theorem translate_measurable (P : LocalProgram) (hP : MeasurableProgram P) (n adv N T : ℕ)
    {X : Type} [Fintype X] [DecidableEq X] (G : SimpleGraph X) (ids : X → Fin N) (z : X)
    (hinj : Set.InjOn ids {u | InBall G (T+1) z u}) :
    MeasurableSet {W : Fin N → PrivateTape | z ∈ (translate P n adv N).candidates G ids W T} := by
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  have hset : {W : Fin N → PrivateTape | z ∈ (translate P n adv N).candidates G ids W T} =
      (fun W : Fin N → PrivateTape => localOutput P n adv T
        (fun j => (sortedNbrs G ids (e.symm j)).map e) (fun j => (ids (e.symm j)).val + 1)
        (fun j => W (ids (e.symm j))) (e z)) ⁻¹' {true} := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [candidates_translate P n adv N G ids W T z hinj]
    rw [localOutput_map P n adv e e.injective (sortedNbrs G ids)
      (fun j => (sortedNbrs G ids (e.symm j)).map e) (fun x => (ids x).val + 1)
      (fun j => (ids (e.symm j)).val + 1) (fun x => W (ids x)) (fun j => W (ids (e.symm j)))
      (fun x => by simp) (fun x => by simp) (fun x => by simp) T z]
  rw [hset]
  have hm := hP (Fintype.card X) n adv T (fun j => (sortedNbrs G ids (e.symm j)).map e)
    (fun j => (ids (e.symm j)).val + 1) (e z)
  have hW : Measurable (fun W : Fin N → PrivateTape => fun j : Fin (Fintype.card X) => W (ids (e.symm j))) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  exact (hm.comp hW) (measurableSet_singleton true)
end Correct
end
end MISBridge
end
section
namespace MISBridge
theorem log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt hx.le]
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith
theorem log_two_gt : (0.69 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith
theorem log_two_lt : Real.log 2 < 0.7 := by
  have := Real.log_two_lt_d9; linarith
theorem part3_real (s T D L σ : ℝ) (hs0 : 0 ≤ s) (hT0 : 0 ≤ T) (hL1 : 1 ≤ L)
    (hsL : s ≤ 1.45 * L) (hTL : T * L < σ * D / 20000) (hσ1 : σ ≤ 1)
    (hLD : L * 200 ≤ D) : (s+1)*(T+2) + 2 ≤ D := by
  have hD0 : 0 ≤ D := by linarith
  have h1 : s*T ≤ 1.45*L*T := mul_le_mul_of_nonneg_right hsL hT0
  have h2 : T ≤ T*L := le_mul_of_one_le_right hT0 hL1
  have h3 : σ*D ≤ D := mul_le_of_le_one_left hD0 hσ1
  have h4 : L*T = T*L := mul_comm _ _
  have h5 : (s+1)*(T+2) + 2 = s*T + 2*s + T + 4 := by ring
  rw [h5]
  have h6 : 200 ≤ D := by linarith
  linarith
theorem part4_real (T D L σ q : ℝ) (hT0 : 0 ≤ T) (hD : 0 < D) (hTL : T * L < σ * D / 20000)
    (hLq : L ≤ 2 * q) (hq : q * q = D) (hq0 : 0 ≤ q) (hσq : 60000 ≤ σ * q) :
    5000 * (T + 3) * L / D < 3 * σ / 4 := by
  have h1 : 60000 * q ≤ σ * q * q := mul_le_mul_of_nonneg_right hσq hq0
  have h2 : σ * q * q = σ * D := by rw [mul_assoc, hq]
  have h3 : 5000 * (T + 3) * L = 5000 * (T * L) + 15000 * L := by ring
  rw [div_lt_iff₀ hD, h3]
  linarith
theorem params_good (σ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ nσ : ℕ, 3 ≤ nσ ∧ ∀ n : ℕ, nσ ≤ n → ∀ T : ℕ,
      (T : ℝ) < σ / 100000 * Real.log n / Real.log (Real.log n) →
      2^20 ≤ (Nat.log 2 n - 2) / 6 ∧ 2 * 2^(6 * ((Nat.log 2 n - 2) / 6) + 1) ≤ n ∧
      (Nat.log 2 ((Nat.log 2 n - 2) / 6) + 1) * (T + 2) + 2 ≤ (Nat.log 2 n - 2) / 6 ∧
      5000 * ((T : ℝ) + 3) * Real.log ((Nat.log 2 n - 2) / 6 : ℕ) / ((Nat.log 2 n - 2) / 6 : ℕ)
        < 3 * σ / 4 := by
  set D₁ : ℕ := max (2^20) ⌈(60000 / σ)^2⌉₊ with hD₁
  refine ⟨2^(6*D₁+8), ?_, ?_⟩
  · calc 3 ≤ 2^2 := by norm_num
      _ ≤ 2^(6*D₁+8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  intro n hn T hT
  set L2 := Nat.log 2 n with hL2
  set D := (L2 - 2) / 6 with hD
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hn; have := Nat.one_le_two_pow (n := 6*D₁+8); omega
  have hL2ge : 6*D₁+8 ≤ L2 := by
    rw [hL2]; exact Nat.le_log_of_pow_le (by norm_num) hn
  have hDge : D₁ + 1 ≤ D := by omega
  have hD20 : 2^20 ≤ D := by
    have h1 : 2^20 ≤ D₁ := le_max_left _ _
    omega
  have h6D : 6*D+2 ≤ L2 := by omega
  have hL2lt : L2 + 1 ≤ 6*D+8 := by omega
  have hpow_le : 2^(6*D+2) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) h6D) (Nat.pow_log_le_self 2 hn0)
  have hn_lt : n < 2^(6*D+8) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) hL2lt)
  have hfit : 2 * 2^(6*D+1) ≤ n := by
    calc 2 * 2^(6*D+1) = 2^(6*D+2) := by ring
      _ ≤ n := hpow_le
  have hDr : (2:ℝ)^20 ≤ (D:ℝ) := by exact_mod_cast hD20
  have hDpos : (0:ℝ) < D := lt_of_lt_of_le (by positivity) hDr
  have hσD : (60000 / σ)^2 ≤ (D:ℝ) := by
    have h1 : (60000 / σ)^2 ≤ (⌈(60000 / σ)^2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈(60000 / σ)^2⌉₊ : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast le_trans (le_max_right _ _) (by omega : D₁ ≤ D)
    linarith
  have hsqrtD : 60000 / σ ≤ Real.sqrt D := by
    rw [show (60000/σ) = Real.sqrt ((60000/σ)^2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hσD
  have hlogD_sqrt := log_le_two_sqrt D hDpos
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
  have hsqrt_sq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hlogD1 : 1 ≤ Real.log D := by
    have : Real.exp 1 ≤ (D:ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log D := Real.log_le_log (Real.exp_pos 1) this
  have hl2a := log_two_gt
  have hl2b := log_two_lt
  have hnr_pos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hlogn_lt : Real.log n < 5 * D := by
    have h1 : Real.log n < Real.log ((2:ℝ)^(6*D+8)) :=
      Real.log_lt_log hnr_pos (by exact_mod_cast hn_lt)
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : ((6:ℝ)*D+8) * Real.log 2 < ((6:ℝ)*D+8) * 0.7 :=
      mul_lt_mul_of_pos_left hl2b (by positivity)
    nlinarith
  have hlogn_ge : 4 * (D:ℝ) ≤ Real.log n := by
    have h1 : Real.log ((2:ℝ)^(6*D+2)) ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : ((6:ℝ)*D+2) * 0.69 < ((6:ℝ)*D+2) * Real.log 2 :=
      mul_lt_mul_of_pos_left hl2a (by positivity)
    nlinarith
  have hloglog : Real.log D ≤ Real.log (Real.log n) :=
    Real.log_le_log hDpos (by linarith)
  have hlogDpos : 0 < Real.log D := by linarith
  have hT' : (T:ℝ) < σ * D / (20000 * Real.log D) := by
    calc (T:ℝ) < σ / 100000 * Real.log n / Real.log (Real.log n) := hT
      _ ≤ σ / 100000 * (5 * D) / Real.log D := by
        apply div_le_div₀ (by positivity) (by gcongr) hlogDpos hloglog
      _ = σ * D / (20000 * Real.log D) := by field_simp; ring
  have hTD : (T:ℝ) * Real.log D < σ * D / 20000 := by
    have h1 := (lt_div_iff₀ (by positivity : (0:ℝ) < 20000 * Real.log D)).mp hT'
    have h2 : (T:ℝ) * (20000 * Real.log D) = 20000 * ((T:ℝ) * Real.log D) := by ring
    rw [h2] at h1
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 20000)]
    linarith
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hpart3 : (Nat.log 2 D + 1) * (T + 2) + 2 ≤ D := by
    set s := Nat.log 2 D with hs
    have hsr : (s:ℝ) * Real.log 2 ≤ Real.log D := by
      have h2s : (2:ℝ)^s ≤ D := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : D ≠ 0)
      have := Real.log_le_log (by positivity) h2s
      rwa [Real.log_pow] at this
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
    have hs_le : (s:ℝ) ≤ 1.45 * Real.log D := by
      have h1 : (s:ℝ) * 0.69 ≤ (s:ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hl2a.le hs0
      linarith
    have hlogsmall : Real.log D * 200 ≤ D := by
      have h10 : (2:ℝ)^10 ≤ Real.sqrt D := by
        rw [show ((2:ℝ)^10) = Real.sqrt (((2:ℝ)^10)^2) by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by linarith [show ((2:ℝ)^10)^2 ≤ (2:ℝ)^20 by norm_num])
      have h11 : (2:ℝ)^10 * Real.sqrt D ≤ Real.sqrt D * Real.sqrt D :=
        mul_le_mul_of_nonneg_right h10 hsqrt_pos.le
      linarith
    have hsD := part3_real s T D (Real.log D) σ hs0 hT0 hlogD1 hs_le hTD hσ1 hlogsmall
    have : (((s + 1) * (T + 2) + 2 : ℕ) : ℝ) ≤ D := by push_cast; linarith
    exact_mod_cast this
  have hpart4 : 5000 * ((T : ℝ) + 3) * Real.log D / D < 3 * σ / 4 := by
    have hσq : 60000 ≤ σ * Real.sqrt D := by
      have := (div_le_iff₀ hσ).mp hsqrtD; linarith
    exact part4_real T D (Real.log D) σ (Real.sqrt D) hT0 hDpos hTD hlogD_sqrt hsqrt_sq
      hsqrt_pos.le hσq
  exact ⟨hD20, hfit, hpart3, hpart4⟩
end MISBridge
end
section
open scoped Classical
namespace MISLocal
noncomputable section
theorem acyclic_of_unique_lower_neighbor {V : Type*} (G : SimpleGraph V)
    (height : V → ℕ)
    (hstep : ∀ {v w}, G.Adj v w → height v + 1 = height w ∨ height w + 1 = height v)
    (hparent : ∀ {v x y}, G.Adj v x → G.Adj v y →
      height x < height v → height y < height v → x = y) : G.IsAcyclic := by
  intro v p hp
  obtain ⟨z,hz,hmax⟩ := p.support.toFinset.exists_max_image height ⟨v,by simp⟩
  have hz' : z ∈ p.support := List.mem_toFinset.mp hz
  let q := p.rotate z hz'
  have hq : q.IsCycle := hp.rotate hz'
  have hbound (u : V) (hu : u ∈ q.support) : height u ≤ height z := by
    have hu' : u ∈ p.support := by
      have hsub := p.toSubgraph_rotate hz'
      have hmem : u ∈ q.toSubgraph.verts := by simpa using hu
      have hpvert : u ∈ p.toSubgraph.verts := by rw [← hsub]; exact hmem
      simpa using hpvert
    exact hmax u (List.mem_toFinset.mpr hu')
  have hs := hstep (SimpleGraph.Walk.adj_snd hq.not_nil)
  have ht := hstep (SimpleGraph.Walk.adj_penultimate hq.not_nil).symm
  have hsl : height q.snd < height z := by
    have := hbound q.snd (q.getVert_mem_support 1)
    rcases hs with hs | hs <;> omega
  have htl : height q.penultimate < height z := by
    have := hbound q.penultimate (q.getVert_mem_support (q.length-1))
    rcases ht with ht | ht <;> omega
  exact hq.snd_ne_penultimate
    (hparent (SimpleGraph.Walk.adj_snd hq.not_nil)
      (SimpleGraph.Walk.adj_penultimate hq.not_nil).symm hsl htl)
def prefixTree (α : Type*) : SimpleGraph (List α) where
  Adj v w := (∃ i, v = i::w) ∨ (∃ i, w = i::v)
  symm := ⟨by intro v w h; exact h.symm⟩
  loopless := ⟨by
    intro w h
    rcases h with ⟨i,h⟩ | ⟨i,h⟩ <;>
      have he := congrArg List.length h <;> simp only [List.length_cons] at he <;> omega⟩
theorem prefixTree_acyclic (α : Type*) : (prefixTree α).IsAcyclic := by
  apply acyclic_of_unique_lower_neighbor _ List.length
  · rintro v w (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro v x y hx hy hxl hyl
    rcases hx with ⟨i,hx⟩ | ⟨i,hx⟩
    · rcases hy with ⟨j,hy⟩ | ⟨j,hy⟩
      · exact (List.cons.inj (hx.symm.trans hy)).2
      · have he := congrArg List.length hy
        simp only [List.length_cons] at he
        omega
    · have he := congrArg List.length hx
      simp only [List.length_cons] at he
      omega
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace FiniteTree
variable {α : Type*} [DecidableEq α]
def Reduced : List α → Prop
  | [] => True
  | [_] => True
  | i::j::w => i ≠ j ∧ Reduced (j::w)
omit [DecidableEq α] in
theorem reduced_tail {i : α} {w : List α} (h : Reduced (i::w)) : Reduced w := by
  cases w with
  | nil => trivial
  | cons j w => exact h.2
def rawToggle (i : α) : List α → List α
  | [] => [i]
  | j::w => if j = i then w else i::j::w
theorem rawToggle_reduced (i : α) {w : List α} (h : Reduced w) : Reduced (rawToggle i w) := by
  cases w with
  | nil => trivial
  | cons j w =>
    by_cases hj : j = i
    · simpa only [rawToggle,if_pos hj] using reduced_tail h
    · simpa only [rawToggle,if_neg hj,Reduced] using And.intro (Ne.symm hj) h
theorem rawToggle_involutive (i : α) {w : List α} (h : Reduced w) : rawToggle i (rawToggle i w) = w := by
  cases w with
  | nil => simp [rawToggle]
  | cons j w =>
    by_cases hj : j = i
    · subst j
      cases w with
      | nil => simp [rawToggle]
      | cons j w =>
        have hj : j ≠ i := Ne.symm h.1
        simp [rawToggle,hj]
    · simp [rawToggle,hj]
theorem rawToggle_length (i : α) (w : List α) : (rawToggle i w).length ≤ w.length+1 := by
  cases w <;> simp only [rawToggle,List.length_nil,List.length_cons]
  · omega
  · split
    · omega
    · simp only [List.length_cons]
      omega
def Word (α : Type*) (L : ℕ) := {w : List α // Reduced w ∧ w.length ≤ L}
instance [Finite α] (L : ℕ) : Finite (Word α L) :=
  Set.Finite.to_subtype ((List.finite_length_le α L).subset (fun _ h => h.2))
instance [Fintype α] (L : ℕ) : Fintype (Word α L) := Fintype.ofFinite _
def emptyWord (L : ℕ) : Word α L := ⟨[],by simp [Reduced]⟩
def toggle (L : ℕ) (i : α) (w : Word α L) : Word α L :=
  if h : (rawToggle i w.val).length ≤ L then
    ⟨rawToggle i w.val,rawToggle_reduced i w.property.1,h⟩ else w
theorem toggle_involutive (L : ℕ) (i : α) : Function.Involutive (toggle L i) := by
  intro w
  by_cases h : (rawToggle i w.val).length ≤ L
  · have he := rawToggle_involutive i w.property.1
    have hh : (rawToggle i (rawToggle i w.val)).length ≤ L := by rw [he]; exact w.property.2
    apply Subtype.ext
    have h1 : toggle L i w = ⟨rawToggle i w.val, rawToggle_reduced i w.property.1, h⟩ := dif_pos h
    rw [h1]
    have h3 : toggle L i (⟨rawToggle i w.val, rawToggle_reduced i w.property.1, h⟩ : Word α L) =
        ⟨rawToggle i (rawToggle i w.val), rawToggle_reduced i (rawToggle_reduced i w.property.1), hh⟩ :=
      dif_pos hh
    rw [h3]
    exact he
  · have h1 : toggle L i w = w := dif_neg h
    rw [h1, h1]
def generator (L : ℕ) (i : α) : Equiv.Perm (Word α L) :=
  ⟨toggle L i,toggle L i,toggle_involutive L i,toggle_involutive L i⟩
theorem generator_sq (L : ℕ) (i : α) : generator L i * generator L i = 1 := by
  ext w
  exact toggle_involutive L i w
theorem generator_val {L : ℕ} (i : α) (w : Word α L) (h : w.val.length < L) :
    (generator L i w).val = rawToggle i w.val := by
  have hb : (rawToggle i w.val).length ≤ L := le_trans (rawToggle_length i _) (by omega)
  have h2 : toggle L i w = ⟨rawToggle i w.val, rawToggle_reduced i w.property.1, hb⟩ := dif_pos hb
  show (toggle L i w).val = _
  rw [h2]
theorem generator_empty {L : ℕ} (hL : 1 ≤ L) (i : α) :
    (generator L i (emptyWord L)).val = [i] :=
  generator_val i (emptyWord L) (by simp only [emptyWord,List.length_nil]; omega)
def product (L : ℕ) : List α → Equiv.Perm (Word α L)
  | [] => 1
  | i::w => generator L i * product L w
theorem product_toggle (L : ℕ) (i : α) {w : List α} (h : Reduced w) :
    product L (rawToggle i w) = generator L i * product L w := by
  cases w with
  | nil => simp [rawToggle,product]
  | cons j w =>
    by_cases hj : j = i
    · subst j
      simp [rawToggle,product,← mul_assoc,generator_sq]
    · simp only [rawToggle,if_neg hj,product]
theorem product_eval (L : ℕ) {w : List α} (h : Reduced w) (hL : w.length ≤ L) :
    (product L w (emptyWord L)).val = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hwL : w.length < L := by simp only [List.length_cons] at hL; omega
    have hw := ih (reduced_tail h) (Nat.le_of_lt hwL)
    change (generator L i (product L w (emptyWord L))).val = i::w
    rw [generator_val i _ (by rw [hw]; exact hwL),hw]
    cases w with
    | nil => rfl
    | cons j w => simp only [rawToggle,if_neg (Ne.symm h.1)]
theorem product_eval_injective (L : ℕ) : Function.Injective (fun w : Word α L => product L w.val) := by
  intro w z h
  have he := congrArg (fun p : Equiv.Perm (Word α L) => (p (emptyWord L)).val) h
  try dsimp only at he
  rw [product_eval L w.property.1 w.property.2,product_eval L z.property.1 z.property.2] at he
  exact Subtype.ext he
end FiniteTree
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace FiniteTree
open TreeGeometry
variable {D L : ℕ}
abbrev Vertex (D L : ℕ) := Equiv.Perm (Word (Fin D) L)
theorem generator_ne_one (hL : 1 ≤ L) (i : Fin D) : generator L i ≠ 1 := by
  intro h
  have h1 : (generator L i (emptyWord L)).val = [i] := generator_empty hL i
  rw [h] at h1
  change ([] : List (Fin D)) = [i] at h1
  simp at h1
theorem generator_injective (hL : 1 ≤ L) : Function.Injective (generator L (α := Fin D)) := by
  intro i j h
  have he := congrArg (fun p : Vertex D L => (p (emptyWord L)).val) h
  try dsimp only at he
  simpa only [generator_empty hL,List.cons.injEq,and_true] using he
def graph (D L : ℕ) (hL : 1 ≤ L) : SimpleGraph (Vertex D L) where
  Adj p q := ∃ i : Fin D, q = generator L i * p
  symm := ⟨by
    rintro p q ⟨i,rfl⟩
    exact ⟨i,by simp only [← mul_assoc,generator_sq,one_mul]⟩⟩
  loopless := ⟨by
    rintro p ⟨i,hi⟩
    have he : generator L i = 1 := mul_right_cancel (hi.symm.trans (one_mul p).symm)
    exact generator_ne_one hL i he⟩
def neighborEquiv (hL : 1 ≤ L) (p : Vertex D L) : Fin D ≃ (graph D L hL).neighborSet p :=
  Equiv.ofBijective (fun i => ⟨generator L i*p,⟨i,rfl⟩⟩) (by
    constructor
    · intro i j h
      exact generator_injective hL (mul_right_cancel (congrArg Subtype.val h))
    · rintro ⟨q,i,hq⟩
      exact ⟨i,Subtype.ext hq.symm⟩)
theorem graph_regular (hL : 1 ≤ L) (p : Vertex D L) : (graph D L hL).degree p = D := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (neighborEquiv hL p)).symm.trans (Fintype.card_fin D)
def evaluation (root p : Vertex D L) : List (Fin D) := ((p*root⁻¹) (emptyWord L)).val
theorem evaluation_self (root : Vertex D L) : evaluation root root = [] := by
  show ((root*root⁻¹) (emptyWord L)).val = []
  rw [mul_inv_cancel]; rfl
theorem ball_representation (hL : 1 ≤ L) (root : Vertex D L) {t : ℕ} (ht : t ≤ L)
    (p : Vertex D L) (hb : InBall (graph D L hL) t p root) :
    (evaluation root p).length ≤ t ∧ p*root⁻¹ = product L (evaluation root p) := by
  induction t generalizing p with
  | zero => subst p; rw [evaluation_self]; simp [product]
  | succ t ih =>
    rcases hb with hp | ⟨q,hpq,hq⟩
    · subst p; rw [evaluation_self]; simp [product]
    · obtain ⟨hqL,hrep⟩ := ih (by omega) q hq
      obtain ⟨i,hpi⟩ := hpq.symm
      have heval : evaluation root p = rawToggle i (evaluation root q) := by
        change ((p*root⁻¹) (emptyWord L)).val = _
        rw [hpi,mul_assoc]
        exact generator_val i _ (by exact lt_of_le_of_lt hqL (by omega))
      constructor
      · rw [heval]; exact (rawToggle_length i _).trans (by omega)
      · have hred : Reduced (evaluation root q) := ((q*root⁻¹) (emptyWord L)).property.1
        rw [heval,product_toggle L i (w := evaluation root q) hred,← hrep,hpi]
        exact mul_assoc _ _ _
theorem ball_evaluation_injective (hL : 1 ≤ L) (root : Vertex D L) {t : ℕ} (ht : t ≤ L) :
    Set.InjOn (evaluation root) {p | InBall (graph D L hL) t root p} := by
  intro p hp q hq he
  have hpr := (ball_representation hL root ht p (inBall_symm _ t hp)).2
  have hqr := (ball_representation hL root ht q (inBall_symm _ t hq)).2
  exact mul_right_cancel (hpr.trans (he ▸ hqr.symm))
theorem rawToggle_adj (i : Fin D) (w : List (Fin D)) :
    (prefixTree (Fin D)).Adj w (rawToggle i w) := by
  cases w with
  | nil => exact Or.inr ⟨i,rfl⟩
  | cons j w =>
    by_cases hj : j = i
    · simp only [rawToggle,if_pos hj]; exact Or.inl ⟨j,rfl⟩
    · simp only [rawToggle,if_neg hj]; exact Or.inr ⟨i,rfl⟩
theorem evaluation_adj (hL : 1 ≤ L) (root : Vertex D L) {t : ℕ} (ht : t < L)
    {p q : Vertex D L} (hp : InBall (graph D L hL) t root p)
    (ha : (graph D L hL).Adj p q) :
    (prefixTree (Fin D)).Adj (evaluation root p) (evaluation root q) := by
  obtain ⟨i,rfl⟩ := ha
  have hpL := (ball_representation hL root (Nat.le_of_lt ht) p (inBall_symm _ t hp)).1
  have he : evaluation root (generator L i*p) = rawToggle i (evaluation root p) := by
    unfold evaluation
    rw [mul_assoc]
    exact generator_val i _ (hpL.trans_lt ht)
  rw [he]; exact rawToggle_adj i _
theorem edgeRegion_in_ball (hL : 1 ≤ L) (e : (graph D L hL).edgeSet) (t : ℕ) :
    edgeRegion (graph D L hL) e t ⊆ {p | InBall (graph D L hL) (t+1) (edgeLeft (graph D L hL) e) p} := by
  induction t with
  | zero =>
    intro p hp
    change p ∈ e.val at hp
    rw [← edge_endpoints (graph D L hL) e,Sym2.mem_iff] at hp
    rcases hp with hp | hp
    · subst p; exact inBall_self _ 1 _
    · subst p; exact Or.inr ⟨_,endpoint_adj _ e,rfl⟩
  | succ t ih =>
    rintro p (hp | ⟨q,hq,hpq⟩)
    · exact inBall_mono_succ _ _ _ _ (ih hp)
    · exact inBall_append _ (t+1) (ih hq) hpq.symm
theorem graph_edgeRegion_tree (hL : 1 ≤ L) {r : ℕ} (hr : r+1 < L)
    (e : (graph D L hL).edgeSet) : ((graph D L hL).induce (edgeRegion (graph D L hL) e r)).IsTree := by
  refine ⟨edgeRegion_connected _ e r,?_⟩
  let root := edgeLeft (graph D L hL) e
  let f : (graph D L hL).induce (edgeRegion (graph D L hL) e r) →g prefixTree (Fin D) :=
    ⟨fun p => evaluation root p.val,fun {p q} h =>
      evaluation_adj hL root hr (edgeRegion_in_ball hL e r p.property) h⟩
  have hf : Function.Injective f := by
    intro p q h
    exact Subtype.ext (ball_evaluation_injective hL root (Nat.le_of_lt hr)
      (edgeRegion_in_ball hL e r p.property) (edgeRegion_in_ball hL e r q.property) h)
  intro p w hw
  exact prefixTree_acyclic (Fin D) (w.map f) (hw.map hf)
end FiniteTree
end
end MISLocal
end
section
open scoped Classical
namespace MISLocal
noncomputable section
namespace PowerSize
def degree (s : ℕ) := 2^s
def halfClique (D : ℕ) := 2^(2*D)
def bits (D : ℕ) := 6*D+1
def size (s : ℕ) := 2^(bits (degree s))
theorem log_two_bounds : (1/2:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  · have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
theorem cube_le_two_pow {D : ℕ} (hD : 10 ≤ D) : D^3 ≤ 2^D := by
  induction D,hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    rw [pow_succ (2:ℕ) D]
    have h1 : 10*D ≤ D^2 := by nlinarith [Nat.mul_le_mul_left D hD]
    have h2 : 10*D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D*D) hD]
    have hc : (D+1)^3 ≤ 2*D^3 := by nlinarith
    exact hc.trans (by nlinarith)
theorem clique_power (D : ℕ) : 2*halfClique D = 2^(2*D+1) := by
  simp only [halfClique,pow_succ]
  omega
theorem packing_exists {D : ℕ} (hD : 10 ≤ D) :
    Nonempty ((Fin (2*halfClique D) × Fin (bits D)) ↪ (Fin (halfClique D) × Fin (halfClique D))) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin]
  have he : D^3 ≤ halfClique D := (cube_le_two_pow hD).trans
    (pow_le_pow_right' (by omega : 1 ≤ (2:ℕ)) (by omega))
  have hm : 2*bits D ≤ halfClique D := by
    have h1 : 10*D ≤ D^2 := by nlinarith [Nat.mul_le_mul_left D hD]
    have h2 : 10*D^2 ≤ D^3 := by nlinarith [Nat.mul_le_mul_left (D*D) hD]
    unfold bits
    nlinarith
  nlinarith
theorem clique_log_bounds {D : ℕ} (hD : 10 ≤ D) :
    (D:ℝ) ≤ Real.log ((2*halfClique D:ℕ):ℝ) ∧
      Real.log ((2*halfClique D:ℕ):ℝ) ≤ (D:ℝ)^2 := by
  rw [clique_power,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  have hd : (10:ℝ) ≤ D := by exact_mod_cast hD
  have hlog := log_two_bounds
  constructor <;> nlinarith
theorem domination_error_small {D : ℕ} (hD : 10 ≤ D) :
    TreeGeometry.localDominationError (m := halfClique D) D ≤ (1/8:ℝ) := by
  let k : ℝ := ((2*halfClique D:ℕ):ℝ)
  have hk : k = (2:ℝ)^(2*D+1) := by
    dsimp only [k]
    rw [clique_power,Nat.cast_pow,Nat.cast_ofNat]
  have hk1 : k+1 ≤ (2:ℝ)^(2*D+2) := by
    rw [hk,show 2*D+2 = (2*D+1)+1 by omega,pow_succ (2:ℝ) (2*D+1)]
    have hone : (1:ℝ) ≤ 2^(2*D+1) := one_le_pow₀ (by norm_num)
    linarith
  have hlog : Real.log (k+1) ≤ (2*(D:ℝ)+2) := by
    have hh := Real.log_le_log (show 0<k+1 by dsimp [k]; positivity) hk1
    rw [Real.log_pow] at hh
    push_cast at hh
    have h2 := log_two_bounds.2
    nlinarith
  have hcancel : k*(2:ℝ)^(-(D:ℤ)) = 2*(2:ℝ)^D := by
    rw [hk,zpow_neg,zpow_natCast,show 2*D+1 = D+D+1 by omega,pow_succ,pow_add]
    have hp : (2:ℝ)^D ≠ 0 := by positivity
    field_simp
    try ring
  have hcube : (D:ℝ)^3 ≤ (2:ℝ)^D := by exact_mod_cast cube_le_two_pow hD
  have hd : (10:ℝ) ≤ D := by exact_mod_cast hD
  have hexponent : (D:ℝ)*Real.log (k+1)-k*(2:ℝ)^(-(D:ℤ)) ≤ -(D:ℝ) := by
    rw [hcancel]
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (D:ℝ))]
  have hlog8 : Real.log (8:ℝ) ≤ 3 := by
    have he : Real.log (8:ℝ) = 3*Real.log 2 := by
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      norm_num
    rw [he]
    nlinarith [log_two_bounds.2]
  have hexp : Real.exp (-(D:ℝ)) ≤ (1/8:ℝ) := by
    calc
      _ ≤ Real.exp (-Real.log 8) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<8)]; norm_num
  have heq : TreeGeometry.localDominationError (m := halfClique D) D =
      Real.exp ((D:ℝ)*Real.log (k+1)-k*(2:ℝ)^(-(D:ℤ))) := by
    unfold TreeGeometry.localDominationError
    simp only [Nat.cast_add,Nat.cast_one]
    change (k+1)^D*Real.exp (-k*(2:ℝ)^(-(D:ℤ))) = _
    rw [neg_mul,Real.exp_neg,Real.exp_sub,Real.exp_nat_mul (Real.log (k+1)) D,
      Real.exp_log (show 0<k+1 by dsimp [k]; positivity)]
    ring
  rw [heq]
  exact (Real.exp_le_exp.mpr hexponent).trans hexp
end PowerSize
end
end MISLocal
end
section
open MeasureTheory
open scoped Classical
namespace MISBridge
open MISLocal
noncomputable section
theorem ball_square_fit_general {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D T : ℕ} (hreg : ∀ v, G.degree v ≤ D) (root : V)
    (hsmall : (Nat.log 2 D + 1) * (T + 2) + 2 ≤ D) :
    8 * ((ballFinset G (T+2) root).card * (2 * PowerSize.halfClique D))^2 ≤
      2^(PowerSize.bits D) := by
  set s := Nat.log 2 D
  let E := (s+1)*(T+2) + (2*D+1)
  have hb := ballFinset_card_le G hreg (T+2) root
  have hplus : D+1 ≤ 2^(s+1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hL : (ballFinset G (T+2) root).card * (2 * PowerSize.halfClique D) ≤ 2^E := by
    calc
      _ ≤ (D+1)^(T+2) * (2 * PowerSize.halfClique D) := Nat.mul_le_mul_right _ hb
      _ ≤ (2^(s+1))^(T+2) * (2 * PowerSize.halfClique D) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hplus (T+2))
      _ = 2^E := by rw [PowerSize.clique_power, ← pow_mul, ← pow_add]
  have he : 2*E+3 ≤ PowerSize.bits D := by
    simp only [E, PowerSize.bits]
    nlinarith
  calc
    _ ≤ 8 * (2^E)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)
    _ = 2^(2*E+3) := by rw [← pow_mul, Nat.mul_comm E 2, pow_add]; norm_num; ring
    _ ≤ 2^(PowerSize.bits D) := Nat.pow_le_pow_right (by norm_num) he
theorem collision_error_small_general {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D T : ℕ} (hreg : ∀ v, G.degree v ≤ D) (root : V)
    (hsmall : (Nat.log 2 D + 1) * (T + 2) + 2 ≤ D) :
    TreeGeometry.localCollisionError G (m := PowerSize.halfClique D) (b := PowerSize.bits D) T root
      ≤ (1/8:ℝ) := by
  let L := (ballFinset G (T+2) root).card * (2 * PowerSize.halfClique D)
  have hnat := ball_square_fit_general G hreg root hsmall
  have h : (8:ℝ) * (L:ℝ)^2 ≤ ((2^(PowerSize.bits D) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hn : (0:ℝ) < ((2^(PowerSize.bits D) : ℕ) : ℝ) := by positivity
  change (L:ℝ) * ((L:ℝ)-1) / ((2^(PowerSize.bits D) : ℕ) : ℝ) ≤ _
  apply (div_le_iff₀ hn).mpr
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
  nlinarith
theorem main_lower_bound (σ : ℝ) (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ∃ cσ : ℝ, 0 < cσ ∧ cσ = σ / 100000 ∧ ∃ nσ : ℕ, 3 ≤ nσ ∧
    ∀ n : ℕ, nσ ≤ n → ∀ (P : DistributedMIS.LocalLowerBound.LocalProgram) (T : ℕ),
      DistributedMIS.LocalLowerBound.MeasurableProgram P →
      DistributedMIS.LocalLowerBound.CorrectWithAdvice P n T σ →
        cσ * Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (T : ℝ) := by
  obtain ⟨nσ, h3, hgood⟩ := params_good σ hσ hσ₁
  refine ⟨σ / 100000, by positivity, rfl, nσ, h3, ?_⟩
  intro n hn P T hP hc
  by_contra hlt
  push Not at hlt
  have hlt' : (T : ℝ) < σ / 100000 * Real.log n / Real.log (Real.log n) := hlt
  obtain ⟨hD20, hfit2, hsmall, hcap⟩ := hgood n hn T hlt'
  set D := (Nat.log 2 n - 2) / 6 with hDdef
  have hd10 : 10 ≤ D := by omega
  set N := 2^(PowerSize.bits D) with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have h2N : 2 * N ≤ n := by simpa [hN, PowerSize.bits] using hfit2
  let L := T+5
  have hL : 1 ≤ L := by omega
  let G := FiniteTree.graph D L hL
  letI : Nonempty (FiniteTree.Vertex D L) := ⟨1⟩
  have hreg : ∀ v, G.degree v = D := FiniteTree.graph_regular hL
  have hregle : ∀ v, G.degree v ≤ D := fun v => (hreg v).le
  have ht : ∀ e : G.edgeSet, (G.induce (TreeGeometry.edgeRegion G e (T+3))).IsTree :=
    FiniteTree.graph_edgeRegion_tree hL (by omega)
  let color : Fin D := ⟨0, by omega⟩
  let e : G.edgeSet := ⟨s(1, FiniteTree.generator L color), ⟨color, by simp⟩⟩
  obtain ⟨pack⟩ := PowerSize.packing_exists hd10
  have hk : 1 ≤ 2 * PowerSize.halfClique D := by
    have hp : 1 ≤ PowerSize.halfClique D := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hd : D - 1 + 1 = D := Nat.sub_add_cancel (by omega)
  have hlog := PowerSize.clique_log_bounds hd10
  have hsq := ball_square_fit_general G hregle (TreeGeometry.edgeLeft G e) hsmall
  have hfitb : (ballFinset G (T+2) (TreeGeometry.edgeLeft G e)).card * (2 * PowerSize.halfClique D)
      ≤ 2^(PowerSize.bits D) := by
    have hl : ∀ x : ℕ, x ≤ 8 * x^2 := by intro x; nlinarith
    exact (hl _).trans hsq
  let A := translate P n (N-1) N
  let ν : Measure (Fin N → DistributedMIS.LocalLowerBound.PrivateTape) :=
    Measure.pi (fun _ => DistributedMIS.LocalLowerBound.tapeMeasure)
  have ho := TreeGeometry.local_size_obstruction' G pack A ν T (d := D-1)
    (by intro v; rw [hd]; exact hreg v) ht e hfitb (1 - σ) (by linarith)
    (by
      intro K
      have h := translate_correct P n T N σ hN1 h2N hc K
      have h1 : 1 - (1 - σ) = σ := by ring
      rw [h1]; exact h)
    (by
      intro M z hinj
      apply translate_measurable P hP n (N-1) N T (TreeGeometry.cliqueBlowup G M)
        (TreeGeometry.extractedIdentifiers G pack M) z
      intro a ha b hb hab
      exact hinj (TreeGeometry.blowup_ball_skeleton G M (T+1) z a ha) (TreeGeometry.blowup_ball_skeleton G M (T+1) z b hb) hab)
    (by rw [hd]; omega) hk (by rw [hd]; exact hlog.1) (by rw [hd]; exact hlog.2)
  rw [hd] at ho
  have hδ := collision_error_small_general G hregle (TreeGeometry.edgeLeft G e) hsmall
  have hγ := PowerSize.domination_error_small hd10
  have hcap' : occupancyCap (T+3) (D:ℝ) < 3 * σ / 4 := by
    unfold occupancyCap
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    push_cast
    exact hcap
  have hlow : 3 * σ / 4 ≤ (1 - (1 - σ)) *
      (1 - TreeGeometry.localCollisionError G (m := PowerSize.halfClique D) (b := PowerSize.bits D) T
        (TreeGeometry.edgeLeft G e) - TreeGeometry.localDominationError (m := PowerSize.halfClique D) D) := by
    have h1 : 1 - (1 - σ) = σ := by ring
    rw [h1]
    nlinarith
  linarith
end
end MISBridge
end


