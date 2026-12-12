-- Prove2me | Definitions.hex_61.hex_be.Def_ECSite
-- name    : ECSite
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:25:49.369797+00:00
-- url     : https://prove2.me/theorems/61be804d-9eb0-547d-bec0-ae781e714dbe
-- title:
--   Uncertainty conditional on earlier measurements
-- statement:
--   The rank condition gives an uncertainty bound in three bases at one position of a tensor product. It holds conditionally on each compatible history of earlier measurements, so the chain rule gives a bound for the complete string.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.3, pp. 14–17.

import Definitions.hex_f9.hex_58.Def_ECSubsystems
import Definitions.hex_61.hex_49.Def_ECStatistics

-- EntanglementCost.Binary.History
/-!
# Retaining the entire measurement history

For a family U of earlier parities and a new family T, the entropy
increment decreases when U is enlarged. When the full history is
commuting, one posterior ensemble gives every new increment.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy EntropyTwirl Channels
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

def perpendicular (B : LinearMap.BilinForm K V) (J T : Submodule K V) :=
  ∀ v ∈ T, J ≤ LinearMap.ker (B v)

def gain (ρ : DensityMatrix d) (J T : Submodule K V) := reading P ρ (J ⊔ T) - reading P ρ J

theorem gain_le (ρ : DensityMatrix d) {U J : Submodule K V} (h : U ≤ J) (T : Submodule K V) :
    gain P ρ J T ≤ gain P ρ U T := by
  have a := commutingTwirlEntropy (P.operators J) (P.operators T) (P.commute J T)
    ((P.average U).output ρ)
  change reading P ρ U +
      ((P.average J).output ((P.average T).output ((P.average U).output ρ))).vonNeumann ≤
      ((P.average J).output ((P.average U).output ρ)).vonNeumann +
      ((P.average T).output ((P.average U).output ρ)).vonNeumann at a
  rw [P.average_sup T U,P.average_sup,P.average_sup,sup_comm T U,← sup_assoc,
    sup_eq_left.mpr h] at a
  change reading P ρ U + reading P ρ (J ⊔ T) ≤ reading P ρ J + reading P ρ (U ⊔ T) at a
  unfold gain
  linarith only [a]

theorem resolve_history (J : Submodule K V) (comm : perpendicular B J J) :
    ∃ M : Resolution (Space (finrank K J)) d, Resolves P J M := by
  let n := finrank K J
  let e : Space n ≃ₗ[K] J := LinearEquiv.ofFinrankEq _ _ (space_dim n)
  let L := J.subtype.comp e.toLinearMap
  have iso (x y) : B (L x) (L y) = 0 := comm _ (e x).property (e y).property
  obtain ⟨R⟩ := lift_exists P L iso
  have eq : LinearMap.range L = J := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact (e x).property
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,by simp [L]⟩
  refine ⟨R.measurement (dot n) (dot_nd n),?_⟩
  have r := R.resolves (dot n) (dot_nd n)
  rwa [eq] at r

theorem gain_history {ρ : DensityMatrix d} (pure : IsPure ρ) (J : Submodule K V)
    (comm : perpendicular B J J) :
    ∃ (p : Space (finrank K J) → ℝ) (τ : Space (finrank K J) → DensityMatrix d),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, IsPure (τ i)) ∧
    ∀ T : Submodule K V, perpendicular B J T →
      gain P ρ J T = ∑ i, p i * reading P (τ i) T := by
  obtain ⟨M,r⟩ := resolve_history P J comm
  obtain ⟨τ,pos,h,eq⟩ := r.increments pure
  exact ⟨M.probability ρ,τ,pos,M.probabilities ρ,h,eq⟩

omit [Nonempty d] in
theorem reading_bot {ρ : DensityMatrix d} (pure : IsPure ρ) : reading P ρ ⊥ = 0 := by
  have e : (P.average ⊥).output ρ = ρ := by
    apply DensityMatrix.ext
    simp only [KrausChannel.output_matrix,Paulis.average,KrausChannel.uniformUnitary,
      KrausChannel.randomUnitary_map,Paulis.operators]
    have z : (default : (⊥ : Submodule K V)).val = 0 := (default : (⊥ : Submodule K V)).property
    simp [z,P.zero]
  rw [reading,e,zero_of_pure pure]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.RankPair
/-!
# Rank of a pair of parity measurements

A radical vector splits into two vectors, each orthogonal to the other
measurement. The rank appearing in the counting lemma is therefore a
lower bound on half the rank of the commutation form on the sum.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Submodule LinearMap.BilinForm Nonadditivity Entropy
open scoped Classical
variable {b : ℕ} {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V}

def pairRank (D E : Sub b) :=
  finrank K E - finrank K ((dot b).orthogonal D ⊓ E : Sub b)

theorem rank_le (D E : Sub b) : pairRank D E ≤ pairRank E D := by
  let T := (dot b).orthogonal
  have sub : T (D ⊔ T E) ≤ T D ⊓ E := by
    intro v hv
    constructor
    · exact fun x hx => hv x (Submodule.mem_sup_left hx)
    · have h : v ∈ T (T E) := fun x hx => hv x (Submodule.mem_sup_right hx)
      change v ∈ (dot b).orthogonal ((dot b).orthogonal E) at h
      rwa [orthogonal_orthogonal (dot_nd b) (dot_refl b)] at h
  have dim (S : Sub b) : finrank K (T S) = b - finrank K S := by
    rw [show T S = (dot b).orthogonal S from rfl,finrank_orthogonal (dot_nd b),space_dim]
  have h := Submodule.finrank_mono sub
  have k := finrank_sup_add_finrank_inf_eq D (T E)
  rw [dim] at h
  rw [dim E,inf_comm] at k
  have le : finrank K E ≤ b := E.finrank_le.trans_eq (space_dim _)
  unfold pairRank
  unfold T at *
  omega

variable (f g : Space b →ₗ[K] V)

omit [DecidableEq V] [Fintype V] in
theorem axis_separation (cross : ∀ x y, B (f x) (g y) = dot b x y)
    (iso : ∀ x y, B (f x) (f y) = 0) (D E : Sub b) :
    Function.Injective f ∧ Function.Injective g ∧ Disjoint (D.map f) (E.map g) := by
  have i : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply (dot_nd b).1
    intro v
    rw [map_sub,LinearMap.sub_apply,← cross,← cross,e,sub_self]
  have j : Function.Injective g := by
    intro x y e
    apply sub_eq_zero.mp
    apply (dot_nd b).2
    intro v
    rw [map_sub,← cross,← cross,e,sub_self]
  refine ⟨i,j,disjoint_def.mpr ?_⟩
  rintro v ⟨x,_,rfl⟩ ⟨y,_,h⟩
  have z : y = 0 := (dot_nd b).2 _ fun t => by rw [← cross,h,iso]
  rw [← h,z,map_zero]

theorem rank_pair (alt : B.IsAlt)
    (cross : ∀ x y, B (f x) (g y) = dot b x y)
    (iso : ∀ x y, B (f x) (f y) = 0) (iso' : ∀ x y, B (g x) (g y) = 0)
    (D E : Sub b) (P : Paulis B d) {ρ : DensityMatrix d} (pure : IsPure ρ) :
    (pairRank D E : ℝ) * Real.log 2 ≤ ((P.average (D.map f)).output ρ).vonNeumann +
      ((P.average (E.map g)).output ρ).vonNeumann := by
  obtain ⟨i,j,disj⟩ := axis_separation f g cross iso D E
  let S := D.map f ⊔ E.map g
  let R := LinearMap.ker (B.restrict S).flip
  let A := (dot b).orthogonal E ⊓ D
  let C := (dot b).orthogonal D ⊓ E
  have sub : R.map S.subtype ≤ A.map f ⊔ C.map g := by
    rintro _ ⟨v,hv,rfl⟩
    have zero (x : V) (hx : x ∈ S) : B x v.val = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hv) (⟨x,hx⟩ : S)
    obtain ⟨z,⟨x,hx,rfl⟩,w,⟨y,hy,rfl⟩,eq⟩ := Submodule.mem_sup.mp v.property
    refine Submodule.mem_sup.mpr ⟨_,⟨x,⟨?_,hx⟩,rfl⟩,_,⟨y,⟨?_,hy⟩,rfl⟩,eq⟩
    · intro u hu
      have h := zero (g u) ((show E.map g ≤ S from le_sup_right) (Submodule.mem_map_of_mem hu))
      rw [← eq,map_add,iso',add_zero] at h
      exact dot_refl b x u ((cross x u).symm.trans (alt.isRefl _ _ h))
    · intro u hu
      have h := zero (f u) ((show D.map f ≤ S from le_sup_left) (Submodule.mem_map_of_mem hu))
      rw [← eq,map_add,iso,zero_add] at h
      exact (cross u y).symm.trans h
  have r := Submodule.finrank_mono sub
  rw [finrank_map_subtype_eq] at r
  have r' := finrank_sup_add_finrank_inf_eq (A.map f) (C.map g)
  have dim := finrank_sup_add_finrank_inf_eq (D.map f) (E.map g)
  have df (U : Sub b) : finrank K (U.map f) = finrank K U := (U.equivMapOfInjective f i).finrank_eq.symm
  have dg (U : Sub b) : finrank K (U.map g) = finrank K U := (U.equivMapOfInjective g j).finrank_eq.symm
  rw [df,dg] at r'
  rw [disj.eq_bot,finrank_bot,add_zero,df,dg] at dim
  have h : 2 * pairRank D E + finrank K R ≤ finrank K S := by
    have hle := rank_le D E
    have x : finrank K A ≤ finrank K D := finrank_mono inf_le_right
    have y : finrank K C ≤ finrank K E := finrank_mono inf_le_right
    change finrank K E - finrank K C ≤ finrank K D - finrank K A at hle
    change 2 * (finrank K E - finrank K C) + _ ≤ finrank K (D.map f ⊔ E.map g : Submodule K V)
    omega
  have hc : 2 * (pairRank D E : ℝ) + finrank K R ≤ finrank K S := by exact_mod_cast h
  rw [← le_div_iff₀ Scalar.log_two_pos,add_div]
  apply le_trans _ (P.rank_uncertainty alt _ _ disj ρ pure)
  change (pairRank D E:ℝ) ≤ ((finrank K S:ℝ) - finrank K R)/2
  linarith only [hc]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Transverse
/-! Two transverse isotropic families give a full uncertainty bound. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Submodule Nonadditivity Entropy
open scoped Classical
variable {V d G : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [AddCommGroup G] [Module K G] [Fintype G]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V}

theorem transverse (P : Paulis B d) (alt : B.IsAlt) (f g : G →ₗ[K] V)
    (iso : ∀ x y, B (f x) (f y) = 0) (iso' : ∀ x y, B (g x) (g y) = 0)
    (left : ∀ x, (∀ y, B (f x) (g y) = 0) → x = 0)
    (right : ∀ y, (∀ x, B (f x) (g y) = 0) → y = 0)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    finrank K G * Real.log 2 ≤ reading P ρ (LinearMap.range f) +
      reading P ρ (LinearMap.range g) := by
  let S := LinearMap.range f ⊔ LinearMap.range g
  have fi : Function.Injective f := by
    intro x y e
    apply sub_eq_zero.mp
    apply left
    intro z
    rw [map_sub,e,sub_self,map_zero,LinearMap.zero_apply]
  have gi : Function.Injective g := by
    intro x y e
    apply sub_eq_zero.mp
    apply right
    intro z
    rw [map_sub,e,sub_self,map_zero]
  have disj : Disjoint (LinearMap.range f) (LinearMap.range g) := by
    refine disjoint_def.mpr ?_
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have h : x = 0 := left x fun z => by rw [← hy,iso']
    rw [h,map_zero]
  have rad : LinearMap.ker (B.restrict S).flip = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    have zero (x : V) (hx : x ∈ S) : B x v.val = 0 :=
      DFunLike.congr_fun (LinearMap.mem_ker.mp hv) (⟨x,hx⟩ : S)
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,e⟩ := Submodule.mem_sup.mp v.property
    have a : x = 0 := by
      apply left
      intro z
      have h := zero (g z) ((show LinearMap.range g ≤ S from le_sup_right) (LinearMap.mem_range_self g z))
      rw [← e,map_add,iso',add_zero] at h
      exact alt.isRefl _ _ h
    have c : y = 0 := by
      apply right
      intro z
      have h := zero (f z) ((show LinearMap.range f ≤ S from le_sup_left) (LinearMap.mem_range_self f z))
      rwa [← e,map_add,iso,zero_add] at h
    exact Subtype.ext (e.symm.trans (by simp [a,c]))
  have dim := finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  rw [disj.eq_bot,finrank_bot,add_zero,LinearMap.finrank_range_of_inj fi,
    LinearMap.finrank_range_of_inj gi] at dim
  rw [← le_div_iff₀ Scalar.log_two_pos,add_div]
  apply le_trans _ (P.rank_uncertainty alt _ _ disj ρ pure)
  change (finrank K G:ℝ) ≤ ((finrank K S:ℝ) - finrank K (LinearMap.ker (B.restrict S).flip))/2
  rw [rad,finrank_bot,show finrank K S = _ from dim,Nat.cast_add,Nat.cast_zero]
  linarith

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.JointAxes
/-! Flipping the first setting changes both bases. This yields a
two-register uncertainty bound without any independence assumption. -/
noncomputable section
namespace EntanglementCost.Binary.Site
open Module Nonadditivity Entropy
open scoped Classical
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ} {B : LinearMap.BilinForm K V}
  (F : Site B b)

def pair (i : Fin 6) : (Space b × Space b) →ₗ[K] V :=
  (F.X i).coprod (F.right.Y (secondAxis i))

omit [Fintype V] [DecidableEq V] in
theorem range_pair (i : Fin 6) : LinearMap.range (F.pair i) = F.both i := by
  ext v
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  · intro h
    obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨(x,y),rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem pair_cross (alt : B.IsAlt) (i j : Fin 6) (x y : Space b × Space b) :
    B (F.pair i x) (F.pair j y) =
      B (F.left.Y (firstAxis i) x.1) (F.left.Y (firstAxis j) y.1) +
      B (F.right.Y (secondAxis i) x.2) (F.right.Y (secondAxis j) y.2) := by
  have zero (r s u v) := alt.isRefl _ _ (F.cross r s u v)
  simp only [pair,X,LinearMap.coprod_apply,map_add,LinearMap.add_apply,
    F.cross,zero,zero_add,add_zero]

theorem joint_lower (P : Paulis B d) (alt : B.IsAlt) (i j : Fin 6)
    (different : firstAxis i ≠ firstAxis j) (other : secondAxis i ≠ secondAxis j)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    2 * b * Real.log 2 ≤ reading P ρ (F.both i) + reading P ρ (F.both j) := by
  have iso (k x y) : B (F.pair k x) (F.pair k y) = 0 := by
    rw [F.pair_cross alt,F.left.iso,F.right.iso,zero_add]
  have cross (x y) : B (F.pair i x) (F.pair j y) = dot b x.1 y.1 + dot b x.2 y.2 := by
    rw [F.pair_cross alt,F.left.cross _ _ different,F.right.cross _ _ other]
  have l (x) (h : ∀ y, B (F.pair i x) (F.pair j y) = 0) : x = 0 := by
    apply Prod.ext
    · apply (dot_nd b).1
      intro t
      simpa [cross] using h (t,0)
    · apply (dot_nd b).1
      intro t
      simpa [cross] using h (0,t)
  have r (y) (h : ∀ x, B (F.pair i x) (F.pair j y) = 0) : y = 0 := by
    apply Prod.ext
    · apply (dot_nd b).2
      intro t
      simpa [cross] using h (t,0)
    · apply (dot_nd b).2
      intro t
      simpa [cross] using h (0,t)
  have q := transverse P alt _ _ (iso i) (iso j) l r pure
  rw [F.range_pair,F.range_pair,finrank_prod,space_dim,Nat.cast_add,← two_mul] at q
  exact q

theorem both_total (P : Paulis B d) (alt : B.IsAlt) {ρ : DensityMatrix d} (pure : IsPure ρ) :
    6 * b * Real.log 2 ≤ ∑ i, reading P ρ (F.both i) := by
  let s (x : Fin 2) (l : Fin 3) := setting.symm (x,l)
  have step (l : Fin 3) : 2 * b * Real.log 2 ≤
      reading P ρ (F.both (s 0 l)) + reading P ρ (F.both (s 1 l)) := by
    apply F.joint_lower P alt _ _ _ _ pure
    · simp [s,firstAxis]
    · simp [s,secondAxis,firstAxis]
  have k := Finset.sum_le_sum (s:=Finset.univ) fun i _ => step i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_add_distrib] at k
  push_cast at k
  rw [← Equiv.sum_comp setting.symm (fun i => reading P ρ (F.both i)),
    Fintype.sum_prod_type,Fin.sum_univ_two]
  unfold s at k
  linarith only [k]

end EntanglementCost.Binary.Site

end

-- EntanglementCost.Binary.Coarse
/-! Merging outcomes of a projective measurement. The state before
measurement may be entangled with any number of other registers. -/
noncomputable section
namespace EntanglementCost.Binary.Resolution
open Finset Nonadditivity Entropy
open scoped Classical Matrix
variable {I J d : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype d] [DecidableEq d] (M : Resolution I d) (f : I → J)

def law {ρ : DensityMatrix d} (pure : IsPure ρ) : Law I where
  p := M.probability ρ
  pos i := (M.posterior ρ pure i).choose_spec.1
  total := M.probabilities ρ

theorem linear_prob (ρ : DensityMatrix d) (i : I) :
    M.probability ρ i = (M.E i * ρ.matrix).trace.re := by
  rw [probability,Matrix.trace_mul_cycle,M.orth,if_pos rfl]

def fibre (j : J) := ∑ i, if f i = j then M.E i else 0

omit [Fintype J] in
theorem fibre_mul (j : J) (i : I) :
    M.fibre f j * M.E i = if f i = j then M.E i else 0 := by
  rw [fibre,Matrix.sum_mul,sum_eq_single i]
  · simp [ite_mul,M.orth]
  · intro k _ h
    simp [ite_mul,M.orth,h]
  · simp

def coarse : Resolution J d where
  E := M.fibre f
  adj j := by simp [fibre,Matrix.conjTranspose_sum,apply_ite Matrix.conjTranspose,M.adj]
  orth j k := by
    conv_lhs => rhs; unfold fibre
    rw [Matrix.mul_sum]
    by_cases h : j = k
    · subst k
      simp only [mul_ite,M.fibre_mul,Matrix.mul_zero]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp_all
    · rw [if_neg h]
      refine sum_eq_zero fun i _ => ?_
      rw [mul_ite,Matrix.mul_zero,M.fibre_mul]
      split_ifs <;> grind
  total := by
    unfold fibre
    rw [sum_comm]
    simp [M.total]

theorem coarse_law {ρ : DensityMatrix d} (pure : IsPure ρ) :
    (M.coarse f).law pure = (M.law pure).push f := by
  ext j
  simp only [law,Law.push,linear_prob,coarse,fibre,Matrix.sum_mul,ite_mul,Matrix.zero_mul,
    Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = j <;> simp [h]

end EntanglementCost.Binary.Resolution

end

-- EntanglementCost.Binary.Parity
/-! Reading a coset is exactly the measurement of the surviving parities. -/
noncomputable section
namespace EntanglementCost.Binary.Lift
open Finset Nonadditivity Entropy Module LinearMap.BilinForm
open scoped Classical Matrix Law
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} {b : ℕ}
  {L : Space b →ₗ[K] V} (R : Lift P L)

abbrev readAxis := R.measurement (dot b) (dot_nd b)

theorem translate (v : V) (a : Space b) (ha : ∀ u, dot b a u = B v (L u)) (x : Space b) :
    R.readAxis.E x * P.W v = P.W v * R.readAxis.E (x+a) := by
  change R.projector (dot b) x * _ = _ * R.projector (dot b) (x+a)
  rw [projector,projector,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  obtain ⟨c,_,e⟩ := R.phase u
  rw [Matrix.smul_mul,Matrix.mul_smul,e,Matrix.smul_mul,Matrix.mul_smul,
    P.comm v (L u),map_add,LinearMap.add_apply,ha,sign_add]
  by_cases h : B v (L u) = 0
  · rw [if_pos h,h,sign_zero,mul_one]
  · rw [if_neg h,show sign (B v (L u)) = -1 from if_neg h,mul_neg_one,neg_smul,smul_neg,smul_neg]

theorem coset_resolves (U : Submodule K (Space b)) :
    Resolves P (((dot b).orthogonal U).map L) (R.readAxis.coarse (coset U)) where
  comm v hv j := by
    let f := (B v).comp L
    let a := ((dot b).toDual (dot_nd b)).symm f
    have ha (u) : dot b a u = B v (L u) := apply_toDual_symm_apply f u
    have mem : a ∈ U := by
      rw [← orthogonal_orthogonal (dot_nd b) (dot_refl b) U]
      intro u hu
      exact dot_refl b a u ((ha u).trans (hv (Submodule.mem_map_of_mem hu)))
    have shift (x) : coset U (x+a) = coset U x := by
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [add_sub_cancel_left]
      exact mem
    change R.readAxis.fibre _ j * _ = _ * R.readAxis.fibre _ j
    rw [Resolution.fibre,Matrix.sum_mul,Matrix.mul_sum]
    refine (sum_congr rfl (fun x _ => ?_)).trans
      (Equiv.sum_comp (Equiv.addRight a) (fun x => P.W v *
        (if coset U x = j then R.readAxis.E x else 0)))
    simp only [Equiv.coe_addRight,shift,ite_mul,mul_ite,Matrix.zero_mul,Matrix.mul_zero,
      R.translate v a ha]
  scalar v hv j := by
    obtain ⟨u,hu,rfl⟩ := hv
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective U.toAddSubgroup j
    obtain ⟨c,nc,e⟩ := R.phase u
    have nz : c ≠ 0 := fun h => by simp [h] at nc
    have hs : sign (dot b x u) ≠ 0 := by unfold sign; split <;> simp
    let z := c⁻¹ * sign (dot b x u)
    have eq : P.W (L u) * R.readAxis.fibre (coset U) (coset U x) =
        z • R.readAxis.fibre (coset U) (coset U x) := by
      rw [Resolution.fibre,Matrix.mul_sum,smul_sum]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with h
      · have hsub : y - x ∈ U := QuotientAddGroup.eq_iff_sub_mem.mp h
        have eq : dot b y u = dot b x u := by
          have he : dot b (y-x) u = 0 := hu _ hsub
          rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at he
        have ey := R.eigen (dot b) y u
        rw [e,Matrix.smul_mul,eq] at ey
        change P.W (L u) * R.projector (dot b) y = z • R.projector (dot b) y
        rw [show z = c⁻¹ * sign (dot b x u) from rfl,mul_smul,← ey,inv_smul_smul₀ nz]
      · simp
    refine ⟨z,mul_ne_zero (inv_ne_zero nz) hs,eq,?_⟩
    have ec : R.readAxis.fibre (coset U) (coset U x) * P.W (L u) =
        P.W (L u) * R.readAxis.fibre (coset U) (coset U x) := by
      rw [Resolution.fibre,Matrix.sum_mul,Matrix.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      split_ifs
      · have he := R.eigen (dot b) y u
        have adj := congrArg Matrix.conjTranspose he
        rw [Matrix.conjTranspose_mul,R.adj,R.selfAdjoint,Matrix.conjTranspose_smul,
          sign_star,R.adj,← he,e,Matrix.mul_smul,Matrix.smul_mul] at adj
        exact smul_right_injective _ nz adj
      · simp
    exact ec.trans eq

end EntanglementCost.Binary.Lift

end

-- EntanglementCost.Binary.AddReadings
/-! The diagonal subgroup measures the sum of the two labels. -/
noncomputable section
namespace EntanglementCost.Binary.Lift
open Finset Nonadditivity Entropy
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {b : ℕ}
  {B : LinearMap.BilinForm K V} {P : Paulis B d}
  {X T : Space b →ₗ[K] V} (R : Lift P X) (S : Lift P T)
  (cross : ∀ x t, B (X x) (T t) = 0)

include cross in
theorem cross_unit (x t : Space b) : S.U t * R.U x = R.U x * S.U t := by
  obtain ⟨_,_,h⟩ := R.phase x
  obtain ⟨_,_,k⟩ := S.phase t
  rw [h,k,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
    P.comm (X x),if_pos (cross x t),smul_comm]

include cross in
theorem cross_projector (x t : Space b) :
    S.U t * R.readAxis.E x = R.readAxis.E x * S.U t := by
  change _ * R.projector (dot b) x = R.projector (dot b) x * _
  simp only [projector,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    R.cross_unit S cross]

include cross in
theorem cross_axes (x t : Space b) :
    S.readAxis.E t * R.readAxis.E x = R.readAxis.E x * S.readAxis.E t := by
  change S.projector (dot b) t * _ = _ * S.projector (dot b) t
  simp only [projector,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    R.cross_projector S cross]

def diagonal (cross : ∀ x t, B (X x) (T t) = 0) : Lift P (X+T) where
  U u := R.U u * S.U u
  unit u := Submonoid.mul_mem _ (R.unit u) (S.unit u)
  phase u := by
    obtain ⟨c,hc,h⟩ := R.phase u
    obtain ⟨a,ha,k⟩ := S.phase u
    obtain ⟨z,hz,e⟩ := P.mul (X u) (T u)
    refine ⟨c * (a*z),by simp [hc,ha,hz],?_⟩
    rw [h,k,Matrix.smul_mul,Matrix.mul_smul,e,smul_smul,smul_smul]
    simp only [LinearMap.add_apply,mul_assoc]
  zero := by rw [R.zero,S.zero,mul_one]
  add x y := by
    rw [R.add,S.add,Matrix.mul_assoc,← Matrix.mul_assoc (R.U y),← R.cross_unit S cross,
      Matrix.mul_assoc,← Matrix.mul_assoc (R.U x)]

include cross in
theorem sum_block (w x t : Space b) :
    (R.diagonal S cross).readAxis.E w * (R.readAxis.E x * S.readAxis.E t) =
      if x+t = w then R.readAxis.E x * S.readAxis.E t else 0 := by
  let Z := R.readAxis.E x * S.readAxis.E t
  have eigen (u : Space b) : (R.diagonal S cross).U u * Z =
      sign (dot b (x+t) u) • Z := by
    have hx : R.U u * R.readAxis.E x = sign (dot b x u) • R.readAxis.E x :=
      R.eigen _ _ _
    have ht : S.U u * S.readAxis.E t = sign (dot b t u) • S.readAxis.E t :=
      S.eigen _ _ _
    change R.U u * S.U u * _ = _
    rw [show Z = R.readAxis.E x * S.readAxis.E t from rfl,← Matrix.mul_assoc,
      Matrix.mul_assoc (R.U u) (S.U u) (R.readAxis.E x),R.cross_projector S cross,← Matrix.mul_assoc (R.U u),hx,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_assoc,ht,Matrix.mul_smul,smul_smul,map_add,
      LinearMap.add_apply,sign_add]
  have iff : (∀ u, dot b (w+(x+t)) u = 0) ↔ x+t = w := by
    refine ⟨fun h => ?_,fun h => by simp [h,elementary]⟩
    exact (add_right_cancel (((dot_nd b).1 _ h).trans (elementary _).symm)).symm
  have h := sign_mean (dot b (w+(x+t)))
  rw [if_congr iff rfl rfl] at h
  change (R.diagonal S cross).projector (dot b) w * Z = if x+t = w then Z else 0
  rw [projector,Matrix.smul_mul,Matrix.sum_mul]
  simp only [Matrix.smul_mul,eigen,smul_smul,← sign_add,← LinearMap.add_apply,← map_add,
    ← sum_smul,← div_eq_inv_mul]
  rw [h]
  split <;> simp

include cross in
theorem sum_projector (w : Space b) :
    (R.diagonal S cross).readAxis.E w =
    ∑ z : Space b × Space b, if z.1+z.2 = w then R.readAxis.E z.1 * S.readAxis.E z.2 else 0 := by
  have total : (∑ z : Space b × Space b, R.readAxis.E z.1 * S.readAxis.E z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Matrix.mul_sum,S.readAxis.total,Matrix.mul_one,R.readAxis.total]
  conv_lhs => rw [← Matrix.mul_one ((R.diagonal S cross).readAxis.E w),← total,Matrix.mul_sum]
  exact sum_congr rfl fun z _ => R.sum_block S cross w z.1 z.2

end EntanglementCost.Binary.Lift

end

-- EntanglementCost.Binary.ThreeAxes
/-! The rank condition forces uncertainty on every common conditional state. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy
open scoped Classical Matrix Law
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ}
  {B : LinearMap.BilinForm K V} {P : Paulis B d}

namespace Axes
variable (F : Axes B b) (A C : Auto (Space b))

def lifts (P : Paulis B d) (l : Fin 3) : Lift P (F.label A C l) :=
  (lift_exists P (F.label A C l) (fun x y => F.iso l (coefficients A C l x) (coefficients A C l y))).some

variable (R : ∀ l, Lift P (F.label A C l))

theorem projected_pair (alt : B.IsAlt) (i j : Fin 3) (ne : i ≠ j)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (U : Sub b) :
    let D := (dot b).orthogonal U
    let E (l) := D.map (coefficients A C l).toLinearMap
    (pairRank (E i) (E j) : ℝ) * Real.log 2 ≤
      ((R i).readAxis.law pure).projected U + ((R j).readAxis.law pure).projected U := by
  intro D E
  have e (l : Fin 3) :
      ((P.average ((E l).map (F.Y l))).output ρ).vonNeumann =
        ((R l).readAxis.law pure).projected U := by
    have eq := ((R l).coset_resolves U).outcome_entropy pure
    have t := congrArg Law.H ((R l).readAxis.coarse_law (coset U) pure)
    dsimp only [E]
    rw [← Submodule.map_comp]
    exact eq.trans t
  rw [← e,← e]
  exact rank_pair _ _ alt (F.cross i j ne) (F.iso i) (F.iso j) _ _ P pure

theorem three_axes (rank : rankCondition A C) (alt : B.IsAlt)
    (τ : Space b → DensityMatrix d) (pure : ∀ x, IsPure (τ x)) :
    Law.ThreeAxes (fun l x => (R l).readAxis.law (pure x)) := by
  intro x U
  let D := (dot b).orthogonal U
  let E (l : Fin 3) := D.map (coefficients A C l).toLinearMap
  let r (i j) := (pairRank (E i) (E j):ℝ)
  have num : (10:ℝ)*b ≤ 18*finrank K U + 6*(r 0 1 + r 0 2 + r 1 2) := by
    have h : 10*b ≤ 18*finrank K U +
        6*(pairRank (E 0) (E 1) + pairRank (E 0) (E 2) + pairRank (E 1) (E 2)) := by
      have ez : E 0 = D := by simp [E,coefficients]
      rw [ez]
      exact rank U
    unfold r
    exact_mod_cast h
  let s (i : Fin 3) := ((R i).readAxis.law (pure x)).projected U
  have pair (i j) (ne : i ≠ j) : r i j * Real.log 2 ≤ s i + s j :=
    projected_pair F A C R alt i j ne (pure x) U
  change 5 * b * Real.log 2 ≤ _ + 6 * ∑ i, s i
  rw [Fin.sum_univ_three]
  linarith only [mul_le_mul_of_nonneg_right num Scalar.log_two_pos.le,
    pair 0 1 (by decide),pair 0 2 (by decide),pair 1 2 (by decide)]

end Axes
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Born
/-!
# The classical law of two commuting readings

We may condition on the first reading alone before choosing the second
basis. The distribution of the sum and both marginal distributions are
computed from the same table.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {b : ℕ} {B : LinearMap.BilinForm K V}
  {P : Paulis B d} {X T : Space b →ₗ[K] V}

theorem Resolves.entropy_joint [Nonempty d] {U W : Submodule K V}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {M : Resolution I d} {N : Resolution J d} (r : Resolves P U M) (s : Resolves P W N)
    (comm : ∀ v ∈ W, U ≤ LinearMap.ker (B v))
    {ρ : DensityMatrix d} (pure : IsPure ρ) (τ : I → DensityMatrix d) (hp : ∀ i, IsPure (τ i))
    (parts : ∀ i, M.E i * ρ.matrix * M.E i = (M.probability ρ i:ℂ) • (τ i).matrix) :
    ((P.average (U ⊔ W)).output ρ).vonNeumann =
      ((M.law pure).joint (fun i => N.law (hp i))).H := by
  let Q := P.average W
  have eq (i) : M.E i * (Q.output ρ).matrix * M.E i =
      (M.probability ρ i:ℂ) • (Q.output (τ i)).matrix := by
    rw [KrausChannel.output_matrix,r.corner _ comm,parts,KrausChannel.map_smul]
    rfl
  rw [← P.average_sup,← r.output,M.entropy_split _ _ (M.law pure).pos
    (M.probabilities ρ) _ eq,Law.chain]
  refine congrArg (shannon (M.probability ρ) + ·) (sum_congr rfl fun i _ => ?_)
  exact congrArg ((M.probability ρ i) * ·) (s.outcome_entropy (hp i))

namespace Lift
variable (R : Lift P X) (S : Lift P T) (cross : ∀ x t, B (X x) (T t) = 0)
  {ρ : DensityMatrix d} (pure : IsPure ρ)
  (τ : Space b → DensityMatrix d) (hp : ∀ x, IsPure (τ x))
  (parts : ∀ x, R.readAxis.E x * ρ.matrix * R.readAxis.E x =
    (R.readAxis.probability ρ x:ℂ) • (τ x).matrix)

include cross parts

theorem joint_entry (x t : Space b) :
    ((R.readAxis.E x * S.readAxis.E t) * ρ.matrix).trace.re =
    ((R.readAxis.law pure).joint (fun x => S.readAxis.law (hp x))).p (x,t) := by
  let E := R.readAxis.E x
  let F := S.readAxis.E t
  have h : (F * (E * ρ.matrix * E)).trace = (E * F * ρ.matrix).trace := by
    have fe : F * E = E * F := R.cross_axes S cross x t
    have ee : E * E = E := (R.readAxis.orth x x).trans (if_pos rfl)
    rw [← Matrix.mul_assoc F,Matrix.trace_mul_comm _ E,← Matrix.mul_assoc F,
      ← Matrix.mul_assoc E,fe,← Matrix.mul_assoc E,ee]
  have e := congrArg (fun A => (F * A).trace.re) (parts x)
  change (F * (E * ρ.matrix * E)).trace.re = _ at e
  rw [h,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at e
  change _ = R.readAxis.probability ρ x * S.readAxis.probability (τ x) t
  rw [S.readAxis.linear_prob]
  exact e

theorem second_law :
    S.readAxis.law pure = (R.readAxis.law pure).mix (fun x => S.readAxis.law (hp x)) := by
  ext t
  change S.readAxis.probability ρ t = ∑ x, R.readAxis.probability ρ x * S.readAxis.probability (τ x) t
  rw [Resolution.linear_prob]
  change _ = ∑ x, ((R.readAxis.law pure).joint (fun x => S.readAxis.law (hp x))).p (x,t)
  simp only [← R.joint_entry S cross pure τ hp parts,← Complex.re_sum,← Matrix.trace_sum,
    ← Matrix.sum_mul,R.readAxis.total,Matrix.one_mul]

theorem sum_law :
    (R.diagonal S cross).readAxis.law pure =
      (R.readAxis.law pure).shift (fun x => S.readAxis.law (hp x)) := by
  ext w
  change (R.diagonal S cross).readAxis.probability ρ w = _
  rw [Resolution.linear_prob,R.sum_projector S cross,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  rcases z with ⟨x,t⟩
  simp only [Pi.add_apply]
  by_cases e : x+t = w
  · simp only [if_pos e]
    exact R.joint_entry S cross pure τ hp parts x t
  · simp [e]

theorem joint_entropy [Nonempty d] (alt : B.IsAlt) :
    ((P.average (LinearMap.range X ⊔ LinearMap.range T)).output ρ).vonNeumann =
      ((R.readAxis.law pure).joint (fun x => S.readAxis.law (hp x))).H := by
  have comm : ∀ v ∈ LinearMap.range T, LinearMap.range X ≤ LinearMap.ker (B v) := by
    rintro _ ⟨t,rfl⟩ _ ⟨x,rfl⟩
    exact alt.isRefl _ _ (cross x t)
  have r : Resolves P (LinearMap.range X) R.readAxis := R.resolves _ _
  have s : Resolves P (LinearMap.range T) S.readAxis := S.resolves _ _
  exact r.entropy_joint s comm pure τ hp parts

end Lift
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Site
/-!
# Uncertainty at one site

The bound holds on a pure state of the entire system, including all
other sites. This matters when we apply it after an arbitrary history.
-/
noncomputable section
namespace EntanglementCost.Binary.Site
open Nonadditivity Entropy Finset
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ} {B : LinearMap.BilinForm K V}
  (F : Site B b) (A C : Auto (Space b)) (P : Paulis B d)

omit [Fintype V] [DecidableEq V] in
theorem second_range (i : Fin 6) : LinearMap.range (F.T A C i) = F.second i := by
  let e := coefficients A C (setting i).2
  change LinearMap.range ((F.right.Y (secondAxis i)).comp e.toLinearMap) =
    LinearMap.range (F.right.Y (secondAxis i))
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨e.symm y,by simp⟩

set_option maxHeartbeats 500000 in
theorem one_basis (alt : B.IsAlt) (rank : rankCondition A C) (u : Fin 2)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    5 * b * Real.log 2 + 33 * (∑ l : Fin 3, reading P ρ (F.both (setting.symm (u,l)))) ≤
      69 * ∑ l : Fin 3, F.value A C P ρ (setting.symm (u,l)) := by
  let X := F.left.Y u.castSucc
  let G := F.right.rotate u.castSucc
  let T := G.label A C
  let S := G.lifts A C P
  have iso (x y) : B (X x) (X y) = 0 := F.left.iso _ _ _
  obtain ⟨R⟩ := lift_exists P X iso
  let p := R.readAxis.law pure
  choose τ _ hp parts using R.readAxis.posterior ρ pure
  let q (l : Fin 3) (x : Space b) := (S l).readAxis.law (hp x)
  have tr := G.three_axes A C S rank alt τ hp
  have cross (l : Fin 3) (x t) : B (X x) (T l t) = 0 := F.cross _ _ _ _
  have main (l : Fin 3) :
      reading P ρ (F.both (setting.symm (u,l))) = (p.joint (q l)).H ∧
      F.value A C P ρ (setting.symm (u,l)) = p.score (q l) := by
    let i := setting.symm (u,l)
    have x : F.X i = X := by simp [i,Site.X,X,firstAxis]
    have t : F.T A C i = T l := by simp [i,Site.T,T,G,firstAxis]
    have joint : reading P ρ (F.both i) = (p.joint (q l)).H := by
      rw [both,first,← F.second_range A C,x,t]
      exact R.joint_entropy (S l) (cross l) pure τ hp parts alt
    have h₁ : reading P ρ (F.first i) = p.H := by
      rw [first,x]
      exact (R.resolves (dot b) (dot_nd b)).outcome_entropy pure
    have h₂ : reading P ρ (F.second i) = (p.mix (q l)).H := by
      rw [← F.second_range A C,t]
      exact (((S l).resolves (dot b) (dot_nd b)).outcome_entropy pure).trans
        (congrArg Law.H (R.second_law (S l) (cross l) pure τ hp parts))
    have hw : reading P ρ (F.sum A C i) = (p.shift (q l)).H := by
      rw [Site.sum,x,t]
      exact (((R.diagonal (S l) (cross l)).resolves (dot b) (dot_nd b)).outcome_entropy pure).trans
        (congrArg Law.H (R.sum_law (S l) (cross l) pure τ hp parts))
    exact ⟨joint,by change F.value A C P ρ i = _; rw [value,hw,h₁,h₂,joint]; rfl⟩
  simp only [fun l => (main l).1,fun l => (main l).2]
  exact Law.three_score q tr p

theorem site_bound (alt : B.IsAlt) (rank : rankCondition A C)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    6 * ((b:ℝ)/2 + b/414) * Real.log 2 ≤ ∑ i, F.value A C P ρ i := by
  have h := sum_le_sum (s:=univ) fun u _ => F.one_basis A C P alt rank u pure
  have reorder (f : Fin 6 → ℝ) :
      (∑ u, ∑ l, f (setting.symm (u,l))) = ∑ i, f i := by
    rw [← Fintype.sum_prod_type (fun z => f (setting.symm z))]
    exact Equiv.sum_comp setting.symm f
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_sum,
    reorder (fun i => reading P ρ (F.both i)),reorder (F.value A C P ρ)] at h
  push_cast at h
  linarith only [h,F.both_total P alt pure]

end EntanglementCost.Binary.Site

end

-- EntanglementCost.Binary.Growth
/-! Chain rule step for a single site following an arbitrary commuting history. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Finset
open scoped Classical
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ} {B : LinearMap.BilinForm K V}

namespace Site
variable (F : Site B b) (A C : Auto (Space b))

def side (c : Fin 2) (i : Fin 6) := if c = 0 then F.first i else F.second i

omit [Fintype V] [DecidableEq V] in
theorem sides (c : Fin 2) (i : Fin 6) :
    F.side c i ⊔ F.side (c+1) i = F.both i := by
  fin_cases c <;> simp [side,both,show (1:Fin 2)+1=0 by decide,sup_comm]

omit [Fintype V] [DecidableEq V] in
theorem sum_le (i : Fin 6) : F.sum A C i ≤ F.both i := by
  rintro _ ⟨x,rfl⟩
  rw [both,← F.second_range A C]
  exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem both_comm (alt : B.IsAlt) (i : Fin 6) : perpendicular B (F.both i) (F.both i) := by
  rw [← F.range_pair]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  change B (F.pair i x) (F.pair i y) = 0
  rw [F.pair_cross alt,F.left.iso,F.right.iso,zero_add]

theorem growth (P : Paulis B d) (alt : B.IsAlt) (rank : rankCondition A C)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (c : Fin 2)
    {W L R J : Submodule K V} (w : W ≤ J) (l : L ≤ J) (r : R ≤ J)
    (past : perpendicular B J J) (away : ∀ i, perpendicular B J (F.both i)) :
    6 * ((b:ℝ)/2 + b/414) * Real.log 2 ≤
      ∑ i, (gain P ρ W (F.sum A C i) +
        (gain P ρ L (F.side c i) + gain P ρ R (F.side (c+1) i) - gain P ρ J (F.both i))) := by
  obtain ⟨p,τ,hp,one,ht,inc⟩ := gain_history P pure J past
  have avg := sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (F.site_bound A C P alt rank (ht x)) (hp x)
  rw [← sum_mul,one,one_mul] at avg
  simp only [mul_sum] at avg
  rw [sum_comm] at avg
  refine avg.trans (sum_le_sum fun i _ => ?_)
  have eq (T : Submodule K V) (h : T ≤ F.both i) := inc T (fun v hv => away i v (h hv))
  have e : (∑ x, p x * F.value A C P (τ x) i) = gain P ρ J (F.sum A C i) +
      (gain P ρ J (F.side c i) + gain P ρ J (F.side (c+1) i) - gain P ρ J (F.both i)) := by
    have a : F.side c i ≤ F.both i := (F.sides c i) ▸ le_sup_left
    have d : F.side (c+1) i ≤ F.both i := (F.sides c i) ▸ le_sup_right
    rw [eq _ (F.sum_le A C i),eq _ a,eq _ d,eq _ le_rfl]
    simp only [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    fin_cases c <;> simp [value,side,show (1:Fin 2)+1=0 by decide] <;> ring
  rw [e]
  exact add_le_add (gain_le P ρ w _) (sub_le_sub (add_le_add (gain_le P ρ l _)
    (gain_le P ρ r _)) le_rfl)

end Site
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Array
/-! The measured subspaces for a set of sites. The split c tells which
one of the two readings is put in the first array at each site. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy Finset
open scoped Classical
variable {V d I : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ} {B : LinearMap.BilinForm K V}

omit [Fintype V] [DecidableEq V] in
theorem perp_sup {U W : Submodule K V} (h : perpendicular B U W) (alt : B.IsAlt)
    (u : perpendicular B U U) (w : perpendicular B W W) :
    perpendicular B (U ⊔ W) (U ⊔ W) := by
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  intro z hz
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hz
  change B (x+y) (a+c) = 0
  have h₁ : B x a = 0 := u x hx ha
  have h₂ : B y c = 0 := w y hy hc
  have h₃ : B x c = 0 := alt.isRefl _ _ (h c hc hx)
  have h₄ : B y a = 0 := h y hy ha
  simp [map_add,h₁,h₂,h₃,h₄]

namespace Site
variable (F : I → Site B b) (A C : Auto (Space b))

def separate : Prop :=
  ∀ i j, i ≠ j → ∀ s t, perpendicular B ((F i).both s) ((F j).both t)

def history (v : Finset I) (s : I → Fin 6) := v.sup fun i => (F i).both (s i)
def array (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :=
  v.sup fun i => (F i).side (c i) (s i)
def displacements (v : Finset I) (s : I → Fin 6) := v.sup fun i => (F i).sum A C (s i)

def statistic (P : Paulis B d) (ρ : DensityMatrix d) (v : Finset I) (c : I → Fin 2)
    (s : I → Fin 6) :=
  reading P ρ (displacements F A C v s) +
    (reading P ρ (array F v c s) + reading P ρ (array F v (c+1) s) -
      reading P ρ (history F v s))

omit [Fintype V] [DecidableEq V] in
theorem array_le (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    array F v c s ≤ history F v s := by
  apply Finset.sup_mono_fun
  intro i _
  exact le_sup_left.trans_eq ((F i).sides (c i) (s i))

omit [Fintype V] [DecidableEq V] in
theorem arrays (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    array F v c s ⊔ array F v (c+1) s = history F v s := by
  unfold array history
  rw [← Finset.sup_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact (F i).sides _ _

omit [Fintype V] [DecidableEq V] in
theorem away (sep : separate F) {v : Finset I} {i : I} (hi : i ∉ v)
    (s : I → Fin 6) (t : Fin 6) :
    perpendicular B (history F v s) ((F i).both t) := by
  intro x hx
  exact Finset.sup_le fun j hj => sep j i (by rintro rfl; exact hi hj) _ _ x hx

omit [Fintype V] [DecidableEq V] in
theorem commuting (alt : B.IsAlt) (sep : separate F) (v : Finset I) (s : I → Fin 6) :
    perpendicular B (history F v s) (history F v s) := by
  induction v using Finset.induction_on with
  | empty => simp [perpendicular,history]
  | @insert i v hi ih =>
    have eq : history F (insert i v) s = history F v s ⊔ (F i).both (s i) := by
      simp [history,sup_comm]
    rw [eq]
    exact perp_sup (away F sep hi s _) alt ih ((F i).both_comm alt _)

end Site
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Chain
/-!
# Iterating the one-site inequality

The expectation over complete setting strings is unchanged if we
resample one coordinate. The past is kept fixed during this resampling.
-/
noncomputable section
namespace EntanglementCost.Binary.Site
open Nonadditivity Entropy Finset
open scoped Classical BigOperators
variable {V d I : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {b : ℕ} {B : LinearMap.BilinForm K V}
  [Fintype I] [DecidableEq I] (F : I → Site B b) (A C : Auto (Space b))

theorem resample (i : I) (g : (I → Fin 6) → ℝ) :
    (𝔼 s, 𝔼 t, g (Function.update s i t)) = 𝔼 s, g s := by
  have changeVar (s : I → Fin 6) :
      (𝔼 t, g (Function.update s i t)) =
        𝔼 t, g (s + Pi.single i t) := by
    refine Fintype.expect_equiv (Equiv.subRight (s i)) _ _ fun t => congrArg g ?_
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  simp_rw [changeVar]
  rw [expect_comm]
  simp only [show ∀ t : Fin 6, (𝔼 s, g (s + Pi.single i t)) = 𝔼 s, g s from
    fun t => Fintype.expect_equiv (Equiv.addRight (Pi.single i t)) _ g (fun _ => rfl),Fintype.expect_const]

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem append (G : I → Fin 6 → Submodule K V) {v : Finset I} {i : I} (hi : i ∉ v)
    (s : I → Fin 6) (t : Fin 6) :
    ((insert i v : Finset I).sup fun j => G j (Function.update s i t j)) =
      (v.sup fun j => G j (s j)) ⊔ G i t := by
  rw [sup_insert,Function.update_self,sup_comm]
  exact congrArg (· ⊔ G i t) (Finset.sup_congr rfl fun j hj => by
    rw [Function.update_of_ne (by rintro rfl; exact hi hj)])

variable (P : Paulis B d)

omit [Fintype I] in
theorem step (alt : B.IsAlt) (rank : rankCondition A C) (sep : separate F)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (c : I → Fin 2)
    {v : Finset I} {i : I} (hi : i ∉ v) (s : I → Fin 6) :
    ((b:ℝ)/2 + b/414) * Real.log 2 ≤
      𝔼 t, (statistic F A C P ρ (insert i v) c (Function.update s i t) -
        statistic F A C P ρ v c s) := by
  have w : displacements F A C v s ≤ history F v s :=
    Finset.sup_mono_fun fun j _ => (F j).sum_le A C _
  have h := (F i).growth A C P alt rank pure (c i) w (array_le F v c s)
    (array_le F v (c+1) s) (commuting F alt sep v s) (away F sep hi s)
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,le_div_iff₀ (by norm_num)]
  push_cast
  rw [mul_comm _ 6,← mul_assoc]
  refine h.trans_eq (sum_congr rfl fun t _ => ?_)
  unfold statistic displacements array history gain
  rw [append (fun j => (F j).sum A C) hi,append (fun j => (F j).side (c j)) hi,
    append (fun j => (F j).side ((c+1) j)) hi,append (fun j => (F j).both) hi]
  simp only [Pi.add_apply,Pi.one_apply]
  ring

theorem chain (alt : B.IsAlt) (rank : rankCondition A C) (sep : separate F)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (v : Finset I) (c : I → Fin 2) :
    (v.card:ℝ) * (((b:ℝ)/2 + b/414) * Real.log 2) ≤ 𝔼 s, statistic F A C P ρ v c s := by
  induction v using Finset.induction_on with
  | empty => simp [statistic,displacements,array,history,reading_bot P pure]
  | @insert i v hi ih =>
    have h := Finset.le_expect univ_nonempty fun s _ => step F A C P alt rank sep pure c hi s
    simp only [expect_sub_distrib,Fintype.expect_const] at h
    rw [resample i (statistic F A C P ρ (insert i v) c)] at h
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [ih,h]

end EntanglementCost.Binary.Site

end


