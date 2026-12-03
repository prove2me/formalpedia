-- Prove2me | Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- name    : Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:43:38.38889+00:00
-- url     : https://prove2.me/theorems/122e3e2c-00a8-5a52-a0d5-8a36e889d4d1
-- title:
--   Finite Classes Local Eq
-- statement:
--   Definitions and structural lemmas for Finite Classes Local Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4d.hex_46.Thm_Formalism_MainNotions_N_KHf_trL_cont
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx
import Theorems.hex_ed.hex_8b.Thm_Formalism_RepresentationBoundsCohomology_JW_free

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
namespace Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
section Gen
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  (e : FractionRing O ≃+* LL) {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Ow : Type} [CommRing Ow] [Algebra Ow LL] (eO : O ≃+* Ow)
scoped instance (priority := low) modOw (V : Type) [AddCommGroup V] [Module (FractionRing O) V] : Module Ow (TrV e V) :=
  Module.compHom (TrV e V) (algebraMap Ow LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V] [Module O V] [IsScalarTower O (FractionRing O) V]
instance towOw : IsScalarTower Ow LL (TrV e V) :=
  ⟨fun a b v => by
    show (a • b) • v = (algebraMap Ow LL a) • (b • v)
    rw [Algebra.smul_def, mul_smul]⟩
variable {e eO}
def tr (e : FractionRing O ≃+* LL) (v : V) : TrV e V := v
def untr (e : FractionRing O ≃+* LL) (v : TrV e V) : V := v
theorem smul_eO (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    (a : O) (v : V) : (eO a • tr e v : TrV e V) = tr e (a • v) := by
  show (e.symm (algebraMap Ow LL (eO a))) • v = a • v
  rw [heO, RingEquiv.symm_apply_apply, algebraMap_smul]
theorem smul_Ow (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    (c : Ow) (v : V) : (c • tr e v : TrV e V) = tr e (eO.symm c • v) := by
  rw [← smul_eO heO, RingEquiv.apply_symm_apply]
variable {M : Type} [AddCommGroup M] [Module O M] (j : M →ₗ[O] V)
variable (e eO) in

def latT (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a)) :
    Submodule Ow (TrV e V) where
  carrier := Set.range fun m => tr e (j m)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add j a b⟩
  zero_mem' := ⟨0, map_zero j⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    refine ⟨eO.symm c • a, ?_⟩
    show tr e (j (eO.symm c • a)) = c • tr e (j a)
    rw [smul_Ow heO, map_smul]
def MO (_eO : O ≃+* Ow) (M : Type) : Type := M
instance : AddCommGroup (MO eO M) := ‹AddCommGroup M›
instance : Module O (MO eO M) := ‹Module O M›
instance instModMO : Module Ow (MO eO M) := Module.compHom M eO.symm.toRingHom
def latMap (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a)) :
    MO eO M →ₗ[Ow] ↥(latT e eO j heO) where
  toFun m := ⟨tr e (j m), m, rfl⟩
  map_add' a b := Subtype.ext (map_add j a b)
  map_smul' c a := Subtype.ext (by
    show tr e (j (eO.symm c • (show M from a))) = c • tr e (j a)
    rw [smul_Ow heO, map_smul])
def latEquiv (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    (hj : Function.Injective j) : MO eO M ≃ₗ[Ow] ↥(latT e eO j heO) :=
  LinearEquiv.ofBijective (latMap j heO)
    ⟨fun a b h => hj (congrArg Subtype.val h : tr e (j a) = tr e (j b)),
      fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
def basMO [Module.Free O M] : Basis (Module.Free.ChooseBasisIndex O M) O (MO eO M) := Module.Free.chooseBasis O M
theorem free_MO [Module.Free O M] : Module.Free Ow (MO eO M) :=
  Module.Free.of_basis ((basMO (eO := eO)).mapCoeffs eO (fun c (x : MO eO M) => by
    show eO.symm (eO c) • (show M from x) = c • (show M from x)
    rw [RingEquiv.symm_apply_apply]))
theorem finite_MO [Module.Finite O M] [Module.Free O M] : Module.Finite Ow (MO eO M) :=
  Module.Finite.of_basis ((basMO (eO := eO)).mapCoeffs eO (fun c (x : MO eO M) => by
    show eO.symm (eO c) • (show M from x) = c • (show M from x)
    rw [RingEquiv.symm_apply_apply]))
variable {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
variable (e eO) in

def latOf (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
    (ρV : Representation O Γ V) (ρM : Representation O Γ M) (hj : Function.Injective j)
    (hjeq : ∀ γ m, j (ρM γ m) = ρV γ (j m))
    (hsp : ∀ v : V, ∃ c : O, c ≠ 0 ∧ ∃ m, j m = c • v) [Module.Finite O M] [Module.Free O M] :
    Lattice (O := Ow) (repL e ρV ι) where
  T := latT e eO j heO
  stable g := by
    rintro _ ⟨m, rfl⟩
    exact ⟨ρM (ι g) m, hjeq _ _⟩
  fg := by
    haveI := finite_MO (eO := eO) (M := M)
    haveI : Module.Finite Ow ↥(latT e eO j heO) := Module.Finite.equiv (latEquiv j heO hj)
    exact (Module.Finite.iff_fg).1 inferInstance
  free := by
    haveI := free_MO (eO := eO) (M := M)
    exact Module.Free.of_equiv (latEquiv j heO hj)
  span := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc, m, hm⟩ := hsp (untr e v)
    have hk : algebraMap O (FractionRing O) c ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
    have hv0 : untr e v = (algebraMap O (FractionRing O) c)⁻¹ • j m := by
      rw [hm, ← algebraMap_smul (FractionRing O) c (untr e v), smul_smul, inv_mul_cancel₀ hk, one_smul]
    have hv : v = e (algebraMap O (FractionRing O) c)⁻¹ • tr e (j m) := by
      show untr e v = e.symm (e (algebraMap O (FractionRing O) c)⁻¹) • j m
      rw [RingEquiv.symm_apply_apply, hv0]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
end Gen
section Lift
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL]
  {e : FractionRing O ≃+* LL} {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {P Q VP VQ : Type} [AddCommGroup P] [Module O P] [AddCommGroup Q] [Module O Q]
  [AddCommGroup VP] [Module (FractionRing O) VP] [Module O VP] [IsScalarTower O (FractionRing O) VP]
  [AddCommGroup VQ] [Module (FractionRing O) VQ] [Module O VQ] [IsScalarTower O (FractionRing O) VQ]
  [Module.Finite O P] [Module.Free O P] [Module.Finite O Q] [Module.Free O Q]
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {ρP : Representation O Γ P} {ρQ : Representation O Γ Q} {ρVP : Representation O Γ VP}
  {ρVQ : Representation O Γ VQ} {jP : P →ₗ[O] VP} {jQ : Q →ₗ[O] VQ}
  (hjP : Function.Injective jP) (hjQ : Function.Injective jQ)
  (hjeqP : ∀ γ m, jP (ρP γ m) = ρVP γ (jP m)) (hjeqQ : ∀ γ m, jQ (ρQ γ m) = ρVQ γ (jQ m))
  (hspP : ∀ v : VP, ∃ c : O, c ≠ 0 ∧ ∃ m, jP m = c • v) (hspQ : ∀ v : VQ, ∃ c : O, c ≠ 0 ∧ ∃ m, jQ m = c • v)
  {ev : P →ₗ[O] Q} {f0 : VP →ₗ[O] VQ}
  (hf0 : ∀ γ v, f0 (ρVP γ v) = ρVQ γ (f0 v)) (hcomm : ∀ m, f0 (jP m) = jQ (ev m))
def latHom : LatHom (latOf e eO jP ι heO ρVP ρP hjP hjeqP hspP) (latOf e eO jQ ι heO ρVQ ρQ hjQ hjeqQ hspQ) where
  f := trL e f0
  equiv g x := hf0 (ι g) x
  cont := trL_cont e f0
  T_le := by
    rintro _ ⟨m, rfl⟩
    exact ⟨ev m, (hcomm m).symm⟩
end Lift
section FromAt
end FromAt
section Lift2
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL]
  {e : FractionRing O ≃+* LL} {Qp : Type} [Field Qp] [Algebra Qp LL]
  {Ow : Type} [CommRing Ow] [Algebra Ow LL] {eO : O ≃+* Ow}
  {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] {K₀ Kk B BdR : Type} [Field K₀] [Field Kk]
    [Algebra Qp K₀] [Algebra Qp Kk] [Algebra K₀ Kk] [IsScalarTower Qp K₀ Kk]
    [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra Kk BdR] [IsScalarTower Qp Kk BdR]
    [IsScalarTower K₀ Kk BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ Kk B BdR) (ι : G →* Γ)
  {P Q VP VQ : Type} [AddCommGroup P] [Module O P] [AddCommGroup Q] [Module O Q]
  [AddCommGroup VP] [Module (FractionRing O) VP] [Module O VP] [IsScalarTower O (FractionRing O) VP]
  [AddCommGroup VQ] [Module (FractionRing O) VQ] [Module O VQ] [IsScalarTower O (FractionRing O) VQ]
  [Module.Finite O P] [Module.Free O P] [Module.Finite O Q] [Module.Free O Q]
  (heO : ∀ a : O, algebraMap Ow LL (eO a) = e (algebraMap O (FractionRing O) a))
  {ρP : Representation O Γ P} {ρQ : Representation O Γ Q} {ρVP : Representation O Γ VP}
  {ρVQ : Representation O Γ VQ} {jP : P →ₗ[O] VP} {jQ : Q →ₗ[O] VQ}
  (hjP : Function.Injective jP) (hjQ : Function.Injective jQ)
  (hjeqP : ∀ γ m, jP (ρP γ m) = ρVP γ (jP m)) (hjeqQ : ∀ γ m, jQ (ρQ γ m) = ρVQ γ (jQ m))
  (hspP : ∀ v : VP, ∃ c : O, c ≠ 0 ∧ ∃ m, jP m = c • v) (hspQ : ∀ v : VQ, ∃ c : O, c ≠ 0 ∧ ∃ m, jQ m = c • v)
  {ev : P →ₗ[O] Q} {f0 : VP →ₗ[O] VQ}
  (hf0 : ∀ γ v, f0 (ρVP γ v) = ρVQ γ (f0 v)) (hcomm : ∀ m, f0 (jP m) = jQ (ev m))
end Lift2
section Rec
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end Rec
section Emb
end Emb
section Loc
variable {O : Type} [CommRing O] [IsDomain O] {M : Type} [AddCommGroup M] [Module O M]
end Loc
section RecCol
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
abbrev MsAt {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) (x : D.nd.X i) :
    Br.G D.nbr i _ hn → Matrix (Fin D.R.nV) (Fin D.R.nV) (Br.LLw (D.nbr i _ hn)) :=
  ⇑(TruncatedSeriesCountingIdentities.locC (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) (rTwO D.nd i r x))
def EmbAt {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) {VP : Type} [AddCommGroup VP]
    [Module (FractionRing (D.nd.O i)) VP] [Module (D.nd.O i) VP] [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) VP]
    (ρVP : Representation (D.nd.O i) ↥(Γn i dc n) VP) : Prop :=
  ∃ (m : ℕ) (xs : Fin m → D.nd.X i)
    (φ : TrV (eK (D.nbr i _ hn)) VP →ₗ[Br.LLw (D.nbr i _ hn)] (Fin m → Fin D.R.nV → Br.LLw (D.nbr i _ hn))),
    Function.Injective φ ∧ ∀ g v, φ (repL (eK (D.nbr i _ hn)) ρVP (Br.iota D.nbr i _ hn) g v) =
      fun a => (MsAt i dc r hn (xs a) g).mulVec (φ v a)
def MsCont {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) : Prop :=
  ∀ x, Continuous (MsAt i dc r hn x)
end RecCol
section Cols
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
theorem plOf_col (l : K.Col i dc) : K.plOf i dc (K.colIdx i dc l) = l.1 :=
  K.plOf_idx i dc (Finset.mem_union_left _ (Finset.mem_union_right _ l.2))
theorem hcCol (l : K.Col i dc) : K.plOf i dc (K.colIdx i dc l) ∈ dc.col := by
  rw [plOf_col]
  exact l.2
theorem hnCol (l : K.Col i dc) : K.plOf i dc (K.colIdx i dc l) ∈ placesOver D.host.E (D.nd.l i) :=
  (dc.cover _).1 (Or.inr (hcCol i dc l))
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r' : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
end Cols
section Cont
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end Cont
section Sel
end Sel
section EmbFam
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
end EmbFam
section Dd
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
end Dd
section DdEmb
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
end DdEmb
section Final
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
end Final
section Inst
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
def kappaL (x : Dd.R') :
    K.LeftId (D.nd.O i) x →ₗ[D.nd.O i] (Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i))) where
  toFun p := ((K.incl (D.nd.O i) x p : Dd.R') : Dd.X' → Matrix (Fin D.R.nV) (Fin D.R.nV) (FractionRing (D.nd.O i)))
  map_add' p q := by rw [map_add]; rfl
  map_smul' c p := rfl
end Inst
section LeftFin
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
end LeftFin
section LatMInst
end LatMInst
end Formalism.MainNotions.N.KLift


