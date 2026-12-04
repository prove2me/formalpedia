-- Prove2me | Definitions.hex_63.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsNormPull
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:11:45.357117+00:00
-- url     : https://prove2.me/theorems/63d51092-7ea0-50f4-9c48-c895fd049655
-- title:
--   Is Norm Pull
-- statement:
--   Definitions and structural lemmas for Is Norm Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsNormPull.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_2d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsThirdToSixthOfLaws
import Definitions.hex_76.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBasisOfCoord
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.TestFibre
section
variable {R : Type} [CommRing R] [IsDomain R] (A : PolAV (Spec (CommRingCat.of (FractionRing R))))
  {F : Type} [Field F] [Algebra (FractionRing R) F]
abbrev cF (R : Type) [CommRing R] [IsDomain R] {F : Type} [Field F] [Algebra (FractionRing R) F] (c : F) :
    Γ((TFK (R := R) F).left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c
def IsComb {k : ℕ} {J : Type} [Fintype J] (s : J → SecA A F k) (b : J → F) (t : SecA A F k) : Prop :=
  ∀ j, t.f j = ∑ l, liftFun A.A _ (cF R (b l)) * (s l).f j
abbrev FrameAt (x : TFK (R := R) F ⟶ A.A) : Type :=
  LB.Gen (LB.LinComb A.L (Y := (TFK (R := R) F).left) (K := Fin 1) (fun _ => x.left) (fun _ => 1))
def ValIs {k : ℕ} (t : SecA A F k) (x : TFK (R := R) F ⟶ A.A) (e : FrameAt A x) (c : F) : Prop :=
  ∀ z J, Good A.L z J → sA t (ptSecT A.A x).left z J =
    @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z c) * (val (powFrame A.A A.L x e k) (𝟙 _) z J).val
def IsNormPull (ρ : LB.Gen (A.L.pull (eSec A.A))) (m N : ℕ) (th : SecA A F 1) (s : SecA A F N) : Prop :=
  ∃ α : LB.Gen (LB.LinComb A.L (K := Fin 2) ![(snd (TFK (R := R) F) A.A).left, (snd (TFK (R := R) F) A.A ^ m).left]
      ![(N : ℤ), -((1 : ℕ) : ℤ)]),
    α.IsGen ∧ LB.Gen.Corr A.L _ _ _ _ (LB.pullGen A.L _ _ α (ptSecT A.A 1).left)
      (rigT A.A A.L ρ (TFK (R := R) F) ((N : ℤ) - 1)) ∧
    IsTwistPull A.A A.L (mulT A.A _ m) (snd _ A.A ^ m) (lift_snd _ _) (N : ℤ) ((1 : ℕ) : ℤ) α th s
end
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
def PtsOver (x : S.Gam → (TFK (R := u.V) (PadicAlgCl p) ⟶ u.A.A)) : Prop :=
  ∀ a, (x a).left ≫ u.φ = spMap y₀ ≫ (ρ.pt a).left
def SecsOver (x : S.Gam → (TFK (R := u.V) (PadicAlgCl p) ⟶ u.A.A)) (rig : LB.Gen (u.A.L.pull (eSec u.A.A)))
    (e : ∀ a, FrameAt u.A (x a)) (th : SecA u.A (PadicAlgCl p) 1) (s : S.J → SecA u.A (PadicAlgCl p) S.N) : Prop :=
  rig.IsGen ∧ (∀ a, IsTorsFrame u.A rig (S.r * S.N) (x a) (e a)) ∧
  (∀ a, ValIs u.A th (x a) (e a) (y₀ ⟨S.th a, S.th_mem a⟩)) ∧
  (∀ i a, ValIs u.A (s i) (x a) (e a) (y₀ ⟨S.ev a i, S.ev_mem a i⟩)) ∧
  IsNormPull u.A rig (ρ.n ^ ρ.k) S.N th (s ρ.i₀) ∧
  ∀ a, ∃ θ : ThetaGrp u.A.A u.A.L (S.N : ℤ) (TFK (R := u.V) (PadicAlgCl p)),
    SymLift u.A.A u.A.L S.N S.N (x (S.r • a)) θ ∧ ∀ i σ, IsActOf u.A.A u.A.L S.N θ (s i) σ →
      IsComb u.A s (fun j => y₀ (algebraMap o S.R (S.ρ a j i))) σ
def NormIs (l : u.Lab) (ϖ : u.V) (Q : u.D.toPre.X → ℤ) (v : AddValuation (PadicAlgCl p) (WithTop ℚ)) (lam : ℝ) : Prop :=
  0 < lam ∧ QForm.IsQ u.D.toPre ϖ Q ∧ (∀ χ, l.q χ = lam * Q χ) ∧
  (∀ (c : PadicAlgCl p) (r : ℚ), (r : WithTop ℚ) ≤ v c ↔ ‖c‖ ≤ Real.exp (-(lam * r))) ∧
  ∀ (c : PadicAlgCl p) (r : ℚ), v c = (r : WithTop ℚ) ↔ ‖c‖ = Real.exp (-(lam * r))
end GlobalTheory.TestFibre
end


