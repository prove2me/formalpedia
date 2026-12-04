-- Prove2me | solution 1 for GlobalTheory.Ex.ThetaSeries.isThetaPt_of_thC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:02.355997+00:00
-- url     : https://prove2.me/submissions/2d459463-149f-4d9e-b815-ed063c3478e3

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisingFactorStatement
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsEqDegenerationSeries
import Theorems.hex_d8.hex_56.Thm_GlobalTheory_Ex_ThetaSeries_sval_valueAt
import Theorems.hex_80.hex_7d.Thm_GlobalTheory_Ex_ThetaSeries_isThetaPt_of_data
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_3b.hex_c2.Thm_GlobalTheory_NormTheta_rigT_isGen
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_ThetaPtExist_exists_isTwistPull
import Theorems.hex_06.hex_83.Thm_GlobalTheory_ThetaPtExist_exists_isValueAt
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_68.hex_7e.Thm_GlobalTheory_existsUnique_thetaConst
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaSeries
open GlobalTheory.UT GlobalTheory.UT.SymFrame ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {T : Over S}
namespace GlobalTheory.Ex.ThetaSeries
theorem _root_.solution (hL : LL) {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) {F : Type} [Field F] [CharZero F] [Algebra (FractionRing R) F]
    {ρ : LB.Gen (A.L.pull (eSec A.A))} (hρ : ρ.IsGen) {m : ℕ} (hm : Odd m) {th : SecA A F 1}
    (hth : IsGenSec A.A A.L 1 th) {Ix : Type} {x : Ix → (TFK (R := R) F ⟶ A.A)} (hx : ∀ i, x i ^ (m ^ 2) = 1)
    {v : Ix → F} {u : F} (hu : u ≠ 0) (hv : ∀ i t c, ThC A ρ m th (x i) t c → v i = u * c) :
    IsThetaPt A m x fun i => fnOf (v i) := by
  have : Subsingleton (TFK (R := R) F).left := inferInstanceAs (Subsingleton (PrimeSpectrum F))
  obtain ⟨⟨_, _⟩, α, s₁, _, hα, hn, hs₁, -⟩ :=
    (existsUnique_thetaConst hL R A F ρ hρ m hm th 1 (one_pow _)).exists
  have hU : ∀ i, ∃ θ, SymLift A.A A.L ((m ^ 2 : ℕ) : ℤ) (m ^ 2) (x i) θ := fun i => by
    obtain ⟨⟨_, _⟩, _, _, θ, -, -, -, hθ, -⟩ := (existsUnique_thetaConst hL R A F ρ hρ m hm th (x i) (hx i)).exists
    exact ⟨θ, hθ⟩
  choose U hU using hU
  choose s₂ hs₂ using fun i => ThetaPtExist.exists_isTwistPull A.isLB (translT A.A (U i).pt) (translPt A.A (U i).pt)
    (lift_snd _ _) ((m ^ 2 : ℕ) : ℤ) ((m ^ 2 : ℕ) : ℤ) (U i).φ (U i).isGen s₁
  have hτ := NormTheta.rigT_isGen (T := TFK (R := R) F) hρ ((m ^ 2 : ℕ) : ℤ)
  choose w hw using fun i => ThetaPtExist.exists_isValueAt A.isLB (s₂ i) 1
    (rigT A.A A.L ρ (TFK (R := R) F) ((m ^ 2 : ℕ) : ℤ)) hτ
  have un : ∀ a : F, a ≠ 0 → IsUnit (fnOf a) := fun a ha =>
    (IsUnit.mk0 _ ha).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  have hmu : IsUnit (m : Γ((TFK (R := R) F).left, ⊤)) := by
    have := un m (Nat.cast_ne_zero.2 hm.pos.ne')
    rwa [fnOf, map_natCast] at this
  refine isThetaPt_of_data A hm hmu (Nat.cast_pow m 2) th s₁ α _ U s₂ w (un u hu).unit
    ⟨hth, hα, hτ, hs₁, hU, hs₂, hw, fun i => ?_⟩
  obtain ⟨c, hc⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of F)).inv).2 (w i)
  have hc' : fnOf c = w i := hc
  rw [hv i (s₂ i) c ⟨α, s₁, U i, hα, hn, hs₁, hU i, hs₂ i, fun z J hJ => by
    have := sval_valueAt (hw i) hJ
    rw [← hc'] at this
    exact this⟩, ← hc']
  exact map_mul _ u c
end GlobalTheory.Ex.ThetaSeries
