-- Prove2me | solution 1 for GlobalTheory.TermsMove.val_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:33:36.294801+00:00
-- url     : https://prove2.me/submissions/e5348de8-1afc-4e6d-b747-cb99ad5c6c6f

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_92.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedMemberDividingThetaConstantNeZero
import Definitions.hex_4a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointsFramesThetaSectionGenericFibreMember
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_87.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinCombValueAct
import Definitions.hex_50.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullIso
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.FieldBaseChange GlobalTheory.TorsionExt GlobalTheory.UT.CoefBasic
noncomputable section
open GlobalTheory GlobalTheory.TermsMove
open GlobalTheory.ArcPull GlobalTheory.ThetaBaseChange GlobalTheory.ThetaDescent GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
  {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
variable {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {Φ : A'.A.left ⟶ A.A.left} {v : LB.Iso A'.L (A.L.pull Φ)}
  {Ω : (TFK (R := R') F ⊗ A'.A).left ⟶ (TFK (R := R) F ⊗ A.A).left}
theorem _root_.solution {S F : Type} [CommRing S] [Field F] (κ : F →+* S) (k : ℕ) {σ σ' : S} {o e e' : Sˣ} {c : F} {ρ : Fˣ}
    (h : σ = κ c * (e ^ k).val) (h₁ : σ = (o ^ (k : ℤ)).val * σ') (h₂ : o.val * e'.val = κ ρ * e.val) :
    σ' = κ (c * (ρ⁻¹ ^ k).val) * (e' ^ k).val := by
  have hoi : (o:S) * ((o⁻¹ : Sˣ):S) = 1 := o.mul_inv
  have hκ : κ (ρ:F) * κ ((ρ⁻¹:Fˣ):F) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have he : (e:S) = κ ((ρ⁻¹:Fˣ):F) * (o:S) * e' := by
    calc (e:S) = κ ((ρ⁻¹:Fˣ):F) * (κ ρ * e) := by
          rw [← _root_.mul_assoc, _root_.mul_comm (κ _), hκ, _root_.one_mul]
      _ = _ := by rw [← h₂]; ring
  have h1' : σ = (o:S)^k * σ' := by rw [h₁, zpow_natCast, Units.val_pow_eq_pow_val]
  have hs' : σ' = ((o⁻¹:Sˣ):S)^k * σ := by
    rw [h1', ← _root_.mul_assoc, ← mul_pow, _root_.mul_comm ((o⁻¹:Sˣ):S), hoi, one_pow, _root_.one_mul]
  rw [hs', h]
  simp only [Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [he]
  have hone : ((o⁻¹:Sˣ):S)^k * (o:S)^k = 1 := by rw [← mul_pow, _root_.mul_comm, hoi, one_pow]
  calc _ = κ c * κ ((ρ⁻¹:Fˣ):F)^k * (e':S)^k * (((o⁻¹:Sˣ):S)^k * (o:S)^k) := by ring
    _ = _ := by rw [hone, _root_.mul_one]
