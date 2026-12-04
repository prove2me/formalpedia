-- Prove2me | solution 1 for GlobalTheory.CoordSep.IsThetaFam.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:22.597863+00:00
-- url     : https://prove2.me/submissions/cfe86ad7-5136-4534-918a-4ef03e2837bb

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_7e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSecValueIsUnit
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_CoordSep_exists_ratio_base
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_37.hex_c6.Thm_GlobalTheory_SymLiftOdd_id_eq_lift
import Theorems.hex_4a.hex_7f.Thm_GlobalTheory_SymLiftOdd_surj_fst
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_SymLiftOdd_symLift_unique
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_5a.hex_4a.Thm_GlobalTheory_ThetaCoord_exists_unit_of_isGenSec
import Theorems.hex_0f.hex_9c.Thm_GlobalTheory_ThetaCoord_lift_fst_left
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_WeilCube_surj_fst
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
open GlobalTheory GlobalTheory.CoordSep
open GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} (P : PolAV S) {T : Over S}
variable {P}
namespace GlobalTheory.CoordSep
namespace IsThetaFam
theorem _root_.solution (hG : GlobalFnsSt) [Subsingleton T.left] {k : ℕ} (hk : Odd k) {a : ℤ} {I : Type}
    {x : I → (T ⟶ P.A)} {t t' : I → LB.Sec (LPow P.A P.L a T)} (H : IsThetaFam P k a x t)
    (H' : IsThetaFam P k a x t') :
    ∃ e : Γ(T.left, ⊤)ˣ, ∀ i, SecM.ofSec P.A (t' i) = (e : Γ(T.left, ⊤)) • SecM.ofSec P.A (t i) := by
  have hL := P.isLB
  obtain ⟨th, s₁, α, U, hth, hα, hs₁, hU, ht⟩ := H
  obtain ⟨th', s₁', α', U', hth', hα', hs₁', hU', ht'⟩ := H'
  obtain ⟨ρ, hρ⟩ := exists_unit_of_isGenSec hth' hth
  obtain ⟨c, hc⟩ := exists_ratio_base hL (fst T P.A).left (lift (𝟙 T) (1 : T ⟶ P.A)).left
    (by rw [← Over.comp_left, lift_fst]; rfl) (SymLiftOdd.surj_fst hG P.isAb T) hα' hα
  refine ⟨ρ * c, fun i => ThetaAct.sv_ext hL fun y J hJ => ?_⟩
  rw [ThetaAct.sv_smul _ _ _ _ hJ, gs_unit _ _ ⊤ trivial, map_mul, Category.id_comp, SymLiftOdd.id_eq_lift]
  change sv P.A (t' i) _ y J = _ * sv P.A (t i) _ y J
  have a₀ : tval (U' i) (lift (fst T P.A) (snd T P.A)).left y J = tval (U i) (lift (fst T P.A) (snd T P.A)).left y J :=
    val_corr hJ (SymLiftOdd.symLift_unique hG P.isAb hL hk.pow _ _ (hU' i) (hU i)) _
  have a₁ : ∀ p : T ⊗ P.A ⟶ P.A, bval (b := 1) α' (lift (fst T P.A) p).left y J =
      bval (b := 1) α (lift (fst T P.A) p).left y J * gm (fst T P.A).left y ⊤ c := fun p => by
    have := hc _ (lift (fst T P.A) p).left y J hJ
    rw [lift_fst_left] at this
    exact this
  have a₃ : ∀ p : T ⊗ P.A ⟶ P.A, sv P.A th' (lift (fst T P.A) p).left y J =
      (gm (fst T P.A).left y ⊤ ρ).val * sv P.A th (lift (fst T P.A) p).left y J := fun p => by
    have := ThetaAct.sv_smul (ρ : Γ(T.left, ⊤)) (SecM.ofSec P.A th) (lift (fst T P.A) p).left y hJ
    rw [← hρ, lift_fst_left, gs_unit _ _ ⊤ trivial] at this
    exact this
  rw [sv_act (hU' i).pt_eq (ht' i) _ hJ, sv_act (hU i).pt_eq (ht i) _ hJ, sv_mulPull hs₁ _ hJ, sv_mulPull hs₁' _ hJ,
    a₀, a₁, a₃, Units.val_mul, Units.val_mul]
  ring
end IsThetaFam
end GlobalTheory.CoordSep
