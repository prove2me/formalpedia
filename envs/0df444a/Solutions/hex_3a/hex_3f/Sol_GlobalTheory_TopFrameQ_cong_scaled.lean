-- Prove2me | solution 1 for GlobalTheory.TopFrameQ.cong_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:38:51.185819+00:00
-- url     : https://prove2.me/submissions/19466c83-5e99-4fc0-94b7-cda76ec8cf92

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtFormOfMemStdAt
import Definitions.hex_a5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumLawK1DepthTwiceM
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_bd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepDatumTwistPrimeInvariantCongruentFrames
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f6.hex_21.Thm_Formalism_L2_Col_ChainCounts_qOf_ne_zero
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.TopStep GlobalTheory.TopLaw
open GlobalTheory GlobalTheory.TopFrameQ
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopFrameQ
theorem _root_.solution {n : ℕ} (κ : Sp E n ≃ₗ[E] Sp E n) {D M : ℕ} (hMD : M ≤ D)
    (hκ : ∀ w ∈ stdAt E n P, ((qOf P : E) ^ D)⁻¹ • (κ w - w) ∈ stdAt E n P)
    {v : Sp E n} (hv : ((qOf P : E) ^ M) • v ∈ stdAt E n P) :
    ((qOf P : E) ^ (D - M))⁻¹ • (κ v - v) ∈ stdAt E n P := by
  have hq : (qOf P : E) ≠ 0 := qOf_ne_zero
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMD
  have h := hκ _ hv
  rw [map_smul, ← smul_sub, smul_smul] at h
  rw [Nat.add_sub_cancel_left]
  convert h using 2
  rw [pow_add]
  field_simp
end GlobalTheory.TopFrameQ
