-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.fm_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:49.558512+00:00
-- url     : https://prove2.me/submissions/fd1e1339-06db-4216-97a4-286382031d29

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_c5.hex_d8.Thm_GlobalTheory_PDForm_LiftRes_mk_inj
import Theorems.hex_9b.hex_c4.Thm_GlobalTheory_PDForm_LiftRes_mOm_left
import Theorems.hex_d5.hex_6f.Thm_GlobalTheory_PDForm_LiftRes_mOm_right
import Theorems.hex_c4.hex_3a.Thm_GlobalTheory_PDForm_LiftRes_fm_apply
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution (U : AffOp D.X) (j : ℕ) : Function.Bijective (fm Λ U j) := by
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · rw [fm_apply, fm_apply] at h
    have := congrArg ((semiInv Λ U).mOm j) (mk_inj Λ U j h)
    rwa [mOm_left, mOm_left] at this
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨(semiInv Λ U).mOm j z, congrArg _ (mOm_right Λ U j z)⟩
end GlobalTheory.PDForm.LiftRes
