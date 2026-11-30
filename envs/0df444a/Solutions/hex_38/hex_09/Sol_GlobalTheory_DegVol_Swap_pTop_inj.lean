-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.pTop_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:46.590154+00:00
-- url     : https://prove2.me/submissions/b59ce5fc-deef-4ad9-9f53-19029dd5ea2e

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_DegVol_Swap_res_ext
import Theorems.hex_47.hex_08.Thm_GlobalTheory_DegVol_Swap_pTop_eq
import Theorems.hex_76.hex_92.Thm_GlobalTheory_DegVol_Swap_res_extS
import Theorems.hex_98.hex_a7.Thm_GlobalTheory_DegVol_Swap_pOf_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.Swap
open GlobalTheory.Amp.Swap
variable {k r j : ℕ}
namespace GlobalTheory.DegVol.Swap
theorem _root_.solution : Function.Injective (pTop k r j) := by
  intro q q' h
  rw [pTop_eq, pTop_eq] at h
  have := Prod.ext_iff.1 (pOf_inj h)
  exact Prod.ext (Function.LeftInverse.injective (res_ext _ _) this.1) (Function.LeftInverse.injective res_extS this.2)
end GlobalTheory.DegVol.Swap
