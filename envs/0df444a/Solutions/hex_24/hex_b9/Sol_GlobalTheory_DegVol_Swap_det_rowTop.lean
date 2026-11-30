-- Prove2me | solution 1 for GlobalTheory.DegVol.Swap.det_rowTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:26.628336+00:00
-- url     : https://prove2.me/submissions/2121d9f5-6630-452b-a88a-71862ae3d4bc

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Theorems.hex_59.hex_ca.Thm_GlobalTheory_DegVol_Swap_res_ext
import Theorems.hex_4f.hex_ce.Thm_GlobalTheory_DegVol_Swap_ext_rowTop
import Theorems.hex_64.hex_1d.Thm_GlobalTheory_DegVol_Swap_nil_rowLin
import Theorems.hex_10.hex_f9.Thm_GlobalTheory_Amp_Swap_det_eq_one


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
theorem _root_.solution (u : Matrix (Fin r) (Fin r) ℂ) (hu : ∀ a c : Fin r, ¬ j ≤ a.val → j ≤ c.val → u a c = 0)
    (hn : IsNilpotent (u - 1)) : LinearMap.det (rowTop k j u) = 1 :=
  det_eq_one (extR k r j) (Function.LeftInverse.injective (res_ext _ _)) _ (rowLin k u) (ext_rowTop u hu) (nil_rowLin u hn)
end GlobalTheory.DegVol.Swap
