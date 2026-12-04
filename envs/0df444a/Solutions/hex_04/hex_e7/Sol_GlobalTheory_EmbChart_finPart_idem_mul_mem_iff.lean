-- Prove2me | solution 1 for GlobalTheory.EmbChart.finPart_idem_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:00:12.896927+00:00
-- url     : https://prove2.me/submissions/b364a1a0-c050-46c5-ae76-5459f6aa45d8

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Theorems.hex_2b.hex_b4.Thm_GlobalTheory_EmbChart_finPart_tensAt_mem_iff
import Theorems.hex_e6.hex_b0.Thm_GlobalTheory_EmbChart_idem_mul
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_2e.hex_6c.Thm_GlobalTheory_AdelicU_mem_intLoc_iff_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.NTheta IsDedekindDomain NumberField GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.EmbChart
open GlobalTheory.AdelicU
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)}
namespace GlobalTheory.EmbChart
theorem _root_.solution (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) (a : AE D) :
    finPart D (idem τ * a) ∈ intAE D ↔
      splitProj τ (compFin D.host.F D.host.E v a) ∈ v.adicCompletionIntegers D.host.F := by
  rw [idem_mul, finPart_tensAt_mem_iff, mem_intLoc_iff_split (isCMExt_host D) τ, map_mul, map_mul,
    splitProj_splitIdem, splitProj_comp_splitIdem, one_mul, zero_mul]
  exact and_iff_left (zero_mem _)
end GlobalTheory.EmbChart
