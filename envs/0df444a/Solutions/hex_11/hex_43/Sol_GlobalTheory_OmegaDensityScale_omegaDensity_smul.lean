-- Prove2me | solution 1 for GlobalTheory.OmegaDensityScale.omegaDensity_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:41.088062+00:00
-- url     : https://prove2.me/submissions/6e726dbf-b2a6-476e-8dd9-b5b62023331d

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaLebUnique
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions MeasureTheory Filter Topology Matrix
open GlobalTheory GlobalTheory.OmegaDensityScale
namespace GlobalTheory.OmegaDensityScale
theorem _root_.solution {P Q : ℕ} {μ : Measure (UpqT P Q)} {c : ENNReal}
    (h : OmegaDensity μ c) (a : NNReal) : OmegaDensity ((a : ENNReal) • μ) (a * c) := by
  obtain ⟨l, hl, ht⟩ := h
  refine ⟨l, hl, ?_⟩
  have h2 := ENNReal.Tendsto.const_mul (a := (a : ENNReal)) ht (Or.inr ENNReal.coe_ne_top)
  refine h2.congr fun r => ?_
  rw [Measure.smul_apply, smul_eq_mul, mul_div_assoc]
end GlobalTheory.OmegaDensityScale
