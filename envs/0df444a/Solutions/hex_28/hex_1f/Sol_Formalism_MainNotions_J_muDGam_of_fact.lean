-- Prove2me | solution 1 for Formalism.MainNotions.J.muDGam_of_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:32:24.157149+00:00
-- url     : https://prove2.me/submissions/7d1199aa-b065-45f9-bbb8-324ef82ae56c

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_J_log_DGam_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, FactDGam (Fm.D x i) C) : MuDGam Fm := by
  obtain ⟨C, x0, hC⟩ := h
  refine ⟨|C| * 10, max x0 (Fm.x1 + 1), fun x hx i u => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  obtain ⟨hN, -, -, -, -, -, -, -, -, -, -, -, -, hEta, hNodes, -⟩ := Fm.sizes x hx1 i
  exact log_DGam_le (Fm.L x i) hN hEta hNodes C (hC x hx0 i) u
end Formalism.MainNotions.J
