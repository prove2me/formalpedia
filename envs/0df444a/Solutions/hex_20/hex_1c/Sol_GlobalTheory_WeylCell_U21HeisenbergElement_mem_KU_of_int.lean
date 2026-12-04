-- Prove2me | solution 1 for GlobalTheory.WeylCell.U21HeisenbergElement.mem_KU_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:58:37.2527+00:00
-- url     : https://prove2.me/submissions/adbd735d-7972-4ca3-abc1-062e610257c9

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
import Theorems.hex_ca.hex_b0.Thm_Formalism_UG_P_cartan_mem_of_entries
import Theorems.hex_d1.hex_1c.Thm_GlobalTheory_LFun_IntPtsUnitary_coe_KU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.WeylCell.U21HeisenbergElement
theorem _root_.solution {σ : L →+* L} (hσ : ∀ x, Valued.v (σ x) = Valued.v x) {n : ℕ} (g : GU σ n)
    (hg : ∀ s t, Valued.v (((g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) s t) ≤ 1) : g ∈ KU σ n := by
  rw [← SetLike.mem_coe, GlobalTheory.LFun.IntPtsUnitary.coe_KU]
  refine P.cartan_mem_of_entries (intL L) _ hg fun s t => ?_
  rw [(GlobalTheory.LGrp.mem_GU_iff σ n (g : GL (Fin n) L)).1 g.2 s t]
  show Valued.v (σ _) ≤ 1
  rw [hσ]; exact hg _ _
end GlobalTheory.WeylCell.U21HeisenbergElement
