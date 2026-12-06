-- Prove2me | solution 1 for Formalism.L2.Col.qsp_locL_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:15.670996+00:00
-- url     : https://prove2.me/submissions/da702503-d91e-46c3-9cfb-c336f625f1f6

import Definitions.hex_ce.hex_f7.Def_Formalism_LocalToGlobal_Columns_TwQBridge
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Definitions.hex_16.hex_9e.Def_Formalism_LocalToGlobal_Columns_TwQBOpen
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_ea.hex_4a.Thm_Formalism_MainNotions_Gaps_LG_sc_left_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.Col
theorem _root_.solution {z : Fin n → E ⊗[F] v.adicCompletion F} (hz : z ∈ Formalism.L2.Herm.locL v (stdLat E n)) (i : Fin n) :
    z i ∈ Formalism.BasicNotions.intV E v := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hy i trivial)
    show inclE (F := F) (v.adicCompletion F) (y i) ∈ _
    rw [← hr]
    exact Formalism.MainNotions.Gaps.LG.sc_left_mem v r
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | smul a x _ hx => exact Subring.mul_mem _ a.2 hx
end Formalism.L2.Col
