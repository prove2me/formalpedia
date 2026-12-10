-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.TieModel.rx_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:21.937249+00:00
-- url     : https://prove2.me/submissions/fefa0b9c-e553-40d5-97c2-6e4a49a730b7

import Mathlib
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_2c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyCongOne
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUniqueIsCrd
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TieModel
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Col2 NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Col
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
namespace GlobalTheory.Mem.Top.Bl.TieModel
theorem _root_.solution {t : RowsT K w Z Wt p0} (x : RXs t) (μ) (h : ¬ Formalism.IndefR.RecTie.Used0 (w.D Z) μ) : p0.s.iota μ = 0 := by
  have hm : 0 < (w.D Z).R.m := t.r.Y.hm
  have : ∀ n, 0 < n → p0.s.downTo μ n = 0 := by
    rintro (_ | n) hn
    · omega
    · rw [RowSide.downTo, (x.io μ n h).2, LinearMap.comp_zero]
  rw [RowSide.iota, this _ hm, LinearMap.zero_comp, LinearMap.comp_zero]
end GlobalTheory.Mem.Top.Bl.TieModel
