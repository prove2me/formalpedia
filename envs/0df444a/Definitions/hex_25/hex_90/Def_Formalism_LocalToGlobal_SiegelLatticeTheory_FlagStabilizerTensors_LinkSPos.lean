-- Prove2me | Definitions.hex_25.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T18:59:47.224872+00:00
-- url     : https://prove2.me/theorems/25907045-0a36-5e84-863c-3d1532adc932
-- title:
--   Link SPos
-- statement:
--   Definitions and structural lemmas for Link SPos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSPos.lean

import Mathlib
import Definitions.hex_0a.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_CountT
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (C0 : ℝ)
def kloostermanDiagonalThreshold (hC : Formalism.L2.SG.RowsPos.KppDiagP) (l : List ℝ) : ℝ :=
  max 3 (max (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0 (by norm_num) (by norm_num)).choose
    (hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0 (by norm_num) (by norm_num)).choose_spec.choose)
def cDiagLP (hC : Formalism.L2.SG.RowsPos.DiagLP) (l : List ℝ) :=
  hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0 1 (by norm_num) (by norm_num)
def thmDLP (hC : Formalism.L2.SG.RowsPos.DiagLP) (l : List ℝ) : ℝ :=
  max (cDiagLP C0 hC l).choose (cDiagLP C0 hC l).choose_spec.choose + 1
def thDLP (hC : Formalism.L2.SG.RowsPos.DiagLP) (l : List ℝ) : ℝ :=
  if h : thmDLP C0 hC (l.take 16) ≤ l.getD 17 0 then
    max 3 (max ((cDiagLP C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose
      ((cDiagLP C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose_spec.choose)
  else 3
end Formalism.L2.SG.ThmSOwn


