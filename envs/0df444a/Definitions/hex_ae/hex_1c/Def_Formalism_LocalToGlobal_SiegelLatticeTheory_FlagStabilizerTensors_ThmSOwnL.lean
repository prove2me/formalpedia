-- Prove2me | Definitions.hex_ae.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwnL
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwnL
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:47:30.111608+00:00
-- url     : https://prove2.me/theorems/ae1cac99-3364-5d4c-b43d-73d089f8d0e1
-- title:
--   Thm SOwn L
-- statement:
--   Definitions and structural lemmas for Thm SOwn L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ThmSOwnL.lean

import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_8e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCL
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
open scoped Classical InnerProductSpace ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.ThmSOwn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section DiagL
open Formalism.L2.SG.Full
variable (C0 : ℝ)
def cDiagL (hC : Formalism.L2.SG.RowsConc.DiagCL) (l : List ℝ) :=
  hC (l.getD 6 0 + 1) (1 / 4) 3 (1 / 2) (l.getD 13 0) C0 1
def thmDL (hC : Formalism.L2.SG.RowsConc.DiagCL) (l : List ℝ) : ℝ :=
  max (cDiagL C0 hC l).choose (cDiagL C0 hC l).choose_spec.choose + 1
def thDL (hC : Formalism.L2.SG.RowsConc.DiagCL) (l : List ℝ) : ℝ :=
  if h : thmDL C0 hC (l.take 16) ≤ l.getD 17 0 then
    max 3 (max ((cDiagL C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose
      ((cDiagL C0 hC (l.take 16)).choose_spec.choose_spec.2.2 (l.getD 17 0) h).choose_spec.choose)
  else 3
end DiagL
end Formalism.L2.SG.ThmSOwn


