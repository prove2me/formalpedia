-- Prove2me | Definitions.hex_ff.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:23:08.135227+00:00
-- url     : https://prove2.me/theorems/ff31bf4c-eb43-5f8d-a658-b97a6740b4e5
-- title:
--   Weight Const B
-- statement:
--   Definitions and structural lemmas for Weight Const B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstB.lean

import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Blocks
def eSum {K : Type} (r : ℕ) : ℕ → List (ℕ × K) → ℕ
  | _, [] => 0
  | b, (s, _) :: rest => s * (2 * (r + 1 - (b + s - 1)) + s - 1) + eSum r (b + s) rest
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Blocks
section Block
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Block
section Weight
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
end Weight
section Const
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
def EligTotPos : Prop :=
  ∀ (t : Formalism.L2.SG.TermDef.Term D u u' (X.Fu u) (Y.what₂ u)) (w : Point D.host.E (D.R.rS + 1)),
    Formalism.L2.SG.DataInst.Elig t → t.atPt w → TotPos (Gpt (D.mem u).A.T (D.mem u').A.T w)
end Const
end Formalism.L2.SG.WConst


