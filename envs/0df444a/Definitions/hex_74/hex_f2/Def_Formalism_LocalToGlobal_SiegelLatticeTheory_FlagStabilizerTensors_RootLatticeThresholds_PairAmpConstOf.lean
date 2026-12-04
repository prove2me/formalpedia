-- Prove2me | Definitions.hex_74.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstOf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstOf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:34:47.298231+00:00
-- url     : https://prove2.me/theorems/74f2f69b-60d7-5dbd-8efa-85d43bb7c476
-- title:
--   Pair Amp Const Of
-- statement:
--   Definitions and structural lemmas for Pair Amp Const Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairAmpConstOf.lean

import Mathlib
import Definitions.hex_be.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ToTermAct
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.PoincareInHH.PoincareSetting
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Pair
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
def mvRow (L : Iof Y.TR) (r : Rw (Y.what₂ u) (Y.what₂ u') Y.TR) : Rw (Y.what₂ u) (Y.what₂ u') Y.TR :=
  (r.1, r.2.1, r.2.2 * L)
end Pair
end Formalism.L2.SG.Pf.KernelOfEmbedding


