-- Prove2me | Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:50:09.415223+00:00
-- url     : https://prove2.me/theorems/7617c883-5822-5ea2-8559-a0d2df9d397d
-- title:
--   Is FDiag Iff Diagonal
-- statement:
--   Definitions and structural lemmas for Is FDiag Iff Diagonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsFDiagIffDiagonal.lean

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
namespace Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def IsFDiag (V : HSp D) : Prop :=
  ∃ d : Fin V.rank → D.host.F, V.gram = Matrix.diagonal (fun i => algebraMap D.host.F D.host.E (d i))
end Formalism.IndefR


