-- Prove2me | Definitions.hex_c0.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:27.846821+00:00
-- url     : https://prove2.me/theorems/c026a08f-ed69-50a6-81a9-87da5907ee2a
-- title:
--   Cut NFLeib Asm
-- statement:
--   Definitions and structural lemmas for Cut NFLeib Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibAsm.lean

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section cont
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end cont
end
end Formalism.FourierDecayAlt.P.CutBP


