-- Prove2me | Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:58:28.695936+00:00
-- url     : https://prove2.me/theorems/0bd82ef6-63e8-5cfa-92a8-6b4684c16a42
-- title:
--   Cut SERDIdent Of AB
-- statement:
--   Definitions and structural lemmas for Cut SERDIdent Of AB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentOfAB.lean

import Definitions.hex_ce.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDAsm
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
section Lin
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable [FiniteDimensional ℂ Wp]
end Lin
end Formalism.FourierDecayAlt.P.CutSE


