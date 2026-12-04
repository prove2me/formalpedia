-- Prove2me | Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:58:54.117888+00:00
-- url     : https://prove2.me/theorems/c64eb271-4c1c-5a93-b4d9-07b1de7caff9
-- title:
--   Cut NFMain S
-- statement:
--   Definitions and structural lemmas for Cut NFMain S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFMainS.lean

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_f4.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFFormIdS
import Definitions.hex_b6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormDone
import Definitions.hex_27.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENFMainS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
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
def flCutS (k r : ℕ) (n : ℕ) (g : B.Mat k r) : ℂ :=
  ((Real.smoothTransition ((4 - ∑ i, ∑ j, Complex.normSq ((((n : ℝ) + 1)⁻¹ • g) i j)) / 3) : ℝ) : ℂ)
end
end Formalism.FourierDecayAlt.P.CutBP


