-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.induction_imports_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:43:12.091493+00:00
-- url     : https://prove2.me/submissions/15058974-9151-43fe-bf58-a9ba4afc89ca

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.StepImportsQOfParts := by
  intro hM hW hPR hI3 hAB hJ hI4 hI4' hI5 hR hWR hPRat
  obtain ⟨CR, hCR, hR⟩ := hR
  obtain ⟨Cd, hCd, hWR⟩ := hWR
  refine ⟨CR, Cd, Real.exp 3, hCR, hCd, (Real.exp_pos 3).le, fun P l L j lam α β Lb c Ntot hH w hw hl => ?_⟩
  exact ⟨hM P l L j lam α β Lb c Ntot hH w hw hl, hW P l L j lam α β Lb c Ntot hH w hw hl,
    hPR P l L j lam α β Lb c Ntot hH w hw hl, hI3 P l L j lam α β Lb c Ntot hH w hw hl,
    hAB P l L j lam α β Lb c Ntot hH w hw hl, hJ P l L j lam α β Lb c Ntot hH w hw hl,
    hI4 P l L j lam α β Lb c Ntot hH w hw hl, hI4' P l L j lam α β Lb c Ntot hH w hw hl,
    hI5 P l L j lam α β Lb c Ntot hH w hw hl, hR P l L j lam α β Lb c Ntot hH w hw hl,
    hWR P l L j lam α β Lb c Ntot hH w hw hl, hPRat P l L j lam α β Lb c Ntot hH w hw hl⟩
end Formalism.FourierDecayAlt.P
