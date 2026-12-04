-- Prove2me | Definitions.hex_7e.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNExt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNExt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:49:13.085849+00:00
-- url     : https://prove2.me/theorems/7e376905-e7cf-5e7d-9ed6-f67c2d6205d0
-- title:
--   Cut NFCore NExt
-- statement:
--   Definitions and structural lemmas for Cut NFCore NExt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFCoreNExt.lean

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_1a.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomVMul
import Theorems.hex_26.hex_34.Thm_Formalism_FourierDecayAlt_P_LEx1_extract
import Theorems.hex_62.hex_55.Thm_Formalism_FourierDecayAlt_P_LEx2_extract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
section scoef
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end scoef
section extract
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end extract
end
end Formalism.FourierDecayAlt.P.CutBP


