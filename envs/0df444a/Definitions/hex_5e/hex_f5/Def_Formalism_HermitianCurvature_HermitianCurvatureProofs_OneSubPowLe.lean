-- Prove2me | Definitions.hex_5e.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_OneSubPowLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:12:09.097012+00:00
-- url     : https://prove2.me/theorems/5ef54320-c6b5-5487-9ede-4aee06c36eac
-- title:
--   One Sub Pow Le
-- statement:
--   Definitions and structural lemmas for One Sub Pow Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OneSubPowLe.lean

import Definitions.hex_36.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Lam1
import Definitions.hex_1c.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmLongContinuousOn
import Theorems.hex_e6.hex_1d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_L3_Lam1
import Theorems.hex_68.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx6_L3_Lam1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.GermRateSplit
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
section vec
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
end vec
section rho
end rho
end
end Formalism.FourierDecayAlt.P.GermRateSplit


