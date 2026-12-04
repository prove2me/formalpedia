-- Prove2me | Definitions.hex_da.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTop
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:08.036711+00:00
-- url     : https://prove2.me/theorems/dac244c9-2ac2-5539-81b0-3656199fc668
-- title:
--   Cut EXMk Top
-- statement:
--   Definitions and structural lemmas for Cut EXMk Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXMkTop.lean

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_36.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpNormPiLe
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_06.hex_9d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkCpt
import Definitions.hex_c7.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMK2
import Definitions.hex_42.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopKr
import Definitions.hex_2e.hex_93.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMKTop
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_OSAux_avg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section alg
variable {k p ρ : ℕ}
end alg
end Formalism.FourierDecayAlt.P.CutEX.MkTopPf
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutEX.MkTopPf
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section right
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end right
end Formalism.FourierDecayAlt.P.CutEX.MkTopPf
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopPf
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section avg
end avg
end Formalism.FourierDecayAlt.P.CutEX.MkTopPf
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


