-- Prove2me | Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:24:07.488426+00:00
-- url     : https://prove2.me/theorems/1f4f9584-1d1a-5f84-a3fe-c77381ba6721
-- title:
--   Block Of Choices
-- statement:
--   Definitions and structural lemmas for Block Of Choices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
section form
variable {V : Type} [AddCommGroup V] [Module ℂ V] (Dv : V → Prop) (β : V → V → ℂ)
end form
section choices
end choices
section block0
variable {V : Type} [AddCommGroup V] [Module ℂ V] (Dv : V → Prop) (β : V → V → ℂ)
end block0
section choice
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (Dv : V → Prop) (Dw : W → Prop) (β : V → V → ℂ) (γ : W → W → ℂ) (π : V → W → ℂ)
end choice
end
end Formalism.FourierDecayAlt.P.PBL


