-- Prove2me | Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:05:22.928158+00:00
-- url     : https://prove2.me/theorems/ba4ee748-a46b-5785-bb36-b746ecdbc16c
-- title:
--   PDehom Charpoly Forms
-- statement:
--   Definitions and structural lemmas for PDehom Charpoly Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
namespace DehomCharpolyForms
def homog {D : ℕ} (k : Fin (D + 1)) (N : ℕ) (G : MvPolynomial (Fin (D + 1)) ℚ) : MvPolynomial (Fin (D + 1)) ℚ :=
  ∑ e ∈ Finset.range (N + 1), X k ^ (N - e) * homogeneousComponent e G
end DehomCharpolyForms
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


