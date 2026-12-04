-- Prove2me | Definitions.hex_76.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicComplete
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteProjectiveLiftOfIsAdicComplete
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:48:40.489484+00:00
-- url     : https://prove2.me/theorems/76481959-7c44-5c9d-a176-bfde4644e4ca
-- title:
--   Exists Finite Projective Lift Of Is Adic Complete
-- statement:
--   Definitions and structural lemmas for Exists Finite Projective Lift Of Is Adic Complete, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteProjectiveLiftOfIsAdicComplete.lean

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Prism
namespace GlobalTheory.BSP.LiftProj
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.BSP.LiftProj


