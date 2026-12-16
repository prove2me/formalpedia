-- Prove2me | Definitions.hex_2d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffZeroEqZeroIff
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffZeroEqZeroIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:40:35.132483+00:00
-- url     : https://prove2.me/theorems/2d9adead-6a2e-59dd-a028-a183c534cda7
-- title:
--   Coeff Zero Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Coeff Zero Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffZeroEqZeroIff.lean

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo GlobalTheory.ShFam.Pad
namespace GlobalTheory.ShFam.PinPlace
variable {D : D7} {p : ℕ} [Fact p.Prime] {la : PlL D p} {jc : DV.KW p →+* ℂ}
end GlobalTheory.ShFam.PinPlace


