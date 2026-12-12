-- Prove2me | Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedSiegelBasisBalancedForms
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedSiegelBasisBalancedForms
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:17:37.454665+00:00
-- url     : https://prove2.me/theorems/025436da-eb9c-5301-935a-94742bf25a14
-- title:
--   Exists Adapted Siegel Basis Balanced Forms
-- statement:
--   Definitions and structural lemmas for Exists Adapted Siegel Basis Balanced Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAdaptedSiegelBasisBalancedForms.lean

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_6f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReducedBasisOfPosDefFormStatement
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSiegelReductionOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.RedTh
end GlobalTheory.RedTh


