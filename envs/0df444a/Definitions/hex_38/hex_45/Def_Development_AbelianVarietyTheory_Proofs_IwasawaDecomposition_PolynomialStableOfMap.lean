-- Prove2me | Definitions.hex_38.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialStableOfMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialStableOfMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:41:00.180238+00:00
-- url     : https://prove2.me/theorems/3845826e-060d-547a-813d-488a9bd87639
-- title:
--   Polynomial Stable Of Map
-- statement:
--   Definitions and structural lemmas for Polynomial Stable Of Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialStableOfMap.lean

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ShFam GlobalTheory.Models
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


