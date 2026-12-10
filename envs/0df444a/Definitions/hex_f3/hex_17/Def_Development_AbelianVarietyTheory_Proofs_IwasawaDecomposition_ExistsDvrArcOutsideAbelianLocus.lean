-- Prove2me | Definitions.hex_f3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrArcOutsideAbelianLocus
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrArcOutsideAbelianLocus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:00:02.165053+00:00
-- url     : https://prove2.me/theorems/f317b8ad-0412-5310-b0ab-35ccc0005aaf
-- title:
--   Exists Dvr Arc Outside Abelian Locus
-- statement:
--   Definitions and structural lemmas for Exists Dvr Arc Outside Abelian Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDvrArcOutsideAbelianLocus.lean

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_cb.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialSupportHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
namespace GlobalTheory.HorizTrait
end GlobalTheory.HorizTrait


