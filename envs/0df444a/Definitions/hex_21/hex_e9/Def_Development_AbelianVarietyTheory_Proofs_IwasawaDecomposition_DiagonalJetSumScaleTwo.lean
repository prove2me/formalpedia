-- Prove2me | Definitions.hex_21.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagonalJetSumScaleTwo
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagonalJetSumScaleTwo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T11:20:04.146957+00:00
-- url     : https://prove2.me/theorems/21e9caba-58ce-5acc-9877-b9891669ca9b
-- title:
--   Diagonal Jet Sum Scale Two
-- statement:
--   Definitions and structural lemmas for Diagonal Jet Sum Scale Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagonalJetSumScaleTwo.lean

import Mathlib
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulCoeEqZero
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory Formalism.L2.Pj GlobalTheory.Serre GlobalTheory.RayEv GlobalTheory.ExpUniqCh0
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ExpUniqCh0
end GlobalTheory.ExpUniqCh0


