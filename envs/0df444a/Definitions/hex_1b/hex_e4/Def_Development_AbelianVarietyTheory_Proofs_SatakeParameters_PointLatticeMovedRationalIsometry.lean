-- Prove2me | Definitions.hex_1b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointLatticeMovedRationalIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointLatticeMovedRationalIsometry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:30:03.449608+00:00
-- url     : https://prove2.me/theorems/1be4b782-fdef-578f-8b58-c35cd2c6656a
-- title:
--   Point Lattice Moved Rational Isometry
-- statement:
--   Definitions and structural lemmas for Point Lattice Moved Rational Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PointLatticeMovedRationalIsometry.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwLatRat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwLatRat
end


