-- Prove2me | Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSupLatticeComponentEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeSupLatticeComponentEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:54:57.217485+00:00
-- url     : https://prove2.me/theorems/b9de773d-8016-5757-96c7-d490116a7051
-- title:
--   Degree Sup Lattice Component Eq
-- statement:
--   Definitions and structural lemmas for Degree Sup Lattice Component Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeSupLatticeComponentEq.lean

import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_a6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeDegreeEqNegLogFrameHeightStatement
import Definitions.hex_d0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticeHermitianInvariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompHS
section General
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
end General
end GlobalTheory.CompHS


