-- Prove2me | Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScaling
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScaling
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:56:42.924221+00:00
-- url     : https://prove2.me/theorems/3e2a934b-7294-5c44-ac49-57e2884d9055
-- title:
--   Chern Class Frobenius Scaling
-- statement:
--   Definitions and structural lemmas for Chern Class Frobenius Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernClassFrobeniusScaling.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationFlagFiltrationExistsStatement
import Definitions.hex_04.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationChernClassAdditiveStatement
import Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusChernClassScalingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagFrob
section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime]
  [CharZero O] [CharP (ResidueField O) p] {B : GlobalTheory.Vert.Model O}
end
end GlobalTheory.FlagFrob
end


