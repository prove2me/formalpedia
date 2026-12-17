-- Prove2me | Definitions.hex_f5.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHeightBoundedBelow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:20.838568+00:00
-- url     : https://prove2.me/theorems/f5d09b9c-27cc-53ce-a0fd-f67074abc7b6
-- title:
--   Abelian Height Bounded Below
-- statement:
--   Definitions and structural lemmas for Abelian Height Bounded Below, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianHeightBoundedBelow.lean

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_28.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatValEqValAt
import Definitions.hex_c5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionHeightLowerBound
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroResidueField
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerOfInducedBundleGeneratedStatement
import Definitions.hex_61.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroLocusSectionPullbackExtendsStatement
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt
namespace GlobalTheory.AmpleHtLow
end GlobalTheory.AmpleHtLow
end


