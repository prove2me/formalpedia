-- Prove2me | Definitions.hex_31.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductionIndependentOfSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightInductionIndependentOfSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:03:07.589479+00:00
-- url     : https://prove2.me/theorems/31747456-7285-5944-956e-10413e0bac7f
-- title:
--   Mixed Height Induction Independent Of Section
-- statement:
--   Definitions and structural lemmas for Mixed Height Induction Independent Of Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightInductionIndependentOfSection.lean

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_99.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonDenominatorRationalSectionsStatement
import Definitions.hex_d5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsNonvanishingFiniteSetStatement
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightTensorAdditiveStatement
import Definitions.hex_d0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveMixedHeightReciprocityTwoSectionsStatement
import Definitions.hex_9f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductiveArakelovFormulaRhsTensorAdditiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
namespace GlobalTheory.MixHt
end GlobalTheory.MixHt


