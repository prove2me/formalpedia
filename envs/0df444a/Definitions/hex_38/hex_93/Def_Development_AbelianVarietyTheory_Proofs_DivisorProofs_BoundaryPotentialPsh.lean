-- Prove2me | Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:00.141508+00:00
-- url     : https://prove2.me/theorems/38938e08-22f7-401b-81f7-5f253d0e3053
-- title:
--   Boundary Potential Psh
-- statement:
--   Definitions and structural lemmas for Boundary Potential Psh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialPsh.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt Filter Topology
open scoped ENNReal ContDiff
namespace GlobalTheory.PoincareLevi
noncomputable section
end
end GlobalTheory.PoincareLevi


