-- Prove2me | Definitions.hex_2b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeGenericPointEqFinrankQuotients
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeGenericPointEqFinrankQuotients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:15:31.503769+00:00
-- url     : https://prove2.me/theorems/2b5447c2-5965-5eaf-bbda-08daca2889ef
-- title:
--   Residue Degree Generic Point Eq Finrank Quotients
-- statement:
--   Definitions and structural lemmas for Residue Degree Generic Point Eq Finrank Quotients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeGenericPointEqFinrankQuotients.lean

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
noncomputable section
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace
namespace GlobalTheory.GenericResidueDegree
end GlobalTheory.GenericResidueDegree


