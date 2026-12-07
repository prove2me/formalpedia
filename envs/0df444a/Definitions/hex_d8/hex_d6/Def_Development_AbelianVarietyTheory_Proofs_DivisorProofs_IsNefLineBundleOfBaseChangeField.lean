-- Prove2me | Definitions.hex_d8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleOfBaseChangeField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefLineBundleOfBaseChangeField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:39:39.433995+00:00
-- url     : https://prove2.me/theorems/d8d623c2-c085-5d16-ae9a-150ba83aceda
-- title:
--   Is Nef Line Bundle Of Base Change Field
-- statement:
--   Definitions and structural lemmas for Is Nef Line Bundle Of Base Change Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNefLineBundleOfBaseChangeField.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_b5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimFieldBaseChangeLe
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeNonnegOfCurveDegreeNonnegOverZmod
import Definitions.hex_9f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNonzeroLocusFormMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.NefFieldDescent
end GlobalTheory.NefFieldDescent


