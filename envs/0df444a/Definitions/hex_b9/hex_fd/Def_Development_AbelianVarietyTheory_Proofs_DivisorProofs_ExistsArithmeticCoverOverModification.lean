-- Prove2me | Definitions.hex_b9.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticCoverOverModification
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArithmeticCoverOverModification
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:35:36.097845+00:00
-- url     : https://prove2.me/theorems/b9fd5ab7-262e-508d-9f1d-4a25ff36e438
-- title:
--   Exists Arithmetic Cover Over Modification
-- statement:
--   Definitions and structural lemmas for Exists Arithmetic Cover Over Modification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsArithmeticCoverOverModification.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_c8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProductOfEach
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbient
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointClosureDimLeAndResidueDegreeNeZeroIff
import Definitions.hex_9b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreimagePositiveResidueDegree
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CoverLift
open Limits GlobalTheory.MixHt
end GlobalTheory.CoverLift


