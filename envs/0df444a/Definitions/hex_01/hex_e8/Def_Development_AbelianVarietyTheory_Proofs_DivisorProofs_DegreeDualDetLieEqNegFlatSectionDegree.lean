-- Prove2me | Definitions.hex_01.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDualDetLieEqNegFlatSectionDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDualDetLieEqNegFlatSectionDegree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T16:48:01.485476+00:00
-- url     : https://prove2.me/theorems/01e82e6e-6e57-5e15-9c23-53229581e141
-- title:
--   Degree Dual Det Lie Eq Neg Flat Section Degree
-- statement:
--   Definitions and structural lemmas for Degree Dual Det Lie Eq Neg Flat Section Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeDualDetLieEqNegFlatSectionDegree.lean

import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_ea.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatSectionValueEqMulDetInvStatement
import Definitions.hex_49.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionValuationAtFinitePlaceEqSubDetStatement
import Definitions.hex_e1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
namespace GlobalTheory.DefPt
end GlobalTheory.DefPt
end


