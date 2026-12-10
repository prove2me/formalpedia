-- Prove2me | Definitions.hex_e1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDetStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:13:21.356975+00:00
-- url     : https://prove2.me/theorems/e13bf3a4-ab19-58fc-bfeb-05a327133437
-- title:
--   Constant Norm Flat Section Eq Norm Div Norm Det Statement
-- statement:
--   Definitions and structural lemmas for Constant Norm Flat Section Eq Norm Div Norm Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantNormFlatSectionEqNormDivNormDetStatement.lean

import Mathlib
import Definitions.hex_b1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantNormFlatSectionEqNormDivNormDet
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.Frames NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical


