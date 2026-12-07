-- Prove2me | Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadFormStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:05:09.491646+00:00
-- url     : https://prove2.me/theorems/2782ce32-48b1-507e-872d-e086c574aea3
-- title:
--   Linear Section Finite In Open Off Bad Form Statement
-- statement:
--   Definitions and structural lemmas for Linear Section Finite In Open Off Bad Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSectionFiniteInOpenOffBadFormStatement.lean

import Mathlib
import Definitions.hex_3e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionFiniteInOpenOffBadForm
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort


