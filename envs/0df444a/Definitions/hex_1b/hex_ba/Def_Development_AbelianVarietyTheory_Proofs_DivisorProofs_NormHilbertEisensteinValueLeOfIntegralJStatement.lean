-- Prove2me | Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHilbertEisensteinValueLeOfIntegralJStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHilbertEisensteinValueLeOfIntegralJStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:36.661515+00:00
-- url     : https://prove2.me/theorems/1bbac5a4-a688-5898-a77b-ced0e572f3c2
-- title:
--   Norm Hilbert Eisenstein Value Le Of Integral JStatement
-- statement:
--   Definitions and structural lemmas for Norm Hilbert Eisenstein Value Le Of Integral JStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormHilbertEisensteinValueLeOfIntegralJStatement.lean

import Mathlib
import Definitions.hex_03.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHilbertEisensteinValueLeOfIntegralJ
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open GlobalTheory.WpFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT)
open ModularForm (E₄ E₆)


