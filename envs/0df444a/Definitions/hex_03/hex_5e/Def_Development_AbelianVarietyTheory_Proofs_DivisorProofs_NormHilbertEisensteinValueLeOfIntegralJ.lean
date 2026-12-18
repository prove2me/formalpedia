-- Prove2me | Definitions.hex_03.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHilbertEisensteinValueLeOfIntegralJ
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHilbertEisensteinValueLeOfIntegralJ
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:23.435227+00:00
-- url     : https://prove2.me/theorems/035ea9ab-85ea-5f3f-b174-925e136c12ac
-- title:
--   Norm Hilbert Eisenstein Value Le Of Integral J
-- statement:
--   Definitions and structural lemmas for Norm Hilbert Eisenstein Value Le Of Integral J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormHilbertEisensteinValueLeOfIntegralJ.lean

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_31.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzValueOfFamily
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFamilyWeierstrassTwistStatement
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideTer
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulMatSmulOneIff
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModularGroupRowVecAndConjRightActions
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
namespace GlobalTheory.HilbFam
end GlobalTheory.HilbFam


