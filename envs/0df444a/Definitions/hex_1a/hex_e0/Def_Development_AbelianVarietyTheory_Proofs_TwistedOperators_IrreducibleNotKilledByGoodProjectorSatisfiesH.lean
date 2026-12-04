-- Prove2me | Definitions.hex_1a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleNotKilledByGoodProjectorSatisfiesH
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleNotKilledByGoodProjectorSatisfiesH
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:16:14.054558+00:00
-- url     : https://prove2.me/theorems/1ae0f4ce-8620-55a1-b656-c3b82233d704
-- title:
--   Irreducible Not Killed By Good Projector Satisfies H
-- statement:
--   Definitions and structural lemmas for Irreducible Not Killed By Good Projector Satisfies H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IrreducibleNotKilledByGoodProjectorSatisfiesH.lean

import Mathlib
import Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_d4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonotoneTwoBlockIndicator
import Definitions.hex_15.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEqMapDomain
import Definitions.hex_73.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTameCharactersSeriesIdempotentsTameLabelleStatement
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_8b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapRangeAdjointLeBlockSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory.LiftRows
noncomputable section
namespace GlobalTheory.GoodProjHypH
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
end GlobalTheory.GoodProjHypH


