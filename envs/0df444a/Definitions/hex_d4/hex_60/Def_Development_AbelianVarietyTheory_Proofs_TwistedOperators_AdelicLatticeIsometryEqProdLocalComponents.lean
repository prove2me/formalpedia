-- Prove2me | Definitions.hex_d4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLatticeIsometryEqProdLocalComponents
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLatticeIsometryEqProdLocalComponents
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T16:39:50.605566+00:00
-- url     : https://prove2.me/theorems/d460bbf6-5fc3-5a4c-af34-68a1459571d6
-- title:
--   Adelic Lattice Isometry Eq Prod Local Components
-- statement:
--   Definitions and structural lemmas for Adelic Lattice Isometry Eq Prod Local Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicLatticeIsometryEqProdLocalComponents.lean

import Mathlib
import Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_20.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometryStatement
import Definitions.hex_58.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLocalLatticeCompletionIffCommMemStatement
import Definitions.hex_bf.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartLocalToFiniteAdelicComponentSelfStatement
import Definitions.hex_92.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartLocalToFiniteAdelicComponentNeStatement
import Definitions.hex_55.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicUnitaryPointExtLocalComponentsStatement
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
namespace GlobalTheory.TwistPC
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Gen
end GlobalTheory.TwistPC


