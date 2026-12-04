-- Prove2me | Definitions.hex_fa.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometriesInnerAutAdelicFrameIsometry
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalIsometriesInnerAutAdelicFrameIsometry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T17:47:57.07996+00:00
-- url     : https://prove2.me/theorems/fa512cd2-6415-5930-91c1-017f3377c6a9
-- title:
--   Exists Local Isometries Inner Aut Adelic Frame Isometry
-- statement:
--   Definitions and structural lemmas for Exists Local Isometries Inner Aut Adelic Frame Isometry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalIsometriesInnerAutAdelicFrameIsometry.lean

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_4e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicIdentification
import Definitions.hex_d3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBaseFrameSelfDualHermitianFrameLatticeStatement
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicIsometryConjDifferByInnerAutomorphismStatement
import Definitions.hex_82.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicLatticeIsometryEqProdLocalComponentsStatement
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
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
namespace GlobalTheory.FinIsoLocal
end GlobalTheory.FinIsoLocal


