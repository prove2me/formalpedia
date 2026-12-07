-- Prove2me | Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T21:18:54.468463+00:00
-- url     : https://prove2.me/theorems/a4d1c349-db95-51b7-8067-a2206db39809
-- title:
--   Is Weil Datum Complex Conjugate Of Neg Hermitian Space
-- statement:
--   Definitions and structural lemmas for Is Weil Datum Complex Conjugate Of Neg Hermitian Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsWeilDatumComplexConjugateOfNegHermitianSpace.lean

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_9a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsWeilDatumConjNegHermitianSpaces
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
namespace GlobalTheory.ConjWeilBack
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger GlobalTheory.ChiGrid
variable {D : D7}
end GlobalTheory.ConjWeilBack


