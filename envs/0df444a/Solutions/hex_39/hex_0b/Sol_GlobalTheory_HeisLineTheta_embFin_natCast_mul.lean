-- Prove2me | solution 1 for GlobalTheory.HeisLineTheta.embFin_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:43:11.259944+00:00
-- url     : https://prove2.me/submissions/d8ef617e-42a0-4da3-a264-f142348edb1a

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_1a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtThetaSumHeisenbergLine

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
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm GlobalTheory.SquareAgree
noncomputable section
open GlobalTheory GlobalTheory.HeisLineTheta
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeisLineTheta
theorem _root_.solution (n : ℕ) (a : FiniteAdeleRing (𝓞 F) F) :
    embFin ((n : FiniteAdeleRing (𝓞 F) F) * a) = n • embFin a := by
  show ((0, (n : FiniteAdeleRing (𝓞 F) F) * a) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) =
    ((n • (0 : InfiniteAdeleRing F), n • a) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F)
  rw [smul_zero, nsmul_eq_mul]
end GlobalTheory.HeisLineTheta
