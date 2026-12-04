-- Prove2me | solution 1 for GlobalTheory.ArchLineAct.coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:12:32.873046+00:00
-- url     : https://prove2.me/submissions/21372271-b1e3-4191-9620-ef6e470f123e

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_ea.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteWeightComplementaryArchimedeanSchwar
import Definitions.hex_70.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParameterWeilOperatorDerivative
import Theorems.hex_4a.hex_3e.Thm_GlobalTheory_ArchLineAct_archLift_archPart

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
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ArchLineAct
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ] {W : Type} [AddCommGroup W] [Module (AF F) W] {Bf : W → W → AF F}
namespace GlobalTheory.ArchLineAct
theorem _root_.solution (co : GlobalTheory.WeilM.Darboux Bf κ) {u : W} (hu : At (evI F) u) :
    co.e u = (archLift (archPart (co.e u).1), archLift (archPart (co.e u).2)) := by
  have h1 : At (evI F) (co.e u).1 := fun a ha => by
    rw [← Prod.smul_fst, ← map_smul, hu a ha, map_zero]; rfl
  have h2 : At (evI F) (co.e u).2 := fun a ha => by
    rw [← Prod.smul_snd, ← map_smul, hu a ha, map_zero]; rfl
  rw [archLift_archPart h1, archLift_archPart h2]
end GlobalTheory.ArchLineAct
