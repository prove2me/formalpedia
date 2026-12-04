-- Prove2me | solution 1 for GlobalTheory.VacLoc.vacScal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:49.848861+00:00
-- url     : https://prove2.me/submissions/1b9ace9d-48a5-405a-ac3c-017098c86404

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserActionStatement
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_7b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilVacuumEqResidueCharDetSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
namespace GlobalTheory.VacLoc
theorem _root_.solution {S T : HSp D} {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)}
    {P : Finset (Pl D.host.E)} {cS cT : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} {g : GA D S} {h : GA D T}
    {χS χT : (AE D)ˣ →* Circle} {x y : (AE D)ˣ}
    (hx : ((χT x : Circle) : ℂ) =
      ∏ PP ∈ P, ((cT PP (Matrix.GeneralLinearGroup.det (redFn βS PP (finE S g))) : ℂˣ) : ℂ))
    (hy : ((χS y : Circle) : ℂ) =
      ∏ PP ∈ P, ((cS PP (Matrix.GeneralLinearGroup.det (redFn βT PP (finE T h))) : ℂˣ) : ℂ)) :
    vacScal βS βT P cS cT g h = (splitFacO χS χT x y : ℂ) := by
  rw [vacScal, Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← hx, ← hy, splitFacO, Circle.coe_mul, Circle.coe_inv]
end GlobalTheory.VacLoc
