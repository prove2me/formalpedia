-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.exists_idem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:58:26.479687+00:00
-- url     : https://prove2.me/submissions/a7fc83e9-96bb-4e4a-89b8-161f36698c62

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_33.hex_0f.Thm_GlobalTheory_ParahoricLift_finSw_div_int
import Theorems.hex_01.hex_24.Thm_GlobalTheory_ParahoricLift_succ_mul_succ_sub_one_div_succ
import Theorems.hex_77.hex_27.Thm_GlobalTheory_ParahoricLift_res_eq_one
import Theorems.hex_a9.hex_15.Thm_GlobalTheory_ParahoricLift_finSw_div_not_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit Formalism.L2.NTheta
variable {D : D7}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution {P : Pl D.host.E} {e : Formalism.L2.Theta.AE D} (he : IsIdemAt e P) :
    ∃ p : Formalism.L2.Herm.intAf D.host.F D.host.E, (p : Lev.EAf D) = finSw D e ∧ p * p = p ∧ resS D.host.F P p = 1 := by
  obtain ⟨u, hu⟩ := finSw_div_int he (d := 1) ((Ideal.ne_top_iff_one _).1 P.isPrime.ne_top)
  obtain ⟨p, hp⟩ : ∃ p : Formalism.L2.Herm.intAf D.host.F D.host.E, (p : Lev.EAf D) = finSw D e :=
    ⟨u * oToS D.host.F D.host.E 1, hu⟩
  have hpp : p * p = p := Subtype.ext (by
    show (p : Lev.EAf D) * p = p
    rw [hp, ← RingHom.map_mul, he.1.1])
  refine ⟨p, hp, hpp, res_eq_one P p hpp fun x hx hx0 s hs => finSw_div_not_int he hx hx0 ?_⟩
  have hx' : (x : D.host.E) ≠ 0 := fun h => hx0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  have e0 : (s : Lev.EAf D) * (oToS D.host.F D.host.E x : Formalism.L2.Herm.intAf D.host.F D.host.E) = p :=
    congrArg Subtype.val hs
  have e3 : ((oToS D.host.F D.host.E x : Formalism.L2.Herm.intAf D.host.F D.host.E) : Lev.EAf D) =
    finSw D (incA D (x : D.host.E)) := rfl
  rw [e3, hp] at e0
  have e2 := succ_mul_succ_sub_one_div_succ (finSw D) (incA D) (x := (x : D.host.E)) hx' (e := e) (s := (s : Lev.EAf D)) e0
  rw [e2]
  exact s.2
end GlobalTheory.ParahoricLift
