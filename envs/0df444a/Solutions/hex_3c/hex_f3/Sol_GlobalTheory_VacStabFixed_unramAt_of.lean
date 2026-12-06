-- Prove2me | solution 1 for GlobalTheory.VacStabFixed.unramAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:16.632847+00:00
-- url     : https://prove2.me/submissions/302268e1-4b8b-4db9-8ccd-7c4a797cdb44

import Mathlib
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnramifiedCharacter
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramifiedStatement
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_d1.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsDetAtUnram
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Theorems.hex_2c.hex_5b.Thm_GlobalTheory_VacStabFixed_supp_iff
import Theorems.hex_43.hex_09.Thm_GlobalTheory_SuppLocal_supp_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField
open MeasureTheory GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
open scoped TensorProduct
open GlobalTheory GlobalTheory.VacStabFixed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.VacStabFixed
theorem _root_.solution {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε)
    {χ : (AE D)ˣ →* Circle} (hχ : CharUnramAt D χ v) : UnramAt ε χ := by
  intro x hx h1 h2
  obtain ⟨a, b⟩ := (supp_iff hε _).1 hx
  refine hχ x ?_ (fun w hw => ?_) h1 h2
  · rwa [RingHom.map_sub, RingHom.map_one, sub_eq_zero] at a
  · have := b w hw
    rwa [RingHom.map_sub, RingHom.map_one, RingHom.map_sub, RingHom.map_one, sub_eq_zero] at this
end GlobalTheory.VacStabFixed
