-- Prove2me | solution 1 for GlobalTheory.LocMod.Place.isChar_ofSplitPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:29:20.220064+00:00
-- url     : https://prove2.me/submissions/5f8c9cd8-6a85-422d-ace9-a0d2621c8f51

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContrFactor
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_9b.hex_39.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ReflectionBoostMatrixConjTransposeMulSelf
import Definitions.hex_f3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearOfBilinearSchwartzBruhatProduct
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
namespace GlobalTheory.LocMod
namespace Place
theorem _root_.solution (q : GlobalTheory.FinPl.SplitPt D k) {ψ : AddChar (AF D.host.F) ℂ} {χ ψk : AddChar k Circle}
    (hχ : q.IsChar ψ χ) : (Place.ofSplitPt q).IsChar ψ ψk ↔ ∀ x, ψk x = χ ((Place.ofSplitPt q).xi * x) := by
  have key : ∀ x, q.sec ((Place.ofSplitPt q).xi * x) = incA D D.host.xi0 * q.sec x := fun x => by
    change q.sec (q.pr (incA D D.host.xi0) * x) = _
    have h1 : q.e * q.sec x = q.sec x := by rw [← q.sec_pr, q.pr_sec]
    conv_lhs => rw [← q.pr_sec x, ← RingHom.map_mul, q.sec_pr, mul_left_comm, h1]
  refine forall_congr' fun x => ?_
  rw [Circle.ext_iff, hχ, key]
  rfl
end Place
end GlobalTheory.LocMod
