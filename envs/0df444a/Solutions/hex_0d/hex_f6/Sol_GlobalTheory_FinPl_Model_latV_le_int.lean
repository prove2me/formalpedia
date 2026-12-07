-- Prove2me | solution 1 for GlobalTheory.FinPl.Model.latV_le_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:10:25.918886+00:00
-- url     : https://prove2.me/submissions/492f676b-e1d3-4456-a6c6-1095eba67966

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_35.hex_87.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsInertPlOfInertOff
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt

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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Model
open GlobalTheory.AdelicU GlobalTheory.AdelicU.Supp
variable {D : D7}
attribute [local instance] GlobalTheory.FinPl.Model.relAt
attribute [local instance] GlobalTheory.FinPl.Model.locAt
namespace GlobalTheory.FinPl.Model
theorem _root_.solution (S : HSp D) (L : Lat S) (hL : ∀ x ∈ L, ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = x i) (v : Pl D) :
    latV S L (· = v) ≤ AddSubgroup.pi Set.univ fun _ => intGrp D v := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨α, hα, h0, a, rfl, x, hx, rfl⟩ i -
  obtain ⟨b, hb⟩ := hL x hx i
  refine ⟨Submodule.mem_inf.2 ⟨TensorProduct.zero_tmul _ _, (Submodule.mem_iInf _).2 fun u => ?_⟩,
    AddSubgroup.subset_closure ⟨α, hα, b, by rw [hb, ← one_mul (x i)]; rfl⟩⟩
  change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV D.host.F u.1 α ⊗ₜ[D.host.F] _ = 0
  rw [h0 _ u.2, TensorProduct.zero_tmul]
end GlobalTheory.FinPl.Model
