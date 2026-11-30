-- Prove2me | solution 1 for GlobalTheory.NModHigh.smul_mem_MMHigh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:30:21.869312+00:00
-- url     : https://prove2.me/submissions/ac2db6f2-517c-4746-9fb9-8b592caf5b7e

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_a7.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilRingModHighDegreePropertyStatement
import Definitions.hex_47.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegree
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NModHigh
open PowerSeries GlobalTheory.BK GlobalTheory.IndefiniteRowSideFullHecke.ImageStableDegreeBounds Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero a]
namespace GlobalTheory.NModHigh
theorem _root_.solution (P : PhiMod O K l e a ι) {f : ZMod a → K⟦X⟧}
    (hf : ∀ τ, f τ ∈ S O K e ∧ (X : K⟦X⟧) ^ (l * e) ∣ f τ) {m : Vec K a ι} (hm : m ∈ P.MM) :
    f • m ∈ MMHigh P := by
  have h1 : f • m = ∑ τ, (⟨f τ, (hf τ).1⟩ : S O K e) •
      ((Pi.single τ (1 : K⟦X⟧) : ZMod a → K⟦X⟧) • m) := by
    funext τ' i
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single τ']
    · simp [Subalgebra.smul_def]
    · intro b _ hb
      simp [Subalgebra.smul_def, Pi.single_apply, Ne.symm hb]
    · simp
  rw [h1]
  change _ ∈ SHigh O K l e • P.MM
  refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem_smul (mem_SHigh.2 (hf τ).2) ?_
  exact P.smul_tot_mem_ext (fun τ' => by
    rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]) hm
end GlobalTheory.NModHigh
