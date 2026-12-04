-- Prove2me | solution 1 for GlobalTheory.BlockCap.lieD_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:28:08.697722+00:00
-- url     : https://prove2.me/submissions/ba8e4556-de58-4737-a393-58a60fdbed3f

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharac
import Theorems.hex_62.hex_a0.Thm_GlobalTheory_BlockCap_hasFDerivAt_iota
import Theorems.hex_a7.hex_e2.Thm_GlobalTheory_BlockCap_iota_one
import Theorems.hex_08.hex_72.Thm_Formalism_TwoAdicCyclotomicDecomposition_iota_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open scoped ContDiff Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.BlockCap
open Matrix
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {c N : ℕ} {n : Fin c → ℕ}
namespace GlobalTheory.BlockCap
theorem _root_.solution (e : (Σ j, Fin (n j)) ≃ Fin N) (m : Levi (Ad E) fun j => Fin (n j)) (i : Fin c)
    {φ : GA E N → ℂ} (hφ : φ ∈ Sm E N) (X : Lie E (n i)) (y : GA E (n i)) :
    lieD X (restr e m i φ) y = lieD (blockCLM e i X) φ (leviEmb (Ad E) e (Function.update m i y)) := by
  have ev : chart (restr e m i φ) y =ᶠ[𝓝 (oneL E (n i))]
      chart φ (leviEmb (Ad E) e (Function.update m i y)) ∘ iota e i :=
    Filter.eventually_of_mem (isOpen_invSet.mem_nhds isUnit_one) fun _ hx => chart_restr e m i φ y hx
  have hd : HasFDerivAt (chart φ (leviEmb (Ad E) e (Function.update m i y)) ∘ iota e i)
      ((fderiv ℝ (chart φ (leviEmb (Ad E) e (Function.update m i y))) (oneL E N)).comp (blockCLM e i))
      (oneL E (n i)) := by
    have h1 := (differentiableAt_chart hφ (leviEmb (Ad E) e (Function.update m i y))).hasFDerivAt
    rw [← iota_one e i] at h1
    rw [← iota_one (E := E) e i]
    exact h1.comp _ (hasFDerivAt_iota e i _)
  rw [lieD, ev.fderiv_eq, hd.fderiv]
  rfl
end GlobalTheory.BlockCap
