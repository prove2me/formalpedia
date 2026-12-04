-- Prove2me | solution 1 for PositivityTheory.ThKEst.CuspR.moderate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:15:56.034266+00:00
-- url     : https://prove2.me/submissions/feabdc18-a001-4eec-bbf6-a9757a2b73ba

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Theorems.hex_05.hex_a3.Thm_PositivityTheory_ThKEst_CuspR_level
import Theorems.hex_a5.hex_b3.Thm_PositivityTheory_ThKEst_CuspR_line_ofG
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
open PositivityTheory.ThKEst.CuspR
open LatticeQuotientMeasure
namespace PositivityTheory.ThKEst.CuspR
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (f : GAd σ J → ℂ)
    (h1 : ∀ γ ∈ ratPts σ J, ∀ g, f (γ * g) = f g)
    (h2 : ∃ (k : ℕ) (S : Set (GAd σ J → ℂ)), f ∈ S ∧ ∀ f₁ ∈ S, Continuous f₁ ∧
      (∃ C : ℝ, ∀ g, ‖f₁ g‖ ≤ C * (height σ J g : ℝ) ^ k) ∧
      ∀ γ ∈ linesG σ J, ∃ f₂ ∈ S, ∀ g, HasDerivAt (fun t : ℝ => f₁ (g * γ (Multiplicative.ofAdd t))) (f₂ g) 0)
    (h3 : ∀ (k : ℕ) (γ : Fin k → (Multiplicative ℝ →* GAd σ J)), (∀ i, γ i ∈ linesG σ J) → ∀ g,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun t : Fin k → ℝ => f (g * (List.ofFn fun i => γ i (Multiplicative.ofAdd (t i))).prod))
    (h4 : ∃ U ∈ 𝓝 (1 : GAd σ J), ∀ u ∈ U, (∀ w, (matHom _ σ J u).1.map (piInf (τ w)) = 1) → ∀ g, f (g * u) = f g) :
    IsSmoothModerate σ J f := by
  obtain ⟨k, S, hf, hSS⟩ := h2
  obtain ⟨U, hU, hU'⟩ := h4
  refine ⟨h1, level τ hU hU', (hSS f hf).1, fun k γ hγ g => ?_, k, fun l hl => ?_⟩
  · choose δ hδ e using fun i => line_ofG h (hγ i)
    obtain rfl : γ = fun i t => δ i (Multiplicative.ofAdd t) := funext e
    exact h3 k δ hδ g
  · have : l.foldr lineDer f ∈ S := by
      induction l with
      | nil => exact hf
      | cons γ l ih =>
        obtain ⟨δ, hδ, e⟩ := line_ofG h (hl γ List.mem_cons_self)
        obtain ⟨f₂, a1, a2⟩ := (hSS _ (ih fun β hβ => hl β (List.mem_cons_of_mem _ hβ))).2.2 δ hδ
        have e2 : lineDer γ (l.foldr lineDer f) = f₂ := funext fun g => by
          rw [e]
          exact (a2 g).deriv
        rw [List.foldr_cons, e2]
        exact a1
    exact (hSS _ this).2.1
end PositivityTheory.ThKEst.CuspR
