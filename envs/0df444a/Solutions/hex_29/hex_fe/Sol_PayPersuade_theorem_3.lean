-- Prove2me | solution 1 for PayPersuade.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:53:26.457276+00:00
-- url     : https://prove2.me/submissions/7ebfe455-6e5e-4e6d-9ac7-b1192cdcfdd9

import Definitions.hex_36.hex_fe.Def_PayPersuade_PPA_SQ
import Definitions.hex_b0.hex_a1.Def_PayPersuade_PPA_PBFI
import Definitions.hex_95.hex_3c.Def_PayPersuade_PPA_PBGB
import Definitions.hex_6c.hex_9a.Def_PayPersuade_PPA_EX1
import Definitions.hex_da.hex_90.Def_PayPersuade_PPA_EX2
import Definitions.hex_e8.hex_bd.Def_PayPersuade_PPA_EX3
import Definitions.hex_4d.hex_a8.Def_PayPersuade_PPA_T1aux
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
namespace PayPersuade
namespace PPA
theorem theorem_2_core {Θ A S : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    (E : Env Θ A S) (μ₀ : Belief Θ) (hexists : ∃ σ : Contract E μ₀, Optimal σ) :
    ∃ σ : Contract E μ₀, Optimal σ ∧ TransfersLastResort σ := by
  obtain ⟨σ, -, hob, hmax⟩ := hexists
  set D : (n : ℕ) → Hist Θ A S n → ℝ := fun n h => E.noInfoValue (E.priorAt μ₀ n h) with hD
  have hDm : ∀ n, Measurable (D n) := fun n =>
    (measurable_noInfoValue E).comp (E.measurable_priorAt μ₀ n)
  have hDb : ∃ B, ∀ n h, |D n h| ≤ B := ⟨supNorm E.u, fun n h => abs_noInfoValue_le E _⟩
  have hDloc : ∀ n (h h' : Hist Θ A S n) (r : Rec Θ A S),
      D (n + 1) (h.append r) = D (n + 1) (h'.append r) := by
    intro n h h' r
    simp only [hD, priorAt_append]
  have hDact : ∀ n (h : Hist Θ A S n) (μ : Belief Θ) (a b b' : A) (s : S) (ω : unitInterval),
      D (n + 1) (h.append (μ, a, b, s, ω)) = D (n + 1) (h.append (μ, a, b', s, ω)) := by
    intro n h μ a b b' s ω
    simp only [hD]
    rw [priorAt_append, priorAt_append]
    rfl
  have hic : IntIC σ (E.noInfoPenal μ₀) D :=
    intIC_of_obedient σ _ D hDm hDb hDact (penalAttain_noInfo E μ₀) hob
  obtain ⟨P, hP⟩ := exists_PB_FI E μ₀ σ
  obtain ⟨σ', hob', hval, hlr, -⟩ :=
    squeeze σ (E.noInfoPenal μ₀) D hDm hDb hDloc (penalBound_noInfo E μ₀) P hic
  refine ⟨σ', ⟨trivial, hob', fun c' _ hc' => ?_⟩, ?_⟩
  · rw [hval]; exact hmax c' trivial hc'
  · intro τ ς hτς
    filter_upwards [hlr τ ς hτς] with x hx hpos
    have := hx hpos
    rwa [hP] at this
end PPA
end PayPersuade
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter Set
namespace PayPersuade
namespace PPA
variable {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
theorem theorem_1_core (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) :
    ∃ σ : Contract E μ₀, Optimal σ ∧ TransfersLastResort σ := by
  apply theorem_2_core E μ₀
  obtain ⟨sol⟩ := exists_FESol E μ₀ hiid (BPset μ₀) (bpset_BP μ₀) (bpset_closed μ₀) (rhoFI μ₀)
    (bpset_poset μ₀) (diracPM μ₀) (dirac_leastInformative E μ₀)
  obtain ⟨c, π, -, hob, hval, -⟩ := policy_contract E μ₀ hiid (BPset μ₀) (bpset_BP μ₀) (bpset_closed μ₀) (rhoFI μ₀)
    (bpset_poset μ₀) (diracPM μ₀) (dirac_leastInformative E μ₀) sol
  rw [constPenal_dirac E μ₀ hiid] at hob hval
  refine ⟨c, trivial, hob, fun c' _ hc' => ?_⟩
  rw [hval]
  have := upper_bound E μ₀ hiid (BPset μ₀) (bpset_BP μ₀) (rhoFI μ₀)
    (bpset_poset μ₀) (diracPM μ₀) (dirac_leastInformative E μ₀) sol c'
    (usesOnly_bpset E μ₀ hiid c') (by rw [constPenal_dirac E μ₀ hiid]; exact hc')
  rwa [constPenal_dirac E μ₀ hiid] at this
theorem theorem_3_core (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (hclosed : WeakStarClosed Sx)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow) :
    ∃ σ : Contract E μ₀, OptimalAmong (UsesOnly Sx) (constPenal ρlow) σ ∧
      TransfersImplyMaximal σ (constPenal ρlow) ρbar := by
  obtain ⟨sol⟩ := exists_FESol E μ₀ hiid Sx hBP hclosed ρbar hbar ρlow hlow
  obtain ⟨c, π, hcS, hob, hval, hπm, hπ⟩ := policy_contract E μ₀ hiid Sx hBP hclosed ρbar hbar ρlow hlow sol
  set D : (n : ℕ) → Hist Θ A Unit n → ℝ := fun _ _ => E.noTransferValue (ρlow : Measure _)
    with hD
  have hDm : ∀ n, Measurable (D n) := fun n => measurable_const
  have hDb : ∃ B, ∀ n h, |D n h| ≤ B := ⟨supNorm E.u, fun n h => abs_noTransferValue_le E _⟩
  have hic : IntIC c (constPenal ρlow) D :=
    intIC_of_obedient c _ D hDm hDb (fun _ _ _ _ _ _ _ _ => rfl)
      (penalAttain_const E μ₀ hiid ρlow) hob
  obtain ⟨P, hP⟩ := exists_PB_GB E μ₀ hiid Sx hBP ρbar hbar.1 ρlow hlow c π hπm hπ
  obtain ⟨σ', hob', hval', hlr, hexp⟩ :=
    squeeze c (constPenal ρlow) D hDm hDb (fun _ _ _ _ => rfl) (penalBound_const E μ₀ hiid ρlow)
      P hic
  refine ⟨σ', ⟨?_, hob', fun c' hc'S hc' => ?_⟩, ?_⟩
  · intro n h
    rcases hexp n h with ⟨g, hg⟩ | hg
    · obtain ⟨ρ, hρ, hρe⟩ := hcS n g
      exact ⟨ρ, hρ, hρe.trans hg.symm⟩
    · rw [hP] at hg
      exact ⟨ρbar, hbar.1, hg.symm⟩
  · rw [hval', hval]
    exact upper_bound E μ₀ hiid Sx hBP ρbar hbar ρlow hlow sol c' hc'S hc'
  · intro τ ς hτς
    filter_upwards [hlr τ ς hτς] with x hx hpos
    have := hx hpos
    rwa [hP] at this
end PPA
end PayPersuade
open MeasureTheory ProbabilityTheory PayPersuade
theorem solution {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀)
    (Sx : Set (ProbabilityMeasure (Belief Θ)))
    (hBP : ∀ ρ ∈ Sx, IsBayesPlausible (ρ : Measure (Belief Θ)) μ₀)
    (hclosed : WeakStarClosed Sx) (hfc : Sx.Finite ∨ ConvexExperiments Sx)
    (ρbar : ProbabilityMeasure (Belief Θ)) (hbar : IsBoundedPosetWith Sx ρbar)
    (ρlow : ProbabilityMeasure (Belief Θ)) (hlow : IsLeastInformative E Sx ρlow) :
    ∃ σ : Contract E μ₀, OptimalAmong (UsesOnly Sx) (constPenal ρlow) σ ∧
      TransfersImplyMaximal σ (constPenal ρlow) ρbar :=
  PayPersuade.PPA.theorem_3_core E μ₀ hiid Sx hBP hclosed ρbar hbar ρlow hlow
