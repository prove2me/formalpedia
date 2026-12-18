-- Prove2me | solution 1 for ReputationExit.proposition_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:53:43.24061+00:00
-- url     : https://prove2.me/submissions/ebe08369-c11a-47cb-b1c0-ba002d49d012
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_46.hex_11.Thm_ReputationExit_proposition_3_design
import Theorems.hex_a4.hex_96.Thm_ReputationExit_pooling_equilibrium
import Theorems.hex_c2.hex_97.Thm_ReputationExit_reveal_equilibrium
import Theorems.hex_6e.hex_ed.Thm_ReputationExit_nash_nonempty

set_option autoImplicit false

open ReputationExit Filter Set Topology in
theorem solution {n : ℕ} {A : Fin n → Type*} {Y : Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hUV : G.StandingUV) (hρ : ∀ a, ∀ c ∈ G.C, ∑ y, G.ρ a c y = 1)
    (hdom : ∀ a, {c ∈ G.C | ∀ d ∈ G.C, G.v a d ≤ G.v a c} = {0})
    (chat : G.toEnv.C)
    (hsep : closure (⋃ α ∈ G.toEnv.resp (PMF.pure G.toEnv.zero), (profileMeasure α).support) ∩
      closure (⋃ α ∈ G.toEnv.resp (PMF.pure chat), (profileMeasure α).support) = ∅)
    (hpos : 0 < sInf ((fun α => StageGame.expect α (fun a => G.v a chat)) ''
      G.toEnv.resp (PMF.pure chat))) :
    ∀ M ε : ℝ, 0 < M → 0 < ε →
      ∃ ξ : ℝ, 0 < ξ ∧ ∃ f' : (∀ i, A i) → ℝ → ℝ, ∃ cstar : G.toEnv.C,
        let G' : StageGame n A Y := { G with f := f' }
        G'.StandingF ξ ∧ G'.Assumption1 ∧
        G'.toEnv.IsLowerStackelbergAction 1 cstar ∧ G'.toEnv.StrictIC 1 cstar ∧
        -- (1) \bar U ≥ V_* ≥ M
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧
          G'.toEnv.lowerStackelberg 1 ≤ G'.toEnv.upperSeq cstar 1 p) ∧
        M ≤ G'.toEnv.lowerStackelberg 1 ∧
        -- (2) limsup_{μ₀(ω_R) → 1} \underline U ≤ ε
        ∀ ε' > ε, ∀ᶠ p in 𝓝[<] (1 : ℝ),
          (G'.toEnv.seqPayoffs cstar 1 p).Nonempty ∧ G'.toEnv.lowerSeq cstar 1 p < ε' := by
  intro M ε hM hε
  have hne : (G.toEnv.resp (PMF.pure chat)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.image_empty, Real.sInf_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨α0, -⟩ := hne
  haveI : ∀ i, Nonempty (A i) := fun i => MeasureTheory.ProbabilityMeasure.nonempty (α0 i)
  obtain ⟨ξ, hξ, f', cstar, hK⟩ := proposition_3_design G hUV hρ hdom chat hsep hpos M ε hM hε
  refine ⟨ξ, hξ, f', cstar, ?_⟩
  intro G'
  obtain ⟨hF, hA1', hcs, hIC, hMV, hlow⟩ := hK
  have hG' : G'.Standing := ⟨hUV, hρ, ξ, hF⟩
  refine ⟨hF, hA1', hcs, hIC, fun p hp => pooling_equilibrium G' hG' hA1' cstar hcs hIC p hp,
    hMV, ?_⟩
  intro ε' hε'
  have h1 := hlow ε' hε'
  have htend : Tendsto (fun p : ℝ => 1 - p) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun p : ℝ => 1 - p) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [Set.mem_Iio] at hp
      simp only [Set.mem_Ioi]; linarith
  have h2 := htend.eventually h1
  have h3 : ∀ᶠ p in 𝓝[<] (1 : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  filter_upwards [h2, h3] with p hp2 hp3
  obtain ⟨α, hα⟩ := nash_nonempty G' hUV.2.1 hUV.2.2.1 (G'.toEnv.binary (1 - p) cstar)
  have := reveal_equilibrium G' hG' hA1' cstar hcs hIC p hp3 α hα
  exact ⟨this.1, lt_of_le_of_lt this.2 (hp2 α hα)⟩
