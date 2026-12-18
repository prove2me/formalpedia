-- Prove2me | solution 1 for MoriSovereignty.claim_2_thm_4_half_event
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:15:20.977435+00:00
-- url     : https://prove2.me/submissions/fb3ceac5-be06-4601-81a0-a3d67b1e2119

import Mathlib
import Definitions.hex_34.hex_f1.Def_MoriSovereignty_Sovereignty
import Definitions.hex_67.hex_11.Def_MoriSovereignty_Savage
import Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes

namespace MoriSovereignty
namespace Savage

open MeasureTheory

theorem measurable_projOthers {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (i : ι) :
    Measurable (projOthers (X := X) i) :=
  measurable_pi_lambda _ fun j => measurable_pi_apply j.1

theorem integral_piecewise_const {S : Type*} [MeasurableSpace S] (μ : Measure S)
    [IsFiniteMeasure μ] {F : Set S} [DecidablePred (· ∈ F)] (hF : MeasurableSet F) (c d : ℝ) :
    ∫ s, F.piecewise (fun _ => c) (fun _ => d) s ∂μ = μ.real F * c + μ.real Fᶜ * d := by
  rw [integral_piecewise hF (integrableOn_const) (integrableOn_const), setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul]

theorem agreed_univ {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) : AgreedEvent π Set.univ :=
  ⟨MeasurableSet.univ, fun i j => by rw [measure_univ, measure_univ]⟩

theorem agreed_empty {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S) :
    AgreedEvent π ∅ :=
  ⟨MeasurableSet.empty, fun i j => by simp⟩

theorem agreed_compl {S : Type*} [MeasurableSpace S] {ι : Type*} (π : ι → Measure S)
    (hπ : ∀ i, IsProbabilityMeasure (π i)) {F : Set S} (hF : AgreedEvent π F) :
    AgreedEvent π Fᶜ :=
  ⟨hF.1.compl, fun i j => by rw [prob_compl_eq_one_sub hF.1, prob_compl_eq_one_sub hF.1, hF.2 i j]⟩

theorem isLotteryAct_const {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    (a : ∀ j, X j) : IsLotteryAct π (fun _ : S => a) := by
  refine ⟨measurable_const, fun A _ => ?_⟩
  classical
  by_cases ha : a ∈ A
  · simp only [Set.preimage_const, ha, if_true]; exact agreed_univ π hπ
  · simp only [Set.preimage_const, ha, if_false]; exact agreed_empty π

theorem isLotteryAct_piecewise {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (π : ι → Measure S) (hπ : ∀ i, IsProbabilityMeasure (π i))
    {F : Set S} [DecidablePred (· ∈ F)] (hF : AgreedEvent π F) (a b : ∀ j, X j) :
    IsLotteryAct π (F.piecewise (fun _ => a) (fun _ => b)) := by
  refine ⟨Measurable.piecewise hF.1 measurable_const measurable_const, fun A _ => ?_⟩
  classical
  rw [Set.piecewise_preimage]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
    simp only [Set.preimage_const, ha, hb, if_true, if_false, Set.ite_univ, Set.ite_empty,
      Set.ite_same]
  · exact agreed_univ π hπ
  · simpa [Set.ite] using hF
  · simpa [Set.ite, Set.compl_eq_univ_diff] using agreed_compl π hπ hF
  · exact agreed_empty π

theorem seu_const_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) (a b : ∀ j, X j) :
    r (fun _ => a) (fun _ => b) ↔ u b ≤ u a := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ measurable_const measurable_const]
  simp

theorem seu_piecewise_iff {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {r : ActPref S X} {u : (∀ j, X j) → ℝ} {π : Measure S}
    (h : IsSEU r u π) {F G : Set S} [DecidablePred (· ∈ F)] [DecidablePred (· ∈ G)]
    (hF : MeasurableSet F) (hG : MeasurableSet G) (a b c d : ∀ j, X j) :
    r (F.piecewise (fun _ => a) (fun _ => b)) (G.piecewise (fun _ => c) (fun _ => d)) ↔
      π.real G * u c + π.real Gᶜ * u d ≤ π.real F * u a + π.real Fᶜ * u b := by
  haveI := h.1
  rw [h.2.2.2.2.2 _ _ (Measurable.piecewise hF measurable_const measurable_const)
    (Measurable.piecewise hG measurable_const measurable_const)]
  have e : ∀ (H : Set S) [DecidablePred (· ∈ H)], MeasurableSet H → ∀ p q : ∀ j, X j,
      ∫ s, u (H.piecewise (fun _ => p) (fun _ => q) s) ∂π = π.real H * u p + π.real Hᶜ * u q := by
    intro H _ hH p q
    rw [← integral_piecewise_const π hH (u p) (u q)]
    congr 1
    funext s
    by_cases hs : s ∈ H <;> simp [Set.piecewise, hs]
  rw [e F hF, e G hG]

theorem map_map_projOthers {S : Type*} [MeasurableSpace S] {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure S) (i : ι) {f : S → ∀ j, X j} (hf : Measurable f) :
    (μ.map f).map (projOthers i) = μ.map (fun s => projOthers i (f s)) :=
  Measure.map_map (measurable_projOthers i) hf

end Savage
end MoriSovereignty

open MoriSovereignty MoriSovereignty.Savage MeasureTheory

theorem solution {S : Type*} [MeasurableSpace S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Nontrivial (X i)]
    (r0 : ActPref S X) (u0 : (∀ j, X j) → ℝ) (π0 : Measure S) (h0 : IsSEU r0 u0 π0)
    (r : ι → ActPref S X) (u : ι → (∀ j, X j) → ℝ) (π : ι → Measure S)
    (hr : ∀ i, IsSEU (r i) (u i) (π i))
    (hMI : ∀ i, MutualIndepActs (r i) (π i) i) (hMSI : MinimalSelfInterest r)
    (hRS : RestrictedSovereign r0 r π) (z0 : ℝ)
    (hz : (z0, fun _ : ι => (1 / 2 : ℝ)) ∈ rangeZhat π0 π) :
    z0 = 1 / 2 := by
  classical
  have hP : ∀ i, IsProbabilityMeasure (π i) := fun i => (hr i).1
  haveI := h0.1
  obtain ⟨i, xi, yi, xo, hab, hba⟩ := hMSI
  set a := joinAt i xi xo
  set b := joinAt i yi xo
  have hpa : projOthers i a = xo := by
    funext j; simp [a, projOthers, joinAt, j.2]
  have hpb : projOthers i b = xo := by
    funext j; simp [b, projOthers, joinAt, j.2]
  -- society strictly prefers `a` to `b`
  have hconst : ∀ f g : S → ∀ j, X j, f = (fun _ => a) ∨ f = (fun _ => b) →
      g = (fun _ => a) ∨ g = (fun _ => b) →
      ((π i).map f).map (projOthers i) = ((π i).map g).map (projOthers i) := by
    intro f g hf hg
    rw [map_map_projOthers _ _ (by rcases hf with rfl | rfl <;> exact measurable_const),
      map_map_projOthers _ _ (by rcases hg with rfl | rfl <;> exact measurable_const)]
    congr 1
    rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> simp [hpa, hpb]
  have s1 := (hRS i _ _ (isLotteryAct_const π hP a) (isLotteryAct_const π hP b)
    (hconst _ _ (Or.inl rfl) (Or.inr rfl))).mpr hab
  have s2 : ¬ r0 (fun _ => b) (fun _ => a) := fun h =>
    hba ((hRS i _ _ (isLotteryAct_const π hP b) (isLotteryAct_const π hP a)
      (hconst _ _ (Or.inr rfl) (Or.inl rfl))).mp h)
  rw [seu_const_iff h0] at s1 s2
  have hu0 : u0 b < u0 a := lt_of_le_of_ne s1 (fun h => s2 (le_of_eq h.symm))
  -- key: an event with individual probability 1/2 has social probability ≤ 1/2
  have key : ∀ F : Set S, MeasurableSet F → (∀ k, (π k).real F = 1 / 2) → π0.real F ≤ 1 / 2 := by
    intro F hF hk
    by_contra hcon
    push Not at hcon
    have hagF : AgreedEvent π F := ⟨hF, fun k l => by
      have e1 := hk k
      have e2 := hk l
      rw [measureReal_def] at e1 e2
      rw [← ENNReal.ofReal_toReal (measure_ne_top (π k) F),
        ← ENNReal.ofReal_toReal (measure_ne_top (π l) F), e1, e2]⟩
    have hcompl : ∀ k, (π k).real Fᶜ = 1 / 2 := by
      intro k
      rw [probReal_compl_eq_one_sub hF, hk k]; norm_num
    have hc0 : π0.real Fᶜ = 1 - π0.real F := probReal_compl_eq_one_sub hF
    set h := F.piecewise (fun _ => a) (fun _ => b)
    set l := F.piecewise (fun _ => b) (fun _ => a)
    have hmarg : ((π i).map h).map (projOthers i) = ((π i).map l).map (projOthers i) := by
      rw [map_map_projOthers _ _ (Measurable.piecewise hF measurable_const measurable_const),
        map_map_projOthers _ _ (Measurable.piecewise hF measurable_const measurable_const)]
      congr 1
      funext s
      by_cases hs : s ∈ F <;> simp [h, l, Set.piecewise, hs, hpa, hpb]
    have hi1 : r i l h := by
      rw [seu_piecewise_iff (hr i) hF hF, hk i, hcompl i]; linarith
    have h01 := (hRS i l h (isLotteryAct_piecewise π hP hagF b a)
      (isLotteryAct_piecewise π hP hagF a b) hmarg.symm).mpr hi1
    rw [seu_piecewise_iff h0 hF hF, hc0] at h01
    nlinarith
  obtain ⟨E, hE, hz0, hzi⟩ := hz
  have hEi : ∀ k, (π k).real E = 1 / 2 := fun k => by
    rw [measureReal_def]; exact (hzi k).symm
  have k1 := key E hE hEi
  have k2 := key Eᶜ hE.compl (fun k => by rw [probReal_compl_eq_one_sub hE, hEi k]; norm_num)
  rw [probReal_compl_eq_one_sub hE] at k2
  simp only at hz0
  rw [measureReal_def] at k1 k2
  linarith
