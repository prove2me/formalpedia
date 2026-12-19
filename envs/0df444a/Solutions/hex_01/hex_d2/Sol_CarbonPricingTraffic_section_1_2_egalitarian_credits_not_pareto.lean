-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_egalitarian_credits_not_pareto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:29:12.08794+00:00
-- url     : https://prove2.me/submissions/bc54369d-63ef-4df1-9a40-a47fcfc70aa0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ else 1
    let g : N.Path → ℝ := fun ip => if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 1 then 0 else 1
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g ⟨i, q⟩)
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → (N.WE1 τ g p).Nonempty) ∧
    ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ x ∈ N.WE1 τ g p, ∀ x₀ ∈ N.WE1 τ g 0,
      x ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 - p ∧ N.G1 g x = 2 - p ∧
      π p x (0 : Fin 2) = 1 ∧ π p x (1 : Fin 2) = 1 + p ∧
      π 0 x₀ (0 : Fin 2) = 1 ∧ π 0 x₀ (1 : Fin 2) = 1 ∧
      (∑ i, N.d i * (N.G1 g x / 2) = N.G1 g x ∧
        π 0 x₀ (1 : Fin 2) < π p x (1 : Fin 2) - p * (N.G1 g x / 2)) ∧
      ∃ κ : N.I → ℝ, κ (0 : Fin 2) = 1 - p ∧ κ (1 : Fin 2) = 1 ∧
        ∑ i, N.d i * κ i = N.G1 g x ∧ ∀ i, π p x i - p * κ i ≤ π 0 x₀ i := by
  intro N τ g π
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hτ00 : ∀ x : N.Flow, τ x ⟨(0 : Fin 2), (0 : Fin 2)⟩ = x ⟨(0 : Fin 2), (0 : Fin 2)⟩ :=
    fun x => by
      show (if ((0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0) then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ else 1) = _
      simp
  have hτ01 : ∀ x : N.Flow, τ x ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1 := fun x => by
    show (if ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ else 1) = _
    simp
  have hτ1 : ∀ (x : N.Flow) (q : Fin 2), τ x ⟨(1 : Fin 2), q⟩ = 1 := fun x q => by
    show (if ((1 : Fin 2) = 0 ∧ q = 0) then x ⟨(0 : Fin 2), (0 : Fin 2)⟩ else 1) = _
    simp
  have hg00 : g ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 := by
    show (if ((0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1) then (0 : ℝ) else 1) = _; simp
  have hg01 : g ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 0 := by
    show (if ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1) then (0 : ℝ) else 1) = _; simp
  have hg1 : ∀ q : Fin 2, g ⟨(1 : Fin 2), q⟩ = 1 := fun q => by
    show (if ((1 : Fin 2) = 0 ∧ q = 1) then (0 : ℝ) else 1) = _; simp
  have hsumI : ∀ f : N.I → ℝ, ∑ i, f i = f (0 : Fin 2) + f (1 : Fin 2) :=
    fun f => Fin.sum_univ_two (fun i : Fin 2 => f i)
  have hsumP : ∀ (i : N.I) (f : N.P i → ℝ), ∑ q, f q = f (0 : Fin 2) + f (1 : Fin 2) :=
    fun i f => Fin.sum_univ_two (fun q : Fin 2 => f q)
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip =
      f ⟨(0 : Fin 2), (0 : Fin 2)⟩ + f ⟨(0 : Fin 2), (1 : Fin 2)⟩ +
        (f ⟨(1 : Fin 2), (0 : Fin 2)⟩ + f ⟨(1 : Fin 2), (1 : Fin 2)⟩) := by
    intro f
    rw [Fintype.sum_sigma, hsumI, hsumP, hsumP]
  have hc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g) (fun _ => l) x ip = τ x ip + l * g ip := by
    intro l x ip
    simp [Inst.pricedCost, Inst.single]
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible → (∀ ip, 0 ≤ x ip) ∧
      x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + x ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1 := by
    rintro x ⟨h0, hd⟩
    refine ⟨h0, ?_⟩
    have := hd (0 : Fin 2)
    rw [hsumP] at this
    exact this
  have hπ : ∀ (l : ℝ) (y : N.Flow) (i : N.I) (v : ℝ) (q0 : N.P i),
      (∀ q : N.P i, v ≤ τ y ⟨i, q⟩ + l * g ⟨i, q⟩) → τ y ⟨i, q0⟩ + l * g ⟨i, q0⟩ = v →
      π l y i = v := by
    intro l y i v q0 hle heq
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ q0)).trans_eq heq)
      (Finset.le_inf' _ _ fun q _ => hle q)
  -- equilibrium load on Pigou's commodity
  have load : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → ∀ x ∈ N.WE1 τ g l,
      x ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 - l := by
    intro l hl0 hl1 x hx
    obtain ⟨hnn, hs⟩ := hfeas x hx.1
    have w : ∀ p q : Fin 2, 0 < x ⟨(0 : Fin 2), p⟩ →
        τ x ⟨(0 : Fin 2), p⟩ + l * g ⟨(0 : Fin 2), p⟩ ≤
          τ x ⟨(0 : Fin 2), q⟩ + l * g ⟨(0 : Fin 2), q⟩ := by
      intro p q hp
      have := hx.2 (0 : Fin 2) p q hp
      rwa [hc, hc] at this
    rcases lt_trichotomy (x ⟨(0 : Fin 2), (0 : Fin 2)⟩) (1 - l) with hlt | heq | hgt
    · exfalso
      have := w 1 0 (by linarith)
      rw [hτ00, hτ01, hg00, hg01] at this
      linarith
    · exact heq
    · exfalso
      have := w 0 1 (by linarith)
      rw [hτ00, hτ01, hg00, hg01] at this
      linarith
  refine ⟨fun p hp0 hp1 => ?_, fun p hp0 hp1 x hx x₀ hx₀ => ?_⟩
  · let x : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 ∧ (ip.2 : Fin 2) = 0 then 1 - p
      else if (ip.1 : Fin 2) = 0 then p else 1 / 2
    have e00 : x ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 - p := by
      show (if ((0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0) then 1 - p
        else if (0 : Fin 2) = 0 then p else 1 / 2) = _
      simp
    have e01 : x ⟨(0 : Fin 2), (1 : Fin 2)⟩ = p := by
      show (if ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) then 1 - p
        else if (0 : Fin 2) = 0 then p else 1 / 2) = _
      simp
    have e1 : ∀ q : Fin 2, x ⟨(1 : Fin 2), q⟩ = 1 / 2 := fun q => by
      show (if ((1 : Fin 2) = 0 ∧ q = 0) then 1 - p
        else if (1 : Fin 2) = 0 then p else 1 / 2) = _
      simp
    refine ⟨x, ⟨fun ip => ?_, fun i => ?_⟩, fun i a b _ => ?_⟩
    · obtain ⟨i, q⟩ := ip
      fin_cases i <;> fin_cases q
      · show 0 ≤ x ⟨(0 : Fin 2), (0 : Fin 2)⟩; rw [e00]; linarith
      · show 0 ≤ x ⟨(0 : Fin 2), (1 : Fin 2)⟩; rw [e01]; exact hp0
      · show 0 ≤ x ⟨(1 : Fin 2), (0 : Fin 2)⟩; rw [e1]; norm_num
      · show 0 ≤ x ⟨(1 : Fin 2), (1 : Fin 2)⟩; rw [e1]; norm_num
    · show ∑ q : N.P i, x ⟨i, q⟩ = 1
      rw [hsumP]
      fin_cases i
      · show x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + x ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1
        rw [e00, e01]; ring
      · show x ⟨(1 : Fin 2), (0 : Fin 2)⟩ + x ⟨(1 : Fin 2), (1 : Fin 2)⟩ = 1
        rw [e1, e1]; norm_num
    · rw [hc, hc]
      fin_cases i
      · have c0 : τ x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + p * g ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 1 := by
          rw [hτ00, e00, hg00]; ring
        have c1 : τ x ⟨(0 : Fin 2), (1 : Fin 2)⟩ + p * g ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1 := by
          rw [hτ01, hg01]; ring
        have cc : ∀ q : Fin 2, τ x ⟨(0 : Fin 2), q⟩ + p * g ⟨(0 : Fin 2), q⟩ = 1 := by
          intro q; fin_cases q
          · exact c0
          · exact c1
        show τ x ⟨(0 : Fin 2), a⟩ + p * g ⟨(0 : Fin 2), a⟩ ≤
          τ x ⟨(0 : Fin 2), b⟩ + p * g ⟨(0 : Fin 2), b⟩
        rw [cc, cc]
      · show τ x ⟨(1 : Fin 2), a⟩ + p * g ⟨(1 : Fin 2), a⟩ ≤
          τ x ⟨(1 : Fin 2), b⟩ + p * g ⟨(1 : Fin 2), b⟩
        rw [hτ1, hτ1, hg1, hg1]
  · have hx00 := load p hp0.le hp1 x hx
    have hx000 := load 0 le_rfl zero_le_one x₀ hx₀
    obtain ⟨hnn, hs⟩ := hfeas x hx.1
    have hG : N.G1 g x = 2 - p := by
      simp only [Inst.G1]
      rw [hsum, hg00, hg01, hg1, hg1]
      have h1 := hx.1.2 (1 : Fin 2)
      rw [hsumP] at h1
      have h1' : x ⟨(1 : Fin 2), (0 : Fin 2)⟩ + x ⟨(1 : Fin 2), (1 : Fin 2)⟩ = 1 := h1
      linarith
    have π0 : π p x (0 : Fin 2) = 1 := by
      refine hπ p x (0 : Fin 2) 1 (1 : Fin 2) (fun q => ?_) ?_
      · fin_cases q
        · show 1 ≤ τ x ⟨(0 : Fin 2), (0 : Fin 2)⟩ + p * g ⟨(0 : Fin 2), (0 : Fin 2)⟩
          rw [hτ00, hx00, hg00]; linarith
        · show 1 ≤ τ x ⟨(0 : Fin 2), (1 : Fin 2)⟩ + p * g ⟨(0 : Fin 2), (1 : Fin 2)⟩
          rw [hτ01, hg01]; linarith
      · show τ x ⟨(0 : Fin 2), (1 : Fin 2)⟩ + p * g ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1
        rw [hτ01, hg01]; ring
    have π1 : π p x (1 : Fin 2) = 1 + p := by
      refine hπ p x (1 : Fin 2) (1 + p) (0 : Fin 2) (fun q => ?_) ?_
      · show 1 + p ≤ τ x ⟨(1 : Fin 2), q⟩ + p * g ⟨(1 : Fin 2), q⟩
        rw [hτ1, hg1]; linarith
      · show τ x ⟨(1 : Fin 2), (0 : Fin 2)⟩ + p * g ⟨(1 : Fin 2), (0 : Fin 2)⟩ = 1 + p
        rw [hτ1, hg1]; ring
    have π00 : π 0 x₀ (0 : Fin 2) = 1 := by
      refine hπ 0 x₀ (0 : Fin 2) 1 (1 : Fin 2) (fun q => ?_) ?_
      · fin_cases q
        · show 1 ≤ τ x₀ ⟨(0 : Fin 2), (0 : Fin 2)⟩ + 0 * g ⟨(0 : Fin 2), (0 : Fin 2)⟩
          rw [hτ00, hx000]; linarith
        · show 1 ≤ τ x₀ ⟨(0 : Fin 2), (1 : Fin 2)⟩ + 0 * g ⟨(0 : Fin 2), (1 : Fin 2)⟩
          rw [hτ01]; linarith
      · show τ x₀ ⟨(0 : Fin 2), (1 : Fin 2)⟩ + 0 * g ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1
        rw [hτ01]; ring
    have π01 : π 0 x₀ (1 : Fin 2) = 1 := by
      refine hπ 0 x₀ (1 : Fin 2) 1 (0 : Fin 2) (fun q => ?_) ?_
      · show 1 ≤ τ x₀ ⟨(1 : Fin 2), q⟩ + 0 * g ⟨(1 : Fin 2), q⟩
        rw [hτ1]; linarith
      · show τ x₀ ⟨(1 : Fin 2), (0 : Fin 2)⟩ + 0 * g ⟨(1 : Fin 2), (0 : Fin 2)⟩ = 1
        rw [hτ1]; ring
    have hd : ∀ i, N.d i = 1 := fun _ => rfl
    refine ⟨hx00, hG, π0, π1, π00, π01, ⟨?_, ?_⟩, ?_⟩
    · rw [hsumI]; ring
    · rw [π01, π1, hG]; nlinarith
    · refine ⟨fun i => if (i : Fin 2) = 0 then 1 - p else 1, by simp, by simp, ?_, fun i => ?_⟩
      · rw [hsumI, hG]; simp; ring
      · fin_cases i
        · show π p x (0 : Fin 2) - p * (if (0 : Fin 2) = 0 then 1 - p else 1) ≤ π 0 x₀ (0 : Fin 2)
          rw [π0, π00]; simp; nlinarith
        · show π p x (1 : Fin 2) - p * (if (1 : Fin 2) = 0 then 1 - p else 1) ≤ π 0 x₀ (1 : Fin 2)
          rw [π1, π01]; simp
