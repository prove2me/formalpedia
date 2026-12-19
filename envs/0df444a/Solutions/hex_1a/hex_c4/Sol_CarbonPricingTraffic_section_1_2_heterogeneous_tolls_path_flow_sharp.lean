-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_2_heterogeneous_tolls_path_flow_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:19:54.397848+00:00
-- url     : https://prove2.me/submissions/c1179ed5-4fab-4147-8063-ea733b05a7e8

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Fin 2, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let α : N.I → ℝ := fun i => if i = 0 then 1 else 2
    let t : Fin 2 → ℝ → ℝ := fun e z => if e = 0 then 1 else z
    let load : N.Flow → Fin 2 → ℝ := fun x e =>
      ∑ ip ∈ Finset.univ.filter (fun ip : N.Path => (ip.2 : Fin 2) = e), x ip
    let cost : (Fin 2 → ℝ) → N.Flow → N.Flow := fun θ x ip =>
      ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (ip.2 : Fin 2) = e), t e (load x e) +
        α ip.1 * ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => (ip.2 : Fin 2) = e), θ e
    let xs : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then (if (ip.2 : Fin 2) = 0 then 1 else 0) else 1 / 2
    let u : N.Flow := fun ip =>
      if (ip.1 : Fin 2) = 0 then 1 / 2 else (if (ip.2 : Fin 2) = 0 then 1 else 0)
    xs ∈ N.feasible ∧
      (∀ x ∈ N.feasible, ∑ e, load xs e * t e (load xs e) ≤ ∑ e, load x e * t e (load x e)) ∧
      ∑ e, load xs e * t e (load xs e) = 7 / 4 ∧
      (¬ ∃ θ : Fin 2 → ℝ, (∀ e, 0 ≤ θ e) ∧ N.IsWardrop (cost θ) xs) ∧
      u ∈ N.feasible ∧ (∀ e, load u e = load xs e) ∧
      N.IsWardrop (cost (fun e => if e = 0 then 0 else 1 / 2)) u := by
  intro N α t load cost xs u
  have f10 : ¬((1 : Fin 2) = 0) := by decide
  have hsumP : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
    intro f
    rw [Fintype.sum_sigma]
    show ∑ i : Fin 2, ∑ p : Fin 2, f ⟨i, p⟩ = _
    simp only [Fin.sum_univ_two]; ring
  have hload : ∀ x : N.Flow, load x 0 = x ⟨0, 0⟩ + x ⟨1, 0⟩ ∧ load x 1 = x ⟨0, 1⟩ + x ⟨1, 1⟩ := by
    intro x
    simp only [load, Finset.sum_filter]
    rw [hsumP, hsumP]
    simp [f10]
  have hfilt : ∀ (p : Fin 2) (g : Fin 2 → ℝ),
      ∑ e ∈ Finset.univ.filter (fun e : Fin 2 => p = e), g e = g p := by
    intro p g
    rw [Finset.filter_eq Finset.univ p]; simp
  have hcost : ∀ (θ : Fin 2 → ℝ) (x : N.Flow) (i p : Fin 2),
      cost θ x ⟨i, p⟩ = t p (load x p) + α i * θ p := by
    intro θ x i p
    simp only [cost]
    rw [hfilt p (fun e => t e (load x e)), hfilt p θ]
  have hfeas : ∀ x : N.Flow, (∀ ip, 0 ≤ x ip) → x ⟨0, 0⟩ + x ⟨0, 1⟩ = 1 →
      x ⟨1, 0⟩ + x ⟨1, 1⟩ = 1 → x ∈ N.feasible := by
    intro x h0 h1 h2
    refine ⟨h0, fun i => ?_⟩
    show ∑ p : Fin 2, x ⟨i, p⟩ = 1
    rw [Fin.sum_univ_two]
    fin_cases i
    · exact h1
    · exact h2
  have hC : ∀ x : N.Flow, ∑ e, load x e * t e (load x e) = load x 0 + load x 1 * load x 1 := by
    intro x
    rw [Fin.sum_univ_two]; simp [t, f10]
  have hxs : xs ∈ N.feasible := hfeas xs
    (by rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [xs]) (by norm_num [xs])
    (by norm_num [xs, f10])
  have lxs := hload xs
  have lxs0 : load xs 0 = 3 / 2 := by rw [lxs.1]; norm_num [xs, f10]
  have lxs1 : load xs 1 = 1 / 2 := by rw [lxs.2]; norm_num [xs, f10]
  refine ⟨hxs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hC, hC, lxs0, lxs1]
    have h1 : ∑ p : Fin 2, x ⟨0, p⟩ = 1 := hx.2 0
    have h2 : ∑ p : Fin 2, x ⟨1, p⟩ = 1 := hx.2 1
    rw [Fin.sum_univ_two] at h1 h2
    rw [(hload x).1, (hload x).2]
    nlinarith [sq_nonneg (x ⟨0, 1⟩ + x ⟨1, 1⟩ - 1 / 2)]
  · rw [hC, lxs0, lxs1]; norm_num
  · rintro ⟨θ, hθ, -, hW⟩
    -- commodity 1 uses both edges, commodity 0 uses edge 0
    have a := hW 1 0 1 (by norm_num [xs, f10])
    have b := hW 1 1 0 (by norm_num [xs, f10])
    have c := hW 0 0 1 (by norm_num [xs])
    rw [hcost, hcost] at a b c
    simp only [t, α, lxs0, lxs1, f10, if_true, if_false] at a b c
    norm_num at a b c
    linarith
  · exact hfeas u (by rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [u])
      (by norm_num [u]) (by norm_num [u, f10])
  · intro e
    fin_cases e
    · show load u 0 = load xs 0
      rw [lxs0, (hload u).1]; norm_num [u, f10]
    · show load u 1 = load xs 1
      rw [lxs1, (hload u).2]; norm_num [u, f10]
  · refine ⟨hfeas u (by rintro ⟨i, p⟩; fin_cases i <;> fin_cases p <;> norm_num [u])
      (by norm_num [u]) (by norm_num [u, f10]), fun i p q hp => ?_⟩
    rw [hcost, hcost]
    have lu0 : load u 0 = 3 / 2 := by rw [(hload u).1]; norm_num [u, f10]
    have lu1 : load u 1 = 1 / 2 := by rw [(hload u).2]; norm_num [u, f10]
    revert hp
    fin_cases i <;> fin_cases p <;> fin_cases q <;> norm_num [u, t, α, lu0, lu1, f10]
