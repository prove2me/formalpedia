-- Prove2me | solution 1 for ProperEqExtensive.Sec22.almost_not_near
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:49.146361+00:00
-- url     : https://prove2.me/submissions/b397d8a7-98b4-48f7-a600-ad5b00a3a513

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec22

open ProperEqExtensive NFGame

lemma eu (G : NFGame (Fin 1) (fun _ => Fin 2)) (π : ∀ _ : Fin 1, Fin 2 → ℝ) :
    G.expUtil 0 π = π 0 0 * G.u 0 (fun _ => 0) + π 0 1 * G.u 0 (fun _ => 1) := by
  unfold NFGame.expUtil
  rw [Finset.sum_nbij' (fun s => s 0) (fun b => fun _ => b) (by simp) (by simp)
    (fun s _ => funext fun j => by rw [Subsingleton.elim j 0]) (fun b _ => rfl)
    (g := fun b => π 0 b * G.u 0 (fun _ => b)) (t := Finset.univ) (fun s _ => ?_), Fin.sum_univ_two]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  simp only [Fin.prod_univ_one]
  conv_lhs => rw [hs]

theorem almost_not_near' (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (π : ∀ _ : Fin 1, Fin 2 → ℝ),
      IsMixedProfile π ∧ (∀ i a, G.devUtil i a π ≤ G.expUtil i π + δ) ∧
      ∀ πs, G.IsNash πs → δ < Real.sqrt (∑ i, ∑ a, (π i a - πs i a) ^ 2) := by
  let G : NFGame (Fin 1) (fun _ => Fin 2) := ⟨fun _ s => if s 0 = 0 then δ else 0⟩
  let π : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ => pureMixed 1
  have hu0 : G.u 0 (fun _ => 0) = δ := by simp [G]
  have hu1 : G.u 0 (fun _ => 1) = 0 := by simp [G]
  refine ⟨G, π, fun i => ⟨fun a => ?_, ?_⟩, fun i a => ?_, fun πs hN => ?_⟩
  · simp only [π, pureMixed]; split_ifs <;> norm_num
  · simp [π, pureMixed, Fin.sum_univ_two]
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    unfold NFGame.devUtil
    rw [eu, eu, hu0, hu1]
    simp only [Function.update, π, pureMixed]
    fin_cases a <;> simp [pureMixed] <;> linarith
  · obtain ⟨hmix, hbr⟩ := hN
    have hbr0 := hbr 0 0
    unfold NFGame.devUtil at hbr0
    rw [eu, eu, hu0, hu1] at hbr0
    simp [Function.update, pureMixed] at hbr0
    obtain ⟨hnn, hsum⟩ := hmix 0
    rw [Fin.sum_univ_two] at hsum
    have hp0 : πs 0 0 = 1 := by
      have := hnn 0; have := hnn 1
      nlinarith
    have hp1 : πs 0 1 = 0 := by linarith
    have hd : ∑ i, ∑ a, (π i a - πs i a) ^ 2 = 2 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_two, hp0, hp1]
      simp [π, pureMixed]; norm_num
    rw [hd]
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end ProperEqExtensive.Sec22

open ProperEqExtensive NFGame in
theorem solution (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (G : NFGame (Fin 1) (fun _ => Fin 2)) (π : ∀ _ : Fin 1, Fin 2 → ℝ),
      IsMixedProfile π ∧ (∀ i a, G.devUtil i a π ≤ G.expUtil i π + δ) ∧
      ∀ πs, G.IsNash πs → δ < Real.sqrt (∑ i, ∑ a, (π i a - πs i a) ^ 2) :=
  ProperEqExtensive.Sec22.almost_not_near' δ hδ hδ1
