-- Prove2me | solution 1 for HiddenHardCoreColoring.Mixing.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:00.605523+00:00
-- url     : https://prove2.me/submissions/a34ec169-f5d2-4a58-ae7c-0cf797dc2ea8

import Mathlib
import Definitions.hex_65.hex_e7.Def_HiddenHardCoreColoring_Mixing_Hidden

open Finset HiddenHardCoreColoring.Mixing

section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {q : ℕ} (c : Fin q) (η : Bg G q c)

private lemma ghost_mem (v : V) : η.1 v ∈ availMinus G η.1 v c := by
  exact mem_erase.mpr ⟨η.2.2 v, mem_filter.mpr ⟨mem_univ _, fun u h => η.2.1 u v h.symm⟩⟩

private lemma activity_eq (v : V) :
    hiddenAct G c η v = 1 / ((availMinus G η.1 v c).card : ℝ) := by
  have hc : c ∈ avail G η.1 v :=
    mem_filter.mpr ⟨mem_univ _, fun u _ => η.2.2 u⟩
  unfold hiddenAct availMinus
  rw [card_erase_of_mem hc, Nat.cast_sub (card_pos.mpr ⟨c, hc⟩), Nat.cast_one]

variable [DecidableEq V]

private lemma ghost_choices (I : IndSet G) (v : V) (hv : v ∈ I.1) :
    availMinus G (piC G c η I).1 v c = availMinus G η.1 v c := by
  have hoff (u : V) (hu : G.Adj v u) : (piC G c η I).1 u = η.1 u :=
    if_neg (fun huI => I.2 v hv u huI hu)
  unfold availMinus avail
  apply congrArg (fun s : Finset (Fin q) => s.erase c)
  apply filter_congr
  intro a _
  exact ⟨fun h u hu => (hoff u hu) ▸ h u hu, fun h u hu => by rw [hoff u hu]; exact h u hu⟩

private lemma joint_weight (I : IndSet G) :
    muHat G c (η, I) =
      (Fintype.card (Col G q) : ℝ)⁻¹ * hcWeight G (hiddenAct G c η) I := by
  unfold muHat
  rw [sum_eq_single_of_mem (piC G c η I) (mem_univ _)]
  · unfold liftKer
    rw [if_pos ?_]
    · apply congrArg ((Fintype.card (Col G q) : ℝ)⁻¹ * ·)
      apply prod_congr rfl
      intro v hv
      rw [ghost_choices G c η I v hv, activity_eq G c η v]
    · refine ⟨?_, ?_, ?_⟩
      · intro v
        by_cases hv : v ∈ I.1 <;> simp [piC, piFun, hv, η.2.2 v]
      · intro v hv
        exact (if_neg hv).symm
      · intro v hv
        rw [ghost_choices G c η I v hv]
        exact ghost_mem G c η v
  · intro σ _ hσ
    unfold liftKer
    rw [if_neg ?_, mul_zero]
    rintro ⟨hclass, hoff, _⟩
    apply hσ
    apply Subtype.ext
    funext v
    change σ.1 v = if v ∈ I.1 then c else η.1 v
    by_cases hv : v ∈ I.1
    · exact ((hclass v).mp hv).trans (if_pos hv).symm
    · exact (hoff v hv).symm.trans (if_neg hv).symm

end

theorem solution {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Δ q : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ) (hq : Δ + 3 ≤ q) (c : Fin q) (η : Bg G q c) (I : IndSet G) :
    muHat G c (η, I) = rho G c η * nuEta G c η I := by
  have hact (v : V) : 0 < hiddenAct G c η v := by
    rw [activity_eq G c η v]
    exact div_pos one_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨_, ghost_mem G c η v⟩))
  have hZ : 0 < hcZ G (hiddenAct G c η) := by
    let empty : IndSet G := ⟨∅, by simp⟩
    exact sum_pos (fun J _ => prod_pos (fun v _ => hact v)) ⟨empty, mem_univ _⟩
  have hrho : rho G c η =
      (Fintype.card (Col G q) : ℝ)⁻¹ * hcZ G (hiddenAct G c η) := by
    unfold rho hcZ
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun J _ => joint_weight G c η J)
  rw [joint_weight G c η I, hrho, nuEta, hcLaw, mul_assoc, mul_div_cancel₀ _ hZ.ne']
