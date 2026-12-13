-- Prove2me | solution 1 for Erdos910.Rudin.Plane.Inv.addPoint
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:29.893812+00:00
-- url     : https://prove2.me/submissions/0128cb74-dec6-45f0-9722-2f160c2e0cab

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}
theorem solution {st : St} (hI : Inv A B U r Ω st) {m : ℕ} (hm : st.pt m = none)
    {x y : ℝ} (hB : (stage U.k).φ (x, y) ∈ B) (hy : y ∈ heights U) (hyΩ : y ∈ Om Ω m)
    (hin : ∀ β ∈ st.L, y ∈ β.C → x ∈ Ioo β.a β.b)
    (hu : ∀ m' x', st.pt m' = some (x', y) → x' = x) :
    Inv A B U r Ω ⟨st.L, Function.update st.pt m (some (x, y))⟩ ∧
      Rel st ⟨st.L, Function.update st.pt m (some (x, y))⟩ := by
  have hupd : ∀ m' q, Function.update st.pt m (some (x, y)) m' = some q →
      (m' = m ∧ q = (x, y)) ∨ (m' ≠ m ∧ st.pt m' = some q) := by
    intro m' q h
    by_cases hm' : m' = m
    · subst hm'; rw [Function.update_self] at h; exact Or.inl ⟨rfl, (Option.some_inj.1 h).symm⟩
    · rw [Function.update_of_ne hm'] at h; exact Or.inr ⟨hm', h⟩
  refine ⟨⟨hI.ok, hI.lam, hI.lo, hI.hi, hI.disj, hI.cover, ?_, ?_, ?_, ?_⟩,
    fun Z hZ => ⟨Z, hZ, le_rfl, le_rfl, subset_rfl⟩, fun m' q h => ?_⟩
  · refine (hI.fin.insert y).subset ?_
    rintro y' ⟨m', x', h⟩
    rcases hupd m' _ h with ⟨-, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; exact Or.inl h'.2
    · exact Or.inr ⟨m', x', h'⟩
  · intro m' x' y' h
    rcases hupd m' _ h with ⟨rfl, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact ⟨hB, hy, hyΩ⟩
    · exact hI.ptB m' x' y' h'
  · intro m' x' y' h
    rcases hupd m' _ h with ⟨-, h'⟩ | ⟨-, h'⟩
    · simp only [Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'; exact hin
    · exact hI.ptin m' x' y' h'
  · intro m₁ m₂ x₁ x₂ y' h₁ h₂
    rcases hupd m₁ _ h₁ with ⟨-, h₁'⟩ | ⟨-, h₁'⟩ <;> rcases hupd m₂ _ h₂ with ⟨-, h₂'⟩ | ⟨-, h₂'⟩
    · simp only [Prod.mk.injEq] at h₁' h₂'; rw [h₁'.1, h₂'.1]
    · simp only [Prod.mk.injEq] at h₁'; obtain ⟨rfl, rfl⟩ := h₁'; exact (hu m₂ x₂ h₂').symm
    · simp only [Prod.mk.injEq] at h₂'; obtain ⟨rfl, rfl⟩ := h₂'; exact hu m₁ x₁ h₁'
    · exact hI.uniq m₁ m₂ x₁ x₂ y' h₁' h₂'
  · have hm' : m' ≠ m := by rintro rfl; rw [hm] at h; exact absurd h (by simp)
    show Function.update st.pt m (some (x, y)) m' = some q
    rw [Function.update_of_ne hm']; exact h
