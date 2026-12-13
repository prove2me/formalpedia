-- Prove2me | solution 1 for Erdos910.Rudin.Chains.exists_piece
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:33:17.460327+00:00
-- url     : https://prove2.me/submissions/196ede49-ee67-4b9d-b62f-ac2653da234c

import Mathlib
import Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
import Theorems.hex_6b.hex_dc.Thm_Erdos910_Rudin_Chains_StepNum_decode

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

theorem RunI.good {L m c e : ℕ} (h : RunI L m c e) {x : ℝ} (hx : x ∈ Icc (c : ℝ) e) :
    Good L m x := by
  obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · have h1' : (1 : ℝ) ≤ c := by exact_mod_cast h1
    have h2' : (e : ℝ) ≤ m := by exact_mod_cast h2
    exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have h1' : (m : ℝ) + 1 ≤ c := by exact_mod_cast h1
    have h2' : (e : ℝ) + 1 ≤ L := by exact_mod_cast h2
    exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

theorem child_mem {s a b d : ℕ} {pc ch : Piece} (hpc : pc ∈ pieces S₀ s a b d)
    (hch : ch ∈ children S₀ (s + d) pc) : ch ∈ pieces S₀ s a b (d + 1) :=
  List.mem_flatMap.2 ⟨pc, hpc, hch⟩

namespace Piece

end Piece

end Chains

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Chains
variable {E : Type} [MetricSpace E] (S₀ : Stage E)
open Erdos910.Rudin.Chains.Piece
variable {S₀}
theorem solution {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ p ∈ rect (stages S₀ (s + d)).L, (comp S₀ s d p).1 ∈ Icc (a : ℝ) b →
      ∃ pc ∈ pieces S₀ s a b d, p.1 ∈ Icc (pc.c : ℝ) pc.e := by
  intro d
  induction d with
  | zero =>
    intro p _ hp
    exact ⟨_, List.mem_singleton_self _, hp⟩
  | succ d ih =>
    intro p hp hpX
    obtain ⟨hn, hM⟩ := nums_spec S₀ (s + d)
    have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
    have hqr : stepOf S₀ (s + d) p ∈ rect (stages S₀ (s + d)).L :=
      orect_subset_rect _ (stepOf_mapsTo S₀ (s + d) hp)
    obtain ⟨pc, hpc, hqc⟩ := ih _ hqr hpX
    have hpi := isPiece_of_mem hab d pc hpc
    have hgood := hpi.run.good hqc
    have hrun0 := hpi.run
    have hch₁ : (stages S₀ (s + d)).m + 1 ≤ pc.c →
        lane1 (numN S₀ (s + d)) (numU S₀ (s + d)) pc ∈ pieces S₀ s a b (d + 1) := fun hc =>
      child_mem hpc (by unfold children; rw [if_pos hc]; simp)
    have hch₂ : lane2 (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) pc ∈
        pieces S₀ s a b (d + 1) := child_mem hpc (by unfold children; split_ifs <;> simp)
    have hMp0 : stepMap (numN S₀ (s + d)) (numU S₀ (s + d)) (numK S₀ (s + d)) p =
        stepOf S₀ (s + d) p := by rw [hM]
    clear hM hqr
    generalize stepOf S₀ (s + d) p = q at hqc hMp0 hgood
    generalize numN S₀ (s + d) = N at hn hMp0 hch₁ hch₂
    generalize numU S₀ (s + d) = u at hn hMp0 hch₁ hch₂
    generalize numK S₀ (s + d) = k at hn hMp0 hch₂
    generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL hgood
    generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL hgood hch₁
    obtain ⟨hu, hk⟩ := hn.nat
    have hN := hn.six_le
    have hN0 : (0 : ℝ) < N := hn.N_pos
    have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
    obtain ⟨hce, hrun⟩ := hrun0
    have hc1 : 1 ≤ pc.c := by rcases hrun with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    have m1 := Nat.mul_le_mul_right N hc1
    have m2 := Nat.mul_le_mul_right N (show pc.c + 1 ≤ pc.e by omega)
    have m3 := Nat.mul_le_mul_right N he1
    simp only [Nat.succ_mul, one_mul] at m1 m2 m3
    have hMp : stepMap N u k p = (q.1, q.2) := hMp0
    have hpr : p ∈ rect (stages S₀ (s + d + 1)).L := hp
    rcases hn.decode hgood hpr hMp with ⟨hxm, hpe, -⟩ | ⟨hpe, -⟩
    · -- outgoing lane: the piece is in the right run
      have hc : m + 1 ≤ pc.c := by
        by_contra hc
        rcases hrun with ⟨-, h2⟩ | ⟨h1, -⟩
        · have : (pc.e : ℝ) ≤ m := by exact_mod_cast h2
          linarith [hqc.2]
        · exact hc h1
      have m4 := Nat.mul_le_mul_right N hc
      simp only [Nat.succ_mul] at m4
      refine ⟨lane1 N u pc, hch₁ hc, ?_⟩
      have hcN : u ≤ pc.c * N := by omega
      have heN : u ≤ pc.e * N := by omega
      simp only [lane1]
      rw [Nat.cast_sub hcN, Nat.cast_sub heN, hpe]
      push_cast
      exact ⟨by nlinarith [hqc.1], by nlinarith [hqc.2]⟩
    · -- returning lane
      have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
      have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
      refine ⟨lane2 N u k pc, hch₂, ?_⟩
      simp only [lane2]
      rw [Nat.cast_sub hcN, Nat.cast_sub hcN', hpe]
      push_cast
      exact ⟨by nlinarith [hqc.2], by nlinarith [hqc.1]⟩
