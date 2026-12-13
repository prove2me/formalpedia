-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_section_mem
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:39:00.274268+00:00
-- url     : https://prove2.me/submissions/6a0cba87-1400-4d6c-a3b7-e8071789524a

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_62.hex_26.Thm_Erdos910_Rudin_Plane_end_links_bad

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Step

variable {N u k L m L' m' : ℕ} (hn : StepNum N u k L m L' m')
include hn

end Step

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem approx_succ_subset_orect (s d : ℕ) (h : approx S₀ (s + 1) d ⊆ rect (stages S₀ (s + 1)).L) :
    approx S₀ s (d + 1) ⊆ orect (stages S₀ s).L := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
  exact (image_mono h).trans hs.mapsTo.image_subset

theorem approx_subset_rect (s d : ℕ) : approx S₀ s d ⊆ rect (stages S₀ s).L := by
  induction d generalizing s with
  | zero => exact subset_rfl
  | succ d ih => exact (approx_succ_subset_orect S₀ s d (ih _)).trans (orect_subset_rect _)

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

end Chains

namespace Chains

variable {E : Type} [MetricSpace E]

end Chains

namespace RudinSeq

variable {E : Type} [MetricSpace E] (Q : RudinSeq E)

end RudinSeq

namespace Plane

open Chains
open RudinSeq (Section)

section heights

variable (U : Section Q)

theorem Section.bounds : (1 : ℝ) ≤ U.i ∧ (U.i : ℝ) ≤ U.j ∧ (U.j : ℝ) + 2 ≤ (stage U.k).L :=
  ⟨by exact_mod_cast U.one_le_i, by exact_mod_cast U.i_le_j,
    by exact_mod_cast (U.j_lt : U.j + 1 < (stage U.k).L)⟩

theorem mem_Islice_iff {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) :
    (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1) ↔ y ∈ heights U := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  exact ⟨fun h => Islice_indep _ (Section.inRun U hx hiX) h,
    fun h => Islice_indep _ (Section.inRun U hiX hx) h⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.trans {U V W : Section Q} (hWV : W.IsStrip V) (hVU : V.IsStrip U) :
    W.IsStrip U :=
  ⟨hWV.1.trans hVU.1, hWV.2.trans hVU.2⟩

end RudinSeq.Section

namespace Plane

open Chains
open RudinSeq (Section)

end Plane

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {p : E} (hp : p ∈ Q.I) (hpb : p ∉ Q.bad) :
    ∃ W : Section Q, p ∈ W.carrier := by
  have ha : Q.a ∈ Q.bad := Or.inl rfl
  have hb : Q.b ∈ Q.bad := Or.inr (Or.inl rfl)
  have hc : Q.c ∈ Q.bad := Or.inr (Or.inr rfl)
  have hd : ∀ z ∈ Q.bad, 0 < dist p z := fun z hz =>
    dist_pos.2 fun h => hpb (h ▸ hz)
  set d := min (dist p Q.a) (min (dist p Q.b) (dist p Q.c)) with hddef
  have hd0 : 0 < d := lt_min (hd _ ha) (lt_min (hd _ hb) (hd _ hc))
  have hdz : ∀ z ∈ Q.bad, d ≤ dist p z := by
    rintro z (rfl | rfl | rfl)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hd0
  -- the links containing `p` contain no special point
  have hlink : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → ∀ z ∈ Q.bad, z ∉ (Q.Γ k).link l := by
    intro l hl hpl z hz hzl
    obtain ⟨f, hf, -, hrange⟩ := (Q.Γ k).isTwoCell l hl
    have hbdd : Bornology.IsBounded ((Q.Γ k).link l) := by
      rw [← hrange]; exact (isCompact_range hf).isBounded
    have h1 := dist_le_diam_of_mem hbdd hpl hzl
    have h2 := Q.diam_lt k l hl
    linarith [hdz z hz]
  have hend := end_links_bad k
  have hnot0 : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → l ≠ 0 := by
    rintro l hl hpl rfl
    obtain ⟨z, hz, hzl⟩ := hend.1
    exact hlink 0 hl hpl z hz hzl
  have hnotL : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l → l ≠ (Q.Γ k).len - 1 := by
    rintro l hl hpl rfl
    obtain ⟨z, hz, hzl⟩ := hend.2
    exact hlink _ hl hpl z hz hzl
  have hnobad : ∀ l < (Q.Γ k).len, p ∈ (Q.Γ k).link l →
      Q.a ∉ (Q.Γ k).link l ∧ Q.b ∉ (Q.Γ k).link l ∧ Q.c ∉ (Q.Γ k).link l :=
    fun l hl hpl => ⟨hlink l hl hpl _ ha, hlink l hl hpl _ hb, hlink l hl hpl _ hc⟩
  have hp' := hp
  rw [I_eq k] at hp'
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hp'
  obtain ⟨⟨hx0, hxL⟩, hy0, hy1⟩ := Islice_subset_orect _ _ hxy
  have hlen : (Q.Γ k).len = (stage k).L := rfl
  set l := ⌊x⌋₊ with hldef
  have hlx : (l : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxl : x < l + 1 := Nat.lt_floor_add_one x
  have hlL : l < (Q.Γ k).len := by
    rw [hlen]; exact_mod_cast hlx.trans_lt hxL
  have hpl : (stage k).φ (x, y) ∈ (Q.Γ k).link l :=
    ⟨(x, y), ⟨⟨hlx, hxl.le⟩, hy0.le, hy1.le⟩, rfl⟩
  have hl0 := hnot0 l hlL hpl
  have hlL' := hnotL l hlL hpl
  rcases eq_or_lt_of_le hlx with hxe | hxlt
  · -- `x` is an integer: use the links `l - 1` and `l`
    have hpl' : (stage k).φ (x, y) ∈ (Q.Γ k).link (l - 1) := by
      refine ⟨(x, y), ⟨⟨?_, ?_⟩, hy0.le, hy1.le⟩, rfl⟩
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
      · rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hl1 := hnot0 (l - 1) (by omega) hpl'
    let W : Section Q :=
      { k := k, i := l - 1, j := l, one_le_i := by omega, i_le_j := by omega,
        j_lt := by omega,
        nobad := fun m hm1 hm2 => by
          rcases (show m = l - 1 ∨ m = l by omega) with rfl | rfl
          · exact hnobad _ (by omega) hpl'
          · exact hnobad _ hlL hpl }
    refine ⟨W, mem_carrier_of W ?_ ?_⟩
    · show x ∈ Ioo (((l - 1 : ℕ) : ℝ)) ((l : ℝ) + 1)
      rw [Nat.cast_sub (by omega)]; push_cast
      exact ⟨by linarith, by linarith⟩
    · refine (mem_Islice_iff W (x := x) ?_).1 hxy
      show x ∈ Icc (((l - 1 : ℕ) : ℝ)) ((l : ℝ) + 1)
      rw [Nat.cast_sub (by omega)]; push_cast
      exact ⟨by linarith, by linarith⟩
  · let W : Section Q :=
      { k := k, i := l, j := l, one_le_i := by omega, i_le_j := le_rfl,
        j_lt := by omega,
        nobad := fun m hm1 hm2 => by
          obtain rfl : m = l := by omega
          exact hnobad _ hlL hpl }
    refine ⟨W, mem_carrier_of W ⟨hxlt, hxl⟩ ((mem_Islice_iff W (x := x) ⟨hlx, hxl.le⟩).1 hxy)⟩
