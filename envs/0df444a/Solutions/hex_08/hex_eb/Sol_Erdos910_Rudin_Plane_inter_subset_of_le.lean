-- Prove2me | solution 1 for Erdos910.Rudin.Plane.inter_subset_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:47:20.090708+00:00
-- url     : https://prove2.me/submissions/d9ae8feb-6a4f-46ea-ab22-3e5d361ede33

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_9a.hex_27.Thm_Erdos910_Rudin_Chains_J_eq_of_inter
import Theorems.hex_4b.hex_3c.Thm_Erdos910_Rudin_Plane_strip_heights
import Theorems.hex_88.hex_63.Thm_Erdos910_Rudin_Plane_exists_strip_near
import Theorems.hex_0d.hex_a0.Thm_Erdos910_Rudin_Plane_coords_of_le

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

end heights

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

end Nat

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

namespace Piece

end Piece

open Piece

variable {S₀}

namespace Piece

theorem mem_J {pc : Piece} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : pc.hgt y ∈ pc.J := ⟨y, hy, rfl⟩

end Piece

end Chains

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

variable {E : Type} [MetricSpace E] {S₀ : Stage E}

theorem Piece.isCompact_J (pc : Piece) : IsCompact pc.J :=
  isCompact_Icc.image (by unfold Piece.hgt; fun_prop)

theorem IsPiece.abs_hgt_sub {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) (y y' : ℝ) :
    |pc.hgt y - pc.hgt y'| = |y - y'| / pc.P := by
  have hP := h.P_pos
  have : pc.hgt y - pc.hgt y' = pc.σ * (y - y') / pc.P := by simp only [Piece.hgt]; ring
  rw [this, abs_div, abs_mul, abs_of_pos hP]
  have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
  rw [hσ, one_mul]

end Chains

namespace Plane

open Chains
open RudinSeq (Section)

theorem heights_eq_of_eq {W : Section Q} {x y x' y' : ℝ} (hx : x ∈ Icc (W.i : ℝ) (W.j + 1))
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (W.i : ℝ) (W.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (he : (stage W.k).φ (x, y) = (stage W.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage W.k).emb.inj
    (box_subset_rect W (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
      (show (x, y) ∈ _ from ⟨rfl, rfl⟩))
    (box_subset_rect W (singleton_subset_iff.2 hx') (singleton_subset_iff.2 hy')
      (show (x', y') ∈ _ from ⟨rfl, rfl⟩)) he
  exact Prod.mk.inj this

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
theorem solution {U V Y Z : Section Q} (hk : U.k ≤ V.k) (hY : Y.IsStrip V)
    (hZ : Z.IsStrip U)
    (hmeet : ∀ Z' : Section Q, Z'.IsStrip Z → (Z'.carrier ∩ Y.carrier).Nonempty) :
    Z.carrier ∩ V.carrier ⊆ Y.carrier := by
  classical
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  have hab := Section.runI U
  set L := pieces (base planeHomeomorph) (U.k + 1) U.i (U.j + 1) d
  obtain ⟨K, hKc, hKH, hYK⟩ := strip_heights hY
  rintro p ⟨hpZ, hpV⟩
  by_contra hpY
  have hpV' := hpV
  rw [carrier_eq] at hpV'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hpV'
  obtain ⟨pc, hpc, hxc, hhor, hht, heq⟩ := coords_of_le hd hx hy (hZ.1 hpZ)
  have hpi := isPiece_of_mem hab d pc hpc
  have hyK : y ∉ K := fun h => hpY (by rw [hYK]; exact ⟨_, ⟨hx, h⟩, rfl⟩)
  obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl y hyK
  set Cs := ⋃ pc' ∈ {pc' | pc' ∈ L ∧ pc' ≠ pc}, pc'.J
  have hCs : IsClosed Cs :=
    (L.finite_toSet.subset fun pc' h => h.1).isClosed_biUnion fun pc' _ => pc'.isCompact_J.isClosed
  have htC : pc.hgt y ∉ Cs := by
    intro h
    obtain ⟨pc', ⟨hpc', hne⟩, hJ⟩ := mem_iUnion₂.1 h
    exact hne (J_eq_of_inter hab d pc' hpc' pc hpc
      ⟨_, hJ, Piece.mem_J (heights_subset_Icc V hy)⟩)
  obtain ⟨r', hr', hrC⟩ := Metric.isOpen_iff.1 hCs.isOpen_compl _ htC
  have hP := hpi.P_pos
  set ε := min (r / pc.P) r'
  have hε : 0 < ε := lt_min (div_pos hr hP) hr'
  obtain ⟨Z₀, hZ₀, hnear⟩ := exists_strip_near hZ hhor hht (heq ▸ hpZ) hε
  obtain ⟨q, hqZ₀, hqY⟩ := hmeet Z₀ hZ₀
  obtain ⟨x'', hx'', t'', ht'', hdist, rfl⟩ := hnear q hqZ₀
  have hqU := hZ.1 (hZ₀.1 hqZ₀)
  rw [hYK] at hqY
  obtain ⟨⟨x₃, y₃⟩, ⟨hx₃, hy₃⟩, he₃⟩ := hqY
  obtain ⟨pc₂, hpc₂, hxc₂, hhor₂, hht₂, heq₂⟩ := coords_of_le hd hx₃ (hKH hy₃) (he₃ ▸ hqU)
  have hpi₂ := isPiece_of_mem hab d pc₂ hpc₂
  have ht'' : t'' = pc₂.hgt y₃ :=
    (heights_eq_of_eq (Ioo_subset_Icc_self hx'') (heights_subset_Icc U ht'')
      (Ioo_subset_Icc_self hhor₂) (heights_subset_Icc U hht₂) (he₃.symm.trans heq₂)).2
  have hpp : pc₂ = pc := by
    by_contra hne
    apply hrC (show pc₂.hgt y₃ ∈ ball (pc.hgt y) r' by
      rw [mem_ball, Real.dist_eq, ← ht'']
      exact lt_of_lt_of_le hdist (min_le_right _ _))
    exact mem_iUnion₂.2 ⟨pc₂, ⟨hpc₂, hne⟩, Piece.mem_J (heights_subset_Icc V (hKH hy₃))⟩
  subst hpp
  apply hrK (show y₃ ∈ ball y r from ?_) hy₃
  rw [mem_ball, Real.dist_eq]
  have h1 : |pc₂.hgt y₃ - pc₂.hgt y| < r / pc₂.P := by
    rw [← ht'']; exact lt_of_lt_of_le hdist (min_le_left _ _)
  rw [hpi.abs_hgt_sub] at h1
  exact (div_lt_div_iff_of_pos_right hP).1 h1
