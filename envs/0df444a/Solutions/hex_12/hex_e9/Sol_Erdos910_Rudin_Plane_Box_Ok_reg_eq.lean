-- Prove2me | solution 1 for Erdos910.Rudin.Plane.Box.Ok.reg_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.526891+00:00
-- url     : https://prove2.me/submissions/3119a218-eb35-4f1f-b5e4-58bc999728e0

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq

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

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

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

theorem heights_subset_Ioo : heights U ⊆ Ioo 0 1 := fun _ hy => (Islice_subset_orect _ _ hy).2

theorem heights_subset_Icc : heights U ⊆ Icc 0 1 :=
  (heights_subset_Ioo U).trans Ioo_subset_Icc_self

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem I_inter_links :
    Q.I ∩ U.links = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  rw [I_eq U.k, Section.links_eq, ← (stage U.k).emb.inj.image_inter (Islice_subset_rect _ _)
    (box_subset_rect U subset_rfl subset_rfl)]
  congr 1
  ext ⟨x, y⟩
  exact ⟨fun h => ⟨h.2.1, (mem_Islice_iff U h.2.1).1 h.1⟩,
    fun h => ⟨(mem_Islice_iff U h.1).2 h.2, h.1, heights_subset_Icc U h.2⟩⟩

end heights

end Plane

end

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

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem phi_inj_U {x y x' y' : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (hx' : x' ∈ Icc (U.i : ℝ) (U.j + 1)) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) = (stage U.k).φ (x', y')) : x = x' ∧ y = y' := by
  have := (stage U.k).emb.inj (mem_rect_U U hx hy) (mem_rect_U U hx' hy') h
  simpa only [Prod.mk.injEq] using this

theorem mem_heights_of_I {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : (stage U.k).φ (x, y) ∈ Q.I) : y ∈ heights U := by
  have hl : (stage U.k).φ (x, y) ∈ U.links := by
    rw [Section.links_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := ⟨h, hl⟩
  rw [I_inter_links] at this
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩ := this
  have := phi_inj_U U hx' (heights_subset_Icc U hy') hx hy he
  rw [← this.2]; exact hy'

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

/-- An open window in the chart of `U`. -/
theorem isOpen_window {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) {O : Set ℝ}
    (hO : IsOpen O) : IsOpen ((stage U.k).φ '' (Ioo x₁ x₂ ×ˢ (O ∩ Ioo 0 1))) :=
  (stage U.k).emb.isOpen _ (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩)
    (isOpen_Ioo.prod (hO.inter isOpen_Ioo))

theorem L_ge_U : (U.j : ℝ) + 2 ≤ (stage U.k).L := (Section.bounds U).2.2

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.a_mem_prime (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Ioo (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.reg_subset (h : β.Ok U) : β.reg U ⊆ U.carrier := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact mem_carrier_of U (h.a_mem_prime (Ioo_subset_Icc_self hx)) (h.2.2.2.1 hy)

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
open Erdos910.Rudin.Plane.Box
variable (U : Section Q) (β : Box)
variable {U β}
theorem solution (h : β.Ok U) : ∃ O, IsOpen O ∧ β.reg U = Q.I ∩ O := by
  have hL := L_ge_U U
  obtain ⟨hi1, -, -⟩ := Section.bounds U
  choose! ε hε hεC using h.2.2.2.2
  set O := ⋃ y ∈ β.C, (stage U.k).φ '' (Ioo β.a β.b ×ˢ (Ioo (y - ε y) (y + ε y) ∩ Ioo 0 1))
  refine ⟨O, isOpen_biUnion fun y _ => isOpen_window U (by linarith [h.1])
    (by linarith [h.2.2.1]) isOpen_Ioo, Subset.antisymm (fun q hq => ⟨?_, ?_⟩) ?_⟩
  · exact (h.reg_subset hq).1
  · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hq
    refine mem_biUnion hy ⟨(x, y), ⟨hx, ⟨by linarith [hε y hy], by linarith [hε y hy]⟩,
      heights_subset_Ioo U (h.2.2.2.1 hy)⟩, rfl⟩
  · rintro q ⟨hqI, hqO⟩
    obtain ⟨y, hy, ⟨x', y'⟩, ⟨hx', hy'1, hy'2⟩, rfl⟩ := mem_iUnion₂.1 hqO
    have hx'U := h.a_mem (Ioo_subset_Icc_self hx')
    have hy'H := mem_heights_of_I U hx'U (Ioo_subset_Icc_self hy'2) hqI
    refine ⟨(x', y'), ⟨hx', hεC y hy y' hy'H ?_⟩, rfl⟩
    rw [abs_lt]; constructor <;> linarith [hy'1.1, hy'1.2]
