-- Prove2me | solution 1 for Erdos910.Rudin.Plane.resolve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:40:02.659787+00:00
-- url     : https://prove2.me/submissions/29599041-685d-47ba-a50c-2bc9f17af013

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_e1.hex_f1.Def_Rudin_Continuum_Boxes
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_46.hex_8a.Thm_Erdos910_Rudin_Chains_approx_noInterval
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_12.hex_e9.Thm_Erdos910_Rudin_Plane_Box_Ok_reg_eq
import Theorems.hex_9d.hex_bc.Thm_Erdos910_Rudin_Plane_seg_side
import Theorems.hex_bf.hex_dd.Thm_Erdos910_Rudin_Plane_near_e0
import Theorems.hex_48.hex_c4.Thm_Erdos910_Rudin_Plane_near_e1

section
open Set Metric Topology Fin.CommRing

namespace Erdos910.Rudin

noncomputable section

namespace Chains

theorem InRun.good_left {L m : ℕ} {x x' : ℝ} (h : InRun L m x x') : Good L m x :=
  h.imp And.left And.left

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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

theorem Islice_indep {s : ℕ} {x x' y : ℝ} (hxx : InRun (stages S₀ s).L (stages S₀ s).m x x')
    (h : (x, y) ∈ Islice S₀ s) : (x', y) ∈ Islice S₀ s :=
  mem_iInter.2 fun d => approx_indep S₀ d s x x' y hxx (mem_iInter.1 h d)

theorem Islice_noInterval {s : ℕ} {x y₁ y₂ : ℝ} (hx : Good (stages S₀ s).L (stages S₀ s).m x)
    (h : ∀ y ∈ Icc y₁ y₂, (x, y) ∈ Islice S₀ s) : y₂ ≤ y₁ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hlt) (show (1 / 6 : ℝ) < 1 by norm_num)
  have := approx_noInterval S₀ d s x y₁ y₂ hx fun y hy => mem_iInter.1 (h y hy) d
  linarith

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

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

theorem isTotallyDisconnected_heights : IsTotallyDisconnected (heights U) := by
  obtain ⟨-, hij, -⟩ := Section.bounds U
  have hiX : (U.i : ℝ) ∈ Icc (U.i : ℝ) (U.j + 1) := ⟨le_rfl, by linarith⟩
  intro t hts htc y₁ hy₁ y₂ hy₂
  have hgood := (Section.inRun U hiX hiX).good_left
  have hno : ∀ a ∈ t, ∀ b ∈ t, a ≤ b → b ≤ a := fun a ha b hb hab =>
    Islice_noInterval _ hgood fun y hy => hts (htc.Icc_subset ha hb hy)
  rcases le_total y₁ y₂ with h | h
  · exact le_antisymm h (hno _ hy₁ _ hy₂ h)
  · exact le_antisymm (hno _ hy₂ _ hy₁ h) h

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

theorem mem_rect_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) :
    (x, y) ∈ rect (stage U.k).L :=
  box_subset_rect U (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy)
    ⟨mem_singleton _, mem_singleton _⟩

theorem mem_I_of_heights {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ Q.I := by
  have : (stage U.k).φ (x, y) ∈ Q.I ∩ U.links := by
    rw [I_inter_links]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  exact this.1

theorem mem_carrier_of {x y : ℝ} (hx : x ∈ Ioo (U.i : ℝ) (U.j + 1)) (hy : y ∈ heights U) :
    (stage U.k).φ (x, y) ∈ U.carrier := by
  rw [carrier_eq]; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

theorem exists_not_mem_heights {s t : ℝ} (hst : s < t) : ∃ c ∈ Ioo s t, c ∉ heights U := by
  by_contra h
  push Not at h
  have := isTotallyDisconnected_heights U (Ioo s t) h isPreconnected_Ioo
  have hs : (s + (t - s) / 3) ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have ht : (s + 2 * (t - s) / 3) ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have := this hs ht
  linarith

theorem relOpen_heights : RelOpen U (heights U) :=
  ⟨subset_rfl, fun _ _ => ⟨1, one_pos, fun _ h _ => h⟩⟩

variable {U} in
theorem RelOpen.inter_Ioo {C : Set ℝ} (hC : RelOpen U C) (c d : ℝ) :
    RelOpen U (C ∩ Ioo c d) := by
  refine ⟨inter_subset_left.trans hC.1, fun y hy => ?_⟩
  obtain ⟨ε, hε, h⟩ := hC.2 y hy.1
  refine ⟨min ε (min (y - c) (d - y)), lt_min hε (lt_min (by linarith [hy.2.1])
    (by linarith [hy.2.2])), fun y' hy' h' => ⟨h y' hy' (lt_of_lt_of_le h' (min_le_left _ _)), ?_⟩⟩
  have h1 := lt_of_lt_of_le h' (min_le_right _ _)
  rw [abs_lt] at h1
  exact ⟨by linarith [min_le_left (y - c) (d - y), h1.1], by
    linarith [min_le_right (y - c) (d - y), h1.2]⟩

variable {U} in
theorem RelOpen.mono_heights {C : Set ℝ} (hC : RelOpen U C) {y : ℝ} (hy : y ∈ C) :
    ∃ ε > 0, heights U ∩ Ioo (y - ε) (y + ε) ⊆ C := by
  obtain ⟨ε, hε, h⟩ := hC.2 y hy
  exact ⟨ε, hε, fun y' hy' => h y' hy'.1 (by rw [abs_lt]; constructor <;> linarith [hy'.2.1, hy'.2.2])⟩

/-- A small neighbourhood of a height which is closed and open in `H`. -/
theorem exists_clopen_nbhd (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c d, c ∈ Ioo (y - ε) y ∧ d ∈ Ioo y (y + ε) ∧ c ∉ heights U ∧ d ∉ heights U := by
  obtain ⟨c, hc, hcH⟩ := exists_not_mem_heights U (show y - ε < y by linarith)
  obtain ⟨d, hd, hdH⟩ := exists_not_mem_heights U (show y < y + ε by linarith)
  exact ⟨c, d, hc, hd, hcH, hdH⟩

theorem isClosed_heights_inter {c d : ℝ} (hc : c ∉ heights U) (hd : d ∉ heights U) :
    IsClosed (heights U ∩ Ioo c d) := by
  have : heights U ∩ Ioo c d = heights U ∩ Icc c d := by
    ext t
    refine ⟨fun h => ⟨h.1, Ioo_subset_Icc_self h.2⟩, fun h => ⟨h.1, ?_, ?_⟩⟩
    · exact lt_of_le_of_ne h.2.1 fun he => hc (he ▸ h.1)
    · exact lt_of_le_of_ne h.2.2 fun he => hd (he.symm ▸ h.1)
  rw [this]; exact (isCompact_heights U).isClosed.inter isClosed_Icc

/-- Continuity of the chart of `U`, in the form used below. -/
theorem cont_U {x y : ℝ} (hx : x ∈ Icc (U.i : ℝ) (U.j + 1)) (hy : y ∈ Icc (0 : ℝ) 1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ δ > 0, ∀ x' y', x' ∈ Icc (U.i : ℝ) (U.j + 1) → y' ∈ Icc (0 : ℝ) 1 →
      |x' - x| < δ → |y' - y| < δ →
      dist ((stage U.k).φ (x', y')) ((stage U.k).φ (x, y)) < ρ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ (mem_rect_U U hx hy) ρ hρ
  refine ⟨δ, hδ, fun x' y' hx' hy' h1 h2 => h _ (mem_rect_U U hx' hy') ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt h1 h2

/-- An open window in the chart of `U`. -/
theorem isOpen_window {x₁ x₂ : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) {O : Set ℝ}
    (hO : IsOpen O) : IsOpen ((stage U.k).φ '' (Ioo x₁ x₂ ×ˢ (O ∩ Ioo 0 1))) :=
  (stage U.k).emb.isOpen _ (fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩)
    (isOpen_Ioo.prod (hO.inter isOpen_Ioo))

theorem L_ge_U : (U.j : ℝ) + 2 ≤ (stage U.k).L := (Section.bounds U).2.2

theorem win_rect {x₁ x₂ x y : ℝ} (h1 : 0 ≤ x₁) (h2 : x₂ ≤ (stage U.k).L) (hx : x ∈ Ioo x₁ x₂)
    (hy : y ∈ Ioo (0 : ℝ) 1) : (x, y) ∈ rect (stage U.k).L :=
  ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy.1.le, hy.2.le⟩

theorem mem_closure_inter_open {X O : Set E} {z : E} (hz : z ∈ closure X) (hO : IsOpen O)
    (hzO : z ∈ O) : z ∈ closure (X ∩ O) := by
  rw [_root_.mem_closure_iff] at hz ⊢
  intro o ho hzo
  obtain ⟨w, ⟨hwo, hwO⟩, hwX⟩ := hz (o ∩ O) (ho.inter hO) ⟨hzo, hzO⟩
  exact ⟨w, hwo, hwX, hwO⟩

theorem exists_far_finite {F : Set ℝ} (hF : F.Finite) {y : ℝ} (hy : y ∉ F) :
    ∃ ε > 0, ∀ t, |t - y| < ε → t ∉ F := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl y hy
  exact ⟨ε, hε, fun t ht => h (by rw [mem_ball, Real.dist_eq]; exact ht)⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

theorem Ok.a_mem (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Icc (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.a_mem_prime (h : β.Ok U) {x : ℝ} (hx : x ∈ Icc β.a β.b) : x ∈ Ioo (U.i : ℝ) (U.j + 1) :=
  ⟨by linarith [h.1, hx.1], by linarith [h.2.2.1, hx.2]⟩

theorem Ok.y_mem (h : β.Ok U) {y : ℝ} (hy : y ∈ β.C) : y ∈ Icc (0 : ℝ) 1 :=
  heights_subset_Icc U (h.2.2.2.1 hy)

theorem Ok.reg_subset (h : β.Ok U) : β.reg U ⊆ U.carrier := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact mem_carrier_of U (h.a_mem_prime (Ioo_subset_Icc_self hx)) (h.2.2.2.1 hy)

theorem Ok.e0_subset (h : β.Ok U) : β.e0 U ⊆ closure (β.reg U) := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [mem_singleton_iff] at hx
  subst hx
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc β.a β.b) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (h.a_mem ht) (h.y_mem hy))
  have hab := h.2.1
  have hmem : β.a ∈ closure (Ioo β.a β.b) := by
    rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  · exact (hcont β.a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self

theorem Ok.e1_subset (h : β.Ok U) : β.e1 U ⊆ closure (β.reg U) := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  rw [mem_singleton_iff] at hx
  subst hx
  have hcont : ContinuousOn (fun t : ℝ => (stage U.k).φ (t, y)) (Icc β.a β.b) :=
    (stage U.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => mem_rect_U U (h.a_mem ht) (h.y_mem hy))
  have hab := h.2.1
  have hmem : β.b ∈ closure (Ioo β.a β.b) := by
    rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩
  refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
    (f := fun t : ℝ => (stage U.k).φ (t, y)) ?_ hmem)
  · rintro _ ⟨t, ht, rfl⟩; exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  · exact (hcont β.b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

/-- A neighbourhood of a point of a box in which `S` does not meet the box. -/
theorem exists_S_free (hSc : IsClosed S) (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b)
    (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) :
    ∃ δ > 0, ∀ x' ∈ Icc β.a β.b, ∀ y' ∈ heights U, |x' - x| < δ → |y' - y| < δ →
      (stage U.k).φ (x', y') ∉ S := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun x' hx' y' hy' h1 h2 => hball (h x' y' (hβ.a_mem hx')
    (heights_subset_Icc U hy') h1 h2)⟩

/-- The value of a point near which the chart stays in an open set. -/
theorem exists_stay (hβ : β.Ok U) {x y : ℝ} (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) {O : Set E}
    (hO : IsOpen O) (hq : (stage U.k).φ (x, y) ∈ O) :
    ∃ δ > 0, ∀ y' ∈ Icc (0 : ℝ) 1, |y' - y| < δ → (stage U.k).φ (x, y') ∈ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO _ hq
  obtain ⟨δ, hδ, h⟩ := cont_U U (hβ.a_mem hx) (hβ.y_mem hy) hρ
  exact ⟨δ, hδ, fun y' hy' h2 => hball (h x y' (hβ.a_mem hx) hy' (by simpa using hδ) h2)⟩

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
variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}
theorem solution (hSc : IsClosed S) (hβ : β.Ok U) (hG : GB U S β) {x y : ℝ}
    (hx : x ∈ Icc β.a β.b) (hy : y ∈ β.C) (hq : (stage U.k).φ (x, y) ∉ S) {F : Set ℝ}
    (hF : F.Finite) (hyF : y ∉ F) :
    ∃ β' : Box, β'.Ok U ∧ GB U S β' ∧ IsClosed β'.C ∧ y ∈ β'.C ∧ β'.C ⊆ β.C ∧
      Disjoint β'.C F ∧ β.a ≤ β'.a ∧ β'.b ≤ β.b ∧ x ∉ Icc β'.a β'.b := by
  obtain ⟨hSe, A', B', hsp⟩ := hG
  have hβ' := hβ
  obtain ⟨hab0, hab, hb0, hC⟩ := hβ'
  have hi1 := (Section.bounds U).1
  have hL := L_ge_U U
  have hy01 := heights_subset_Ioo U (hC.1 hy)
  obtain ⟨δ₀, hδ₀, hfree⟩ := exists_S_free hSc hβ hx hy hq
  set δ := min δ₀ ((β.b - β.a) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδ1 : δ ≤ δ₀ := min_le_left _ _
  set s₁ := max β.a (x - δ) with hs₁def
  set s₂ := min β.b (x + δ) with hs₂def
  have hs₁ : β.a ≤ s₁ := le_max_left _ _
  have hs₁' : x - δ ≤ s₁ := le_max_right _ _
  have hs₂ : s₂ ≤ β.b := min_le_left _ _
  have hs₂' : s₂ ≤ x + δ := min_le_right _ _
  have hs₁x : s₁ ≤ x := max_le hx.1 (by linarith)
  have hxs₂ : x ≤ s₂ := le_min hx.2 (by linarith)
  have hs12 : s₁ < s₂ :=
    max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have hsegS : ∀ y' ∈ β.C, |y' - y| < δ → ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∉ S :=
    fun y' hy' hyy x' hx' => hfree x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ y' (hC.1 hy')
      (by rw [abs_lt]; constructor <;> linarith [hx'.1, hx'.2]) (lt_of_lt_of_le hyy hδ1)
  have hside : ∀ y' ∈ β.C, |y' - y| < δ →
      (∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∈ A') ∨
        (∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', y') ∈ B') :=
    fun y' hy' hyy => seg_side hβ hsp hy' hs₁ hs₂ (hsegS y' hy' hyy)
  set x₀ := (s₁ + s₂) / 2 with hx₀def
  have hx₀ : x₀ ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
  have hx₀I : x₀ ∈ Icc β.a β.b := ⟨by linarith, by linarith⟩
  have hsp' := hsp
  obtain ⟨hAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hsp'
  have hA'S : ∀ w ∈ A', w ∉ S := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inl hw
    exact this.2
  have hB'S : ∀ w ∈ B', w ∉ S := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hw
    exact this.2
  have hA'R : ∀ w ∈ A', w ∈ β.reg U := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inl hw
    exact this.1
  have hB'R : ∀ w ∈ B', w ∈ β.reg U := fun w hw => by
    have : w ∈ β.reg U \ S := by rw [hAB]; exact Or.inr hw
    exact this.1
  obtain ⟨εC, hεC, hεCs⟩ := hC.mono_heights hy
  obtain ⟨εF, hεF, hεFs⟩ := exists_far_finite hF hyF
  -- the new heights, given a neighbourhood size
  have mkC : ∀ ε, 0 < ε → ε ≤ min δ (min εC εF) → ∃ c d, c ∈ Ioo (y - ε) y ∧ d ∈ Ioo y (y + ε) ∧
      c ∉ heights U ∧ d ∉ heights U ∧ heights U ∩ Ioo c d ⊆ β.C ∧
      Disjoint (heights U ∩ Ioo c d) F ∧
      ∀ t ∈ heights U ∩ Ioo c d, t ∈ β.C ∧ |t - y| < ε := by
    intro ε hε hεle
    have hε1 : ε ≤ εC := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε2 : ε ≤ εF := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨c, d, hc, hd', hcH, hdH⟩ := exists_clopen_nbhd U y hε
    have hnear : ∀ t ∈ heights U ∩ Ioo c d, |t - y| < ε := fun t ht => by
      rw [abs_lt]; constructor <;> linarith [ht.2.1, ht.2.2, hc.1, hd'.2]
    have hsubC : heights U ∩ Ioo c d ⊆ β.C := fun t ht =>
      hεCs ⟨ht.1, by linarith [(abs_lt.1 (hnear t ht)).1], by linarith [(abs_lt.1 (hnear t ht)).2]⟩
    refine ⟨c, d, hc, hd', hcH, hdH, hsubC, Set.disjoint_left.2 fun t ht htF =>
      hεFs t (lt_of_lt_of_le (hnear t ht) hε2) htF, fun t ht => ⟨hsubC ht, hnear t ht⟩⟩
  rcases hside y hy (by simpa using hδ) with hsA | hsB
  · -- the segment through `q` lies in `A'`: cut it off on the right of `q`
    have hxb : x < β.b := by
      rcases lt_or_eq_of_le hx.2 with h | h
      · exact h
      exfalso
      obtain ⟨η, hη, hnear⟩ := near_e1 hSc hβ hSe hsp hy
      have hs₂b : s₂ = β.b := by rw [hs₂def, h]; exact min_eq_left (by linarith)
      set x' := (max s₁ (β.b - η) + β.b) / 2 with hx'def
      have hm1 : s₁ ≤ max s₁ (β.b - η) := le_max_left _ _
      have hm2 : β.b - η ≤ max s₁ (β.b - η) := le_max_right _ _
      have hm3 : max s₁ (β.b - η) < β.b := max_lt (by linarith) (by linarith)
      exact Set.disjoint_left.1 hd (hsA x' ⟨by linarith, by linarith⟩)
        (hnear x' ⟨by linarith, by linarith⟩ y hy (by simpa using hη))
    have hφA : (stage U.k).φ (x₀, y) ∈ OA := by
      have := hsA x₀ hx₀; rw [hA] at this; exact this.2
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOA hφA
    set ε := min (min δ (min εC εF)) δ'
    have hε : 0 < ε := lt_min (lt_min hδ (lt_min hεC hεF)) hδ'
    obtain ⟨c, d, hc, hd', hcH, hdH, hsubC, hdisF, hnear⟩ := mkC ε hε (min_le_left _ _)
    set C' := heights U ∩ Ioo c d
    have hxs : x < s₂ := lt_min hxb (by linarith)
    set a' := (x + s₂) / 2 with ha'def
    have ha' : a' ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
    -- on the new heights, the segment lies in `A'`
    have hCA : ∀ t ∈ C', ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', t) ∈ A' := by
      intro t ht x' hx'
      obtain ⟨htC, htn⟩ := hnear t ht
      have h1' : |t - y| < δ := lt_of_lt_of_le htn ((min_le_left _ _).trans (min_le_left _ _))
      have h2' : |t - y| < δ' := lt_of_lt_of_le htn (min_le_right _ _)
      have hA₀ : (stage U.k).φ (x₀, t) ∈ A' := by
        rw [hA]; exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) ht.1, hstay t (hβ.y_mem htC) h2'⟩
      rcases hside t htC h1' with h | h
      · exact h x' hx'
      · exact absurd (h x₀ hx₀) (Set.disjoint_left.1 hd hA₀)
    have hβ'ok : (⟨a', β.b, C'⟩ : Box).Ok U :=
      ⟨by linarith, by linarith, hb0, (relOpen_heights U).inter_Ioo c d⟩
    have hregsub : (⟨a', β.b, C'⟩ : Box).reg U ⊆ β.reg U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨⟨by linarith [hx'.1], hx'.2⟩, hsubC ht⟩, rfl⟩
    have he0A : (⟨a', β.b, C'⟩ : Box).e0 U ⊆ A' := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx'
      subst hx'
      exact hCA t ht a' ha'
    have he1 : (⟨a', β.b, C'⟩ : Box).e1 U ⊆ β.e1 U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨hx', hsubC ht⟩, rfl⟩
    obtain ⟨O', hO', hreg'⟩ := hβ'ok.reg_eq
    refine ⟨⟨a', β.b, C'⟩, hβ'ok, ⟨?_, A' ∩ (⟨a', β.b, C'⟩ : Box).reg U,
      B' ∩ (⟨a', β.b, C'⟩ : Box).reg U, ?_, ?_, ⟨OA ∩ O', hOA.inter hO', ?_⟩,
      ⟨OB ∩ O', hOB.inter hO', ?_⟩, ?_, ?_⟩, isClosed_heights_inter U hcH hdH,
      ⟨hy01 |> fun _ => hC.1 hy, hc.2, hd'.1⟩, hsubC, hdisF, by linarith, le_rfl, ?_⟩
    · rw [Set.disjoint_left]
      rintro w hwS (hw | hw)
      · exact hA'S w (he0A hw) hwS
      · exact Set.disjoint_left.1 hSe hwS (Or.inr (he1 hw))
    · ext w
      constructor
      · rintro ⟨hw, hwS⟩
        have : w ∈ β.reg U \ S := ⟨hregsub hw, hwS⟩
        rw [hAB] at this
        rcases this with h | h
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr ⟨h, hw⟩
      · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
        · exact ⟨hw, hA'S w h⟩
        · exact ⟨hw, hB'S w h⟩
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left hd
    · rw [hreg', hA]; ext w; simp only [mem_inter_iff]; tauto
    · rw [hreg', hB]; ext w; simp only [mem_inter_iff]; tauto
    · intro z hz
      have hzA := he0A hz
      have hzO : z ∈ OA := by rw [hA] at hzA; exact hzA.2
      refine closure_mono ?_ (mem_closure_inter_open (hβ'ok.e0_subset hz) hOA hzO)
      rintro w ⟨hwR, hwO⟩
      refine ⟨?_, hwR⟩
      rw [hA]; exact ⟨(hβ'ok.reg_subset hwR).1, hwO⟩
    · intro z hz
      have hz1 := h1 (he1 hz)
      obtain ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩ := hz
      rw [mem_singleton_iff] at hx'
      subst hx'
      set G := (stage U.k).φ '' (Ioo a' (β.b + 1 / 2) ×ˢ (Ioo c d ∩ Ioo 0 1))
      have hG : IsOpen G := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
      have hzG : (stage U.k).φ (β.b, t) ∈ G :=
        ⟨(β.b, t), ⟨⟨by linarith, by linarith⟩, ht.2, heights_subset_Ioo U ht.1⟩, rfl⟩
      refine closure_mono ?_ (mem_closure_inter_open hz1 hG hzG)
      rintro w ⟨hwB, hwG⟩
      refine ⟨hwB, ?_⟩
      obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hB'R w hwB
      obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwG
      have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
        (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨(x₂, y₂), ⟨⟨hx₂.1, hx₁.2⟩, hC.1 hy₁, hy₂⟩, rfl⟩
    · intro h; linarith [h.1]
  · -- the segment through `q` lies in `B'`: cut it off on the left of `q`
    have hxa : β.a < x := by
      rcases lt_or_eq_of_le hx.1 with h | h
      · exact h
      exfalso
      obtain ⟨η, hη, hnear⟩ := near_e0 hSc hβ hSe hsp hy
      have hs₁a : s₁ = β.a := by rw [hs₁def, ← h]; exact max_eq_left (by linarith)
      set x' := (min s₂ (β.a + η) + β.a) / 2 with hx'def
      have hm1 : min s₂ (β.a + η) ≤ s₂ := min_le_left _ _
      have hm2 : min s₂ (β.a + η) ≤ β.a + η := min_le_right _ _
      have hm3 : β.a < min s₂ (β.a + η) := lt_min (by linarith) (by linarith)
      exact Set.disjoint_left.1 hd (hnear x' ⟨by linarith, by linarith⟩ y hy (by simpa using hη))
        (hsB x' ⟨by linarith, by linarith⟩)
    have hφB : (stage U.k).φ (x₀, y) ∈ OB := by
      have := hsB x₀ hx₀; rw [hB] at this; exact this.2
    obtain ⟨δ', hδ', hstay⟩ := exists_stay hβ hx₀I hy hOB hφB
    set ε := min (min δ (min εC εF)) δ'
    have hε : 0 < ε := lt_min (lt_min hδ (lt_min hεC hεF)) hδ'
    obtain ⟨c, d, hc, hd', hcH, hdH, hsubC, hdisF, hnear⟩ := mkC ε hε (min_le_left _ _)
    set C' := heights U ∩ Ioo c d
    have hxs : s₁ < x := max_lt hxa (by linarith)
    set b' := (s₁ + x) / 2 with hb'def
    have hb' : b' ∈ Ioo s₁ s₂ := ⟨by linarith, by linarith⟩
    have hCB : ∀ t ∈ C', ∀ x' ∈ Ioo s₁ s₂, (stage U.k).φ (x', t) ∈ B' := by
      intro t ht x' hx'
      obtain ⟨htC, htn⟩ := hnear t ht
      have h1' : |t - y| < δ := lt_of_lt_of_le htn ((min_le_left _ _).trans (min_le_left _ _))
      have h2' : |t - y| < δ' := lt_of_lt_of_le htn (min_le_right _ _)
      have hB₀ : (stage U.k).φ (x₀, t) ∈ B' := by
        rw [hB]; exact ⟨mem_I_of_heights U (hβ.a_mem hx₀I) ht.1, hstay t (hβ.y_mem htC) h2'⟩
      rcases hside t htC h1' with h | h
      · exact absurd hB₀ (Set.disjoint_left.1 hd (h x₀ hx₀))
      · exact h x' hx'
    have hβ'ok : (⟨β.a, b', C'⟩ : Box).Ok U :=
      ⟨hab0, by linarith, by linarith, (relOpen_heights U).inter_Ioo c d⟩
    have hregsub : (⟨β.a, b', C'⟩ : Box).reg U ⊆ β.reg U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨⟨hx'.1, by linarith [hx'.2]⟩, hsubC ht⟩, rfl⟩
    have he1B : (⟨β.a, b', C'⟩ : Box).e1 U ⊆ B' := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      rw [mem_singleton_iff] at hx'
      subst hx'
      exact hCB t ht b' hb'
    have he0 : (⟨β.a, b', C'⟩ : Box).e0 U ⊆ β.e0 U := by
      rintro _ ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩
      exact ⟨(x', t), ⟨hx', hsubC ht⟩, rfl⟩
    obtain ⟨O', hO', hreg'⟩ := hβ'ok.reg_eq
    refine ⟨⟨β.a, b', C'⟩, hβ'ok, ⟨?_, A' ∩ (⟨β.a, b', C'⟩ : Box).reg U,
      B' ∩ (⟨β.a, b', C'⟩ : Box).reg U, ?_, ?_, ⟨OA ∩ O', hOA.inter hO', ?_⟩,
      ⟨OB ∩ O', hOB.inter hO', ?_⟩, ?_, ?_⟩, isClosed_heights_inter U hcH hdH,
      ⟨hC.1 hy, hc.2, hd'.1⟩, hsubC, hdisF, le_rfl, by linarith, ?_⟩
    · rw [Set.disjoint_left]
      rintro w hwS (hw | hw)
      · exact Set.disjoint_left.1 hSe hwS (Or.inl (he0 hw))
      · exact hB'S w (he1B hw) hwS
    · ext w
      constructor
      · rintro ⟨hw, hwS⟩
        have : w ∈ β.reg U \ S := ⟨hregsub hw, hwS⟩
        rw [hAB] at this
        rcases this with h | h
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr ⟨h, hw⟩
      · rintro (⟨h, hw⟩ | ⟨h, hw⟩)
        · exact ⟨hw, hA'S w h⟩
        · exact ⟨hw, hB'S w h⟩
    · exact Set.disjoint_of_subset inter_subset_left inter_subset_left hd
    · rw [hreg', hA]; ext w; simp only [mem_inter_iff]; tauto
    · rw [hreg', hB]; ext w; simp only [mem_inter_iff]; tauto
    · intro z hz
      have hz0 := h0 (he0 hz)
      obtain ⟨⟨x', t⟩, ⟨hx', ht⟩, rfl⟩ := hz
      rw [mem_singleton_iff] at hx'
      subst hx'
      set G := (stage U.k).φ '' (Ioo (β.a - 1 / 2) b' ×ˢ (Ioo c d ∩ Ioo 0 1))
      have hG : IsOpen G := isOpen_window U (by linarith) (by linarith) isOpen_Ioo
      have hzG : (stage U.k).φ (β.a, t) ∈ G :=
        ⟨(β.a, t), ⟨⟨by linarith, by linarith⟩, ht.2, heights_subset_Ioo U ht.1⟩, rfl⟩
      refine closure_mono ?_ (mem_closure_inter_open hz0 hG hzG)
      rintro w ⟨hwA, hwG⟩
      refine ⟨hwA, ?_⟩
      obtain ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ := hA'R w hwA
      obtain ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂, hy₂'⟩, he⟩ := hwG
      have := (stage U.k).emb.inj (win_rect U (by linarith) (by linarith) hx₂ hy₂')
        (mem_rect_U U (hβ.a_mem (Ioo_subset_Icc_self hx₁)) (hβ.y_mem hy₁)) he
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨(x₂, y₂), ⟨⟨hx₁.1, hx₂.2⟩, hC.1 hy₁, hy₂⟩, rfl⟩
    · intro z hz
      have hzB := he1B hz
      have hzO : z ∈ OB := by rw [hB] at hzB; exact hzB.2
      refine closure_mono ?_ (mem_closure_inter_open (hβ'ok.e1_subset hz) hOB hzO)
      rintro w ⟨hwR, hwO⟩
      refine ⟨?_, hwR⟩
      rw [hB]; exact ⟨(hβ'ok.reg_subset hwR).1, hwO⟩
    · intro h; linarith [h.2]
