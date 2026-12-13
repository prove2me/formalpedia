-- Prove2me | solution 1 for Erdos910.Rudin.Plane.strip_arc
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:43:42.740282+00:00
-- url     : https://prove2.me/submissions/0a629c96-3845-4df6-a03d-2e85579b5860

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_c4.hex_a1.Thm_Erdos910_Rudin_Plane_end1_eq
import Theorems.hex_8e.hex_6a.Thm_Erdos910_Rudin_Plane_subset_of_isStrip
import Theorems.hex_f7.hex_b7.Thm_Erdos910_Rudin_Plane_subset_arc
import Theorems.hex_8f.hex_9c.Thm_Erdos910_Rudin_Plane_disjoint_end0_end1
import Theorems.hex_bb.hex_9c.Thm_Erdos910_Rudin_Plane_mem_closure_arc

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

theorem ends_subset (U : Section Q) : U.ends ⊆ closure U.carrier \ U.carrier :=
  union_subset inter_subset_left inter_subset_left

theorem arc_subset_carrier (W : Section Q) {y : ℝ} (hy : y ∈ heights W) : arc W y ⊆ W.carrier := by
  rw [carrier_eq]; exact image_mono (prod_mono subset_rfl (singleton_subset_iff.2 hy))

theorem isPreconnected_arc (W : Section Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    IsPreconnected (arc W y) :=
  (isPreconnected_Ioo.prod isPreconnected_singleton).image _
    ((stage W.k).emb.cont.mono (box_subset_rect W Ioo_subset_Icc_self (singleton_subset_iff.2 hy)))

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

end piece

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

theorem closure_arc_subset (W : Section Q) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    closure (arc W y) ⊆ (stage W.k).φ '' (Icc (W.i : ℝ) (W.j + 1) ×ˢ {y}) :=
  closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    ((isCompact_Icc.prod isCompact_singleton).image_of_continuousOn
      ((stage W.k).emb.cont.mono (box_subset_rect W subset_rfl (singleton_subset_iff.2 hy)))).isClosed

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
theorem solution {U V : Section Q} (hV : V.IsStrip U) {t : ℝ} (ht : t ∈ heights U)
    (h : ∃ s ∈ heights V, ∃ x ∈ Icc (V.i : ℝ) (V.j + 1), (stage V.k).φ (x, s) ∈ closure (arc U t)) :
    arc U t ⊆ V.carrier ∧
      (((stage U.k).φ ((U.i : ℝ), t) ∈ V.end0 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end1) ∨
       ((stage U.k).φ ((U.i : ℝ), t) ∈ V.end1 ∧ (stage U.k).φ ((U.j : ℝ) + 1, t) ∈ V.end0)) := by
  obtain ⟨s, hs, x, hx, hxt⟩ := h
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  obtain ⟨vi1, vij, vL⟩ := Section.bounds V
  have ht01 := heights_subset_Icc U ht
  have hs01 := heights_subset_Icc V hs
  have hinj := (stage U.k).emb.inj
  have hmidV : (stage V.k).φ ((V.i : ℝ) + 1 / 2, s) ∈ arc V s :=
    ⟨((V.i : ℝ) + 1 / 2, s), ⟨⟨by linarith, by linarith⟩, mem_singleton _⟩, rfl⟩
  have hmid := hV.1 (arc_subset_carrier V hs hmidV)
  rw [carrier_eq] at hmid
  obtain ⟨⟨x'', t''⟩, ⟨hx'', ht''⟩, he''⟩ := hmid
  have hVarc : arc V s ⊆ arc U t'' :=
    subset_arc U (isPreconnected_arc V hs01) ((arc_subset_carrier V hs).trans hV.1) ht''
      (by rw [he'']; exact hmidV) (Ioo_subset_Icc_self hx'')
  have hcl : closure (arc V s) ⊆ (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ {t''}) :=
    (closure_mono hVarc).trans (closure_arc_subset U (heights_subset_Icc U ht''))
  have htt : t'' = t := by
    obtain ⟨p1, hp1, he1⟩ := hcl (mem_closure_arc V hx hs01)
    obtain ⟨p2, hp2, he2⟩ := closure_arc_subset U ht01 hxt
    have := hinj (box_subset_rect U subset_rfl
      (singleton_subset_iff.2 (heights_subset_Icc U ht'')) hp1)
      (box_subset_rect U subset_rfl (singleton_subset_iff.2 ht01) hp2) (he1.trans he2.symm)
    have h1 : p1.2 = t'' := hp1.2
    have h2 : p2.2 = t := hp2.2
    rw [← h1, ← h2, this]
  subst htt
  refine ⟨subset_of_isStrip hV (isPreconnected_arc U ht01) (arc_subset_carrier U ht)
    ⟨_, hVarc hmidV, arc_subset_carrier V hs hmidV⟩, ?_⟩
  have key : ∀ z ∈ closure (arc V s), z ∈ V.ends →
      z = (stage U.k).φ ((U.i : ℝ), t'') ∨ z = (stage U.k).φ ((U.j : ℝ) + 1, t'') := by
    intro z hz hzE
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, rfl⟩ := hcl hz
    rw [mem_singleton_iff] at hy₀
    subst hy₀
    have hzU := (ends_subset U (hV.2 hzE)).2
    by_cases h1 : x₀ = U.i
    · left; rw [h1]
    by_cases h2 : x₀ = U.j + 1
    · right; rw [h2]
    exact absurd (arc_subset_carrier U ht ⟨_, ⟨⟨lt_of_le_of_ne hx₀.1 (Ne.symm h1),
      lt_of_le_of_ne hx₀.2 h2⟩, rfl⟩, rfl⟩) hzU
  have hp₀ : (stage V.k).φ ((V.i : ℝ), s) ∈ V.end0 := by
    rw [end0_eq]; exact ⟨((V.i : ℝ), s), ⟨mem_singleton _, hs⟩, rfl⟩
  have hp₁ : (stage V.k).φ ((V.j : ℝ) + 1, s) ∈ V.end1 := by
    rw [end1_eq]; exact ⟨((V.j : ℝ) + 1, s), ⟨mem_singleton _, hs⟩, rfl⟩
  have hc₀ := mem_closure_arc V ⟨le_rfl, by linarith⟩ hs01
  have hc₁ := mem_closure_arc V (x := (V.j : ℝ) + 1) ⟨by linarith, le_rfl⟩ hs01
  have hd := disjoint_end0_end1 V
  rcases key _ hc₀ (Or.inl hp₀) with h0 | h0 <;> rcases key _ hc₁ (Or.inr hp₁) with h1 | h1
  · exact (Set.disjoint_left.1 hd (h0 ▸ hp₀) (h1 ▸ hp₁)).elim
  · exact Or.inl ⟨h0 ▸ hp₀, h1 ▸ hp₁⟩
  · exact Or.inr ⟨h1 ▸ hp₁, h0 ▸ hp₀⟩
  · exact (Set.disjoint_left.1 hd (h0 ▸ hp₀) (h1 ▸ hp₁)).elim
