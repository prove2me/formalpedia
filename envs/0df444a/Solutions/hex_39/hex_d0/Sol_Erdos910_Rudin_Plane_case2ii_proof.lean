-- Prove2me | solution 1 for Erdos910.Rudin.Plane.case2ii_proof
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:50:42.541767+00:00
-- url     : https://prove2.me/submissions/4c185aa8-7613-4aa6-b1c5-2559f22d8256

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ba.hex_f2.Def_Rudin_Continuum_Case2Tools
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_b5.hex_6c.Thm_Erdos910_Rudin_Plane_I_eq
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_db.hex_c8.Thm_Erdos910_Rudin_Plane_end0_eq
import Theorems.hex_dd.hex_33.Thm_Erdos910_Rudin_Plane_inter_closure_eq
import Theorems.hex_e3.hex_74.Thm_Erdos910_Rudin_Plane_G_inter_nonempty
import Theorems.hex_4b.hex_3c.Thm_Erdos910_Rudin_Plane_strip_heights
import Theorems.hex_88.hex_63.Thm_Erdos910_Rudin_Plane_exists_strip_near
import Theorems.hex_24.hex_44.Thm_Erdos910_Rudin_Plane_mem_G_of_ends
import Theorems.hex_91.hex_93.Thm_Erdos910_Rudin_Plane_mem_G_of_isBlock
import Theorems.hex_2f.hex_8a.Thm_Erdos910_Rudin_Plane_lemma2
import Theorems.hex_3b.hex_5e.Thm_Erdos910_Rudin_Plane_mem_closure_of_seg
import Theorems.hex_27.hex_b7.Thm_Erdos910_Rudin_exit_point
import Theorems.hex_7d.hex_1f.Thm_Erdos910_Rudin_Plane_cross_or_arc
import Theorems.hex_c4.hex_37.Thm_Erdos910_Rudin_Plane_block_of_seg
import Theorems.hex_c7.hex_0b.Thm_Erdos910_Rudin_Plane_isSeparator_inter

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

namespace RudinSeq.Section

variable {E : Type} [MetricSpace E] {Q : RudinSeq E}

theorem IsStrip.refl (U : Section Q) : U.IsStrip U := ⟨subset_rfl, subset_rfl⟩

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

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

section exit

variable {X : Type} [TopologicalSpace X]

end exit

section sep

variable {X : Type} [TopologicalSpace X]

end sep

namespace Plane

open Chains
open RudinSeq (Section)

theorem Cross.symm {Y U : Section Q} {P P' : Set E} (h : Cross Y U P P') : Cross Y U P' P := by
  obtain ⟨t, ht, x₁, x₂, h1, h12, h2, hc, hs⟩ := h
  exact ⟨t, ht, x₁, x₂, h1, h12, h2, hc.symm, hs⟩

theorem cont_seg (Y : Section Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {s : Set ℝ}
    (hs : s ⊆ Icc (Y.i : ℝ) (Y.j + 1)) : ContinuousOn (fun x => (stage Y.k).φ (x, t)) s :=
  (stage Y.k).emb.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => mem_rect_U Y (hs hx) ht)

/-- **A block across a crossing.** -/
theorem block_cross {D F OD OF : Set E} (hOD : IsOpen OD) (hD : D = Q.I ∩ OD) (hOF : IsOpen OF)
    (hF : F = Q.I ∩ OF) {Y U : Section Q} (hc : Cross Y U D F) :
    ∃ V Z : Section Q, Z.IsStrip Y ∧ V.IsBlock Z ∧ V.carrier ⊆ U.carrier ∧
      ((V.end0 ⊆ D ∧ V.end1 ⊆ F) ∨ (V.end0 ⊆ F ∧ V.end1 ⊆ D)) := by
  obtain ⟨t, ht, x₁, x₂, h1, h12, h2, hcol | hcol, hseg⟩ := hc
  · exact block_of_seg hOD hD hOF hF ht h1 h12 h2 hcol.1 hcol.2 hseg
  · obtain ⟨V, Z, hZ, hVZ, hVU, hends⟩ := block_of_seg hOF hF hOD hD ht h1 h12 h2 hcol.1 hcol.2 hseg
    exact ⟨V, Z, hZ, hVZ, hVU, hends.symm⟩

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

theorem IsBlock.carrier_subset {V Z : Section Q} (h : V.IsBlock Z) : V.carrier ⊆ Z.carrier := by
  obtain ⟨hk, hi, hj⟩ := h
  refine inter_subset_inter_right _ (interior_mono ?_)
  intro z hz
  simp only [RudinSeq.Section.links, mem_iUnion₂] at hz ⊢
  obtain ⟨m, hm, hz⟩ := hz
  exact ⟨m, ⟨hi.trans hm.1, hm.2.trans hj⟩, hk ▸ hz⟩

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
theorem solution {A B : Set E} (hB : B ⊆ Q.I) (W : Section Q)
    (hW : ∀ (X : Section Q) (S : Set E), X.IsStrip W → IsSeparator Q.I S → Disjoint S A →
      X ∈ Q.G S → ∃ U ∈ Q.G S, Disjoint U.carrier B)
    {S : Set E} (hS : IsSeparator Q.I S) (hS4 : Q.Lemma4Prop S) (hSA : Disjoint S A) :
    Q.ShrinksAway S (W.carrier ∩ closure B) := by
  have hSc : IsClosed S := hS.1
  obtain ⟨D, F, hIDF, hDF, hDF', hsplit⟩ := hS4
  have hD' : D ⊆ Q.I \ S := by rw [hIDF]; exact subset_union_left
  have hF' : F ⊆ Q.I \ S := by rw [hIDF]; exact subset_union_right
  have hDS : Disjoint D S := disjoint_left.2 fun x hx => (hD' hx).2
  have hFS : Disjoint F S := disjoint_left.2 fun x hx => (hF' hx).2
  have hcov : Q.I \ S ⊆ D ∪ F := hIDF.le
  have hDFd : Disjoint D F := hDF.mono_left subset_closure
  -- `D` and `F` are open in `I`
  have hD : D = Q.I ∩ (S ∪ closure F)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨(hD' hx).1, ?_⟩, fun ⟨hxI, hx⟩ => ?_⟩
    · rintro (h | h)
      exacts [(hD' hx).2 h, disjoint_left.1 hDF' hx h]
    · rw [mem_compl_iff, mem_union, not_or] at hx
      rcases hcov ⟨hxI, hx.1⟩ with h | h
      exacts [h, absurd (subset_closure h) hx.2]
  have hF : F = Q.I ∩ (S ∪ closure D)ᶜ := by
    ext x
    refine ⟨fun hx => ⟨(hF' hx).1, ?_⟩, fun ⟨hxI, hx⟩ => ?_⟩
    · rintro (h | h)
      exacts [(hF' hx).2 h, disjoint_left.1 hDF h hx]
    · rw [mem_compl_iff, mem_union, not_or] at hx
      rcases hcov ⟨hxI, hx.1⟩ with h | h
      exacts [absurd (subset_closure h) hx.2, h]
  have hOD : IsOpen (S ∪ closure F)ᶜ := (hSc.union isClosed_closure).isOpen_compl
  have hOF : IsOpen (S ∪ closure D)ᶜ := (hSc.union isClosed_closure).isOpen_compl
  -- disjoint open neighbourhoods of `D` and `F`
  obtain ⟨ND, NF, hND, hNF, hDN, hFN, hNN⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hDF hDF')
  have hcovN : Q.I \ S ⊆ ND ∪ NF := fun x hx => (hcov hx).imp (fun h => hDN h) (fun h => hFN h)
  have hGends : ∀ V : Section Q, ((V.end0 ⊆ D ∧ V.end1 ⊆ F) ∨ (V.end0 ⊆ F ∧ V.end1 ⊆ D)) →
      V ∈ Q.G S := by
    rintro V (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact mem_G_of_ends hSc hND hNF hNN hcovN
        (fun z hz => ⟨hDN (h0 hz), disjoint_left.1 hDS (h0 hz)⟩)
        (fun z hz => ⟨hFN (h1 hz), disjoint_left.1 hFS (h1 hz)⟩)
    · exact mem_G_of_ends hSc hNF hND hNN.symm (by rw [union_comm]; exact hcovN)
        (fun z hz => ⟨hFN (h0 hz), disjoint_left.1 hFS (h0 hz)⟩)
        (fun z hz => ⟨hDN (h1 hz), disjoint_left.1 hDS (h1 hz)⟩)
  have hsep : ∀ V : Section Q, ((V.end0 ⊆ D ∧ V.end1 ⊆ F) ∨ (V.end0 ⊆ F ∧ V.end1 ⊆ D)) →
      IsSeparator Q.I (S ∩ V.carrier) := by
    rintro V (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact isSeparator_inter hSc V hDF hDF' hDS hFS (fun z hz => hcov ⟨hz.1.1, hz.2⟩) h0 h1
    · exact isSeparator_inter hSc V (disjoint_comm.1 hDF') (disjoint_comm.1 hDF) hFS hDS
        (fun z hz => (hcov ⟨hz.1.1, hz.2⟩).symm) h0 h1
  intro U hU
  have hUS : S ∩ closure U.carrier ⊆ U.carrier := by
    rw [inter_closure_eq hU]; exact inter_subset_right
  set K' := W.carrier ∩ closure B ∩ U.carrier with hK'
  by_cases hA : ∀ X : Section Q, X.IsStrip W →
      ∃ Y : Section Q, Y.IsStrip X ∧ Y.carrier ∩ K' ∩ S = ∅
  · -- Lemma 2
    obtain ⟨V, hV, hVU, hVK⟩ := lemma2 (K := K') (V := W) (fun z hz => hz.1.1) hA U hU
    refine ⟨V, hV, hVU, eq_empty_of_forall_notMem fun z hz => ?_⟩
    have : z ∈ S ∩ V.carrier ∩ K' := ⟨hz.1, hz.2, hVU hz.1.2⟩
    rw [hVK] at this; exact this
  push Not at hA
  obtain ⟨X, hX, hXK⟩ := hA
  -- a crossing in `W`
  have hcross : Cross W U D F := by
    by_contra hnc
    obtain ⟨K, -, hKH, hXc⟩ := strip_heights hX
    set φ := (stage W.k).φ with hφ
    obtain ⟨hi1, hij, hL⟩ := Section.bounds W
    set T' := ⋂ x ∈ Ioo (W.i : ℝ) (W.j + 1), (Icc (0 : ℝ) 1 ∩ (fun t => φ (x, t)) ⁻¹' S)
      with hT'
    have hT'c : IsClosed T' := by
      refine isClosed_biInter fun x hx => ?_
      have hcont : ContinuousOn (fun t => φ (x, t)) (Icc (0 : ℝ) 1) :=
        (stage W.k).emb.cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => mem_rect_U W (Ioo_subset_Icc_self hx) ht)
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hSc
    have harc : ∀ t ∈ K, ∀ x ∈ Ioo (W.i : ℝ) (W.j + 1), φ (x, t) ∈ S := by
      intro t ht
      suffices htT : t ∈ T' by
        intro x hx; exact (mem_iInter₂.1 htT x hx).2
      rw [← hT'c.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      have hx₀ : ((W.i : ℝ) + (W.j + 1)) / 2 ∈ Ioo (W.i : ℝ) (W.j + 1) :=
        ⟨by linarith, by linarith⟩
      have hp : φ (((W.i : ℝ) + (W.j + 1)) / 2, t) ∈ X.carrier := by
        rw [hXc]; exact ⟨_, ⟨hx₀, ht⟩, rfl⟩
      obtain ⟨Z₀, hZ₀X, hZ₀⟩ := exists_strip_near hX hx₀ (hKH ht) hp hε
      obtain ⟨q, ⟨⟨hqZ, hqK⟩, hqS⟩⟩ := hXK Z₀ hZ₀X
      obtain ⟨x'', hx'', t'', ht'', hdist, rfl⟩ := hZ₀ q hqZ
      rcases cross_or_arc hSc hOD hD hOF hF hDFd hcov hsplit hUS W ht'' hx'' hqS hqK.2 with
        h | h
      · exact absurd h hnc
      · refine ⟨t'', mem_iInter₂.2 fun x hx => ⟨heights_subset_Icc W ht'', h x hx⟩, ?_⟩
        rw [Real.dist_eq, abs_sub_comm]; exact hdist
    have hXS : X.carrier ⊆ S := by
      rw [hXc]; rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact harc t ht x hx
    obtain ⟨q, ⟨hqX, -⟩, hqS⟩ := hXK X (Section.IsStrip.refl X)
    obtain ⟨d, hdD, hdX⟩ := (hsplit X ⟨q, hqX, hqS⟩).1
    exact disjoint_left.1 hDS hdD (hXS hdX)
  -- the block `P` across the crossing
  obtain ⟨P, Z, hZW, hPZ, hPU, hPends⟩ := block_cross hOD hD hOF hF hcross
  have hPG := hGends P hPends
  have hZG : Z ∈ Q.G (S ∩ P.carrier) := mem_G_of_isBlock hS hPG hPZ
  obtain ⟨J, hJG, hJB⟩ := hW Z (S ∩ P.carrier) hZW (hsep P hPends)
    (hSA.mono_left inter_subset_left) hZG
  obtain ⟨s, ⟨hsS, hsP⟩, hsJ⟩ := G_inter_nonempty hJG
  have hsJ' := hsJ
  rw [carrier_eq] at hsJ'
  obtain ⟨⟨xs, t⟩, ⟨hxs, ht⟩, rfl⟩ := hsJ'
  rcases cross_or_arc hSc hOD hD hOF hF hDFd hcov hsplit hUS J ht hxs hsS (hPU hsP) with
    hc | harc
  · obtain ⟨V, Z', hZ'J, hVZ', hVU, hVends⟩ := block_cross hOD hD hOF hF hc
    refine ⟨V, hGends V hVends, hVU, eq_empty_of_forall_notMem fun z hz => ?_⟩
    have hzJ : z ∈ J.carrier := hZ'J.1 (IsBlock.carrier_subset hVZ' hz.1.2)
    obtain ⟨b, hb, hbB⟩ := _root_.mem_closure_iff.1 hz.2.2 _ isOpen_interior hzJ.2
    exact disjoint_left.1 hJB ⟨hB hbB, hb⟩ hbB
  · exfalso
    obtain ⟨hi1, hij, hL⟩ := Section.bounds J
    have hsubI : uIcc xs (J.i : ℝ) ⊆ Icc (J.i : ℝ) (J.j + 1) := by
      rw [uIcc_of_ge hxs.1.le]; exact fun x hx => ⟨hx.1, hx.2.trans hxs.2.le⟩
    have hend : (stage J.k).φ ((J.i : ℝ), t) ∈ S := by
      rw [← hSc.closure_eq]
      exact mem_closure_of_seg hxs.1 (fun x hx => ⟨hx.1, hx.2.trans hxs.2.le⟩)
        (heights_subset_Icc J ht) (fun x hx => harc x ⟨hx.1, hx.2.trans hxs.2⟩)
    have hendJ : (stage J.k).φ ((J.i : ℝ), t) ∈ J.ends := by
      left; rw [end0_eq]; exact ⟨((J.i : ℝ), t), ⟨mem_singleton _, ht⟩, rfl⟩
    have hnotP : (stage J.k).φ ((J.i : ℝ), t) ∉ P.carrier := fun h =>
      disjoint_left.1 hJG.1 ⟨hend, h⟩ hendJ
    have hPS : S ∩ closure P.carrier ⊆ P.carrier := by
      rw [inter_closure_eq hPG]; exact inter_subset_right
    obtain ⟨p, hp, -, hpS, -⟩ := exit_point (g := fun x => (stage J.k).φ (x, t))
      (cont_seg J (heights_subset_Icc J ht) hsubI) (U := P.carrier) (O := interior P.links)
      isOpen_interior
      (fun x hx => ⟨fun h => h.2, fun h => ⟨mem_I_of_heights J (hsubI hx) ht, h⟩⟩) hSc
      (fun _ _ h1 h2 => hPS ⟨h2, h1⟩) hsP hsS (fun h => hnotP h.1)
    rw [uIcc_of_ge hxs.1.le] at hp
    rcases eq_or_lt_of_le hp.1 with h | h
    · rw [← h] at hpS; exact hpS hend
    · exact hpS (harc p ⟨h, hp.2.trans_lt hxs.2⟩)
