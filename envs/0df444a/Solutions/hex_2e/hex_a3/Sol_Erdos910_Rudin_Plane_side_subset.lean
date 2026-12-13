-- Prove2me | solution 1 for Erdos910.Rudin.Plane.side_subset
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.662065+00:00
-- url     : https://prove2.me/submissions/adaea692-8dd9-44d6-ae5d-1020b8c22dcb

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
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

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {U : Section Q} {S A B OA OB : Set E} (hA : A = Q.I ∩ OA) (hB : B = Q.I ∩ OB)
    (hOA : IsOpen OA) (hOB : IsOpen OB) (hdisj : Disjoint A B) (hAB : U.carrier \ S = A ∪ B)
    {e ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (he : e = U.i ∨ e = U.j + 1)
    (hnoS : ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∉ S)
    (hcl : ∀ y ∈ heights U, (stage U.k).φ (e, y) ∈ closure A) :
    ∀ x ∈ Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε), ∀ y ∈ heights U,
      (stage U.k).φ (x, y) ∈ A := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  set J := Ioo (U.i : ℝ) (U.j + 1) ∩ Ioo (e - ε) (e + ε)
  have hinj := (stage U.k).emb.inj
  have hAU : A ⊆ U.carrier := fun w hw => by
    have : w ∈ U.carrier \ S := by rw [hAB]; exact Or.inl hw
    exact this.1
  have hABI : ∀ w ∈ A ∪ B, w ∈ Q.I := by
    rintro w (h | h)
    · rw [hA] at h; exact h.1
    · rw [hB] at h; exact h.1
  have hseg : ∀ y ∈ heights U, (stage U.k).φ '' (J ×ˢ {y}) ⊆ A ∨
      (stage U.k).φ '' (J ×ˢ {y}) ⊆ B := by
    intro y hy
    have hpc : IsPreconnected ((stage U.k).φ '' (J ×ˢ {y})) := by
      refine IsPreconnected.image ?_ _ ((stage U.k).emb.cont.mono
        (box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
          (singleton_subset_iff.2 (heights_subset_Icc U hy))))
      refine IsPreconnected.prod ?_ isPreconnected_singleton
      have hJ : J = Ioo (max (U.i : ℝ) (e - ε)) (min ((U.j : ℝ) + 1) (e + ε)) := Ioo_inter_Ioo
      rw [hJ]; exact isPreconnected_Ioo
    have hsub : (stage U.k).φ '' (J ×ˢ {y}) ⊆ A ∪ B := by
      rintro _ ⟨⟨x, y'⟩, ⟨hx, rfl⟩, rfl⟩
      rw [← hAB, carrier_eq]
      exact ⟨⟨(x, y'), ⟨hx.1, hy⟩, rfl⟩, hnoS x hx y' hy⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hpc OA OB hOA hOB
      (fun w hw => by
        rcases hsub hw with h | h
        · rw [hA] at h; exact Or.inl h.2
        · rw [hB] at h; exact Or.inr h.2)
      (by
        ext w
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hw hwA hwB
        have hwI : w ∈ Q.I := hABI w (hsub hw)
        exact Set.disjoint_left.1 hdisj (by rw [hA]; exact ⟨hwI, hwA⟩)
          (by rw [hB]; exact ⟨hwI, hwB⟩)) with h | h
    · left; intro w hw
      have hwI : w ∈ Q.I := hABI w (hsub hw)
      rw [hA]; exact ⟨hwI, h hw⟩
    · right; intro w hw
      have hwI : w ∈ Q.I := hABI w (hsub hw)
      rw [hB]; exact ⟨hwI, h hw⟩
  intro x hx y hy
  by_contra hxA
  have hy01 := heights_subset_Icc U hy
  have hmemseg : ∀ x' ∈ J, ∀ y' ∈ heights U,
      (stage U.k).φ (x', y') ∈ (stage U.k).φ '' (J ×ˢ {y'}) := fun x' hx' y' _ =>
    ⟨(x', y'), ⟨hx', mem_singleton _⟩, rfl⟩
  have hsegB : (stage U.k).φ '' (J ×ˢ {y}) ⊆ B :=
    (hseg y hy).resolve_left fun h => hxA (h (hmemseg x hx y hy))
  -- nearby heights also have their segment in `B`
  have hxB : (stage U.k).φ (x, y) ∈ OB := by
    have := hsegB (hmemseg x hx y hy); rw [hB] at this; exact this.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOB _ hxB
  have hxr : (x, y) ∈ rect (stage U.k).L :=
    box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
      (singleton_subset_iff.2 hy01) (show (x, y) ∈ _ from ⟨hx, rfl⟩)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.1 (stage U.k).emb.cont _ hxr r hr
  have hnear : ∀ t ∈ heights U, |t - y| < δ → (stage U.k).φ '' (J ×ˢ {t}) ⊆ B := by
    intro t ht hty
    refine (hseg t ht).resolve_left fun h => ?_
    have h1 := h (hmemseg x hx t ht)
    have h2 : (stage U.k).φ (x, t) ∈ OB := by
      apply hball
      rw [mem_ball]
      apply hcont _ (box_subset_rect U (inter_subset_left.trans Ioo_subset_Icc_self)
        (singleton_subset_iff.2 (heights_subset_Icc U ht)) (show (x, t) ∈ _ from ⟨hx, rfl⟩))
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hδ hty
    have hI : (stage U.k).φ (x, t) ∈ Q.I := (hAU h1).1
    exact Set.disjoint_left.1 hdisj h1 (by rw [hB]; exact ⟨hI, h2⟩)
  -- a neighbourhood of the end point
  set T := Ioo (y - δ) (y + δ) ∩ Ioo 0 1
  have he1 : (U.i : ℝ) ≤ e ∧ e ≤ U.j + 1 := by
    rcases he with rfl | rfl
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
  have hGsub : Ioo (e - ε) (e + ε) ×ˢ T ⊆ orect (stage U.k).L := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2.2⟩
  have hGo := (stage U.k).emb.isOpen _ hGsub (isOpen_Ioo.prod (isOpen_Ioo.inter isOpen_Ioo))
  have hzG : (stage U.k).φ (e, y) ∈ (stage U.k).φ '' (Ioo (e - ε) (e + ε) ×ˢ T) :=
    ⟨(e, y), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      heights_subset_Ioo U hy⟩, rfl⟩
  obtain ⟨w, hwG, hwA⟩ := (_root_.mem_closure_iff.1 (hcl y hy)) _ hGo hzG
  have hwU := hAU hwA
  rw [carrier_eq] at hwU
  obtain ⟨⟨x₁, t₁⟩, ⟨hx₁, ht₁⟩, rfl⟩ := hwU
  obtain ⟨⟨x₂, t₂⟩, hp₂, he₂⟩ := hwG
  have := hinj (orect_subset_rect _ (hGsub hp₂))
    (box_subset_rect U Ioo_subset_Icc_self (heights_subset_Icc U) ⟨hx₁, ht₁⟩) he₂
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have hB' := hnear t₂ ht₁ (by rw [abs_lt]; exact ⟨by linarith [hp₂.2.1.1], by linarith [hp₂.2.1.2]⟩)
    (hmemseg x₂ ⟨hx₁, hp₂.1⟩ t₂ ht₁)
  exact Set.disjoint_left.1 hdisj hwA hB'
