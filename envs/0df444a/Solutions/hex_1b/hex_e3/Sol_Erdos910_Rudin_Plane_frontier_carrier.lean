-- Prove2me | solution 1 for Erdos910.Rudin.Plane.frontier_carrier
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.274311+00:00
-- url     : https://prove2.me/submissions/6c118af5-89cd-4dcb-8539-284e843b85c5

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product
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

theorem isCompact_approx (s d : ℕ) : IsCompact (approx S₀ s d) := by
  induction d generalizing s with
  | zero => exact isCompact_rect _
  | succ d ih =>
    obtain ⟨η, hs⟩ := stepData_stepOf S₀ s
    exact (ih (s + 1)).image hs.cont

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_orect (s : ℕ) : Islice S₀ s ⊆ orect (stages S₀ s).L :=
  (Islice_subset_approx S₀ s 1).trans
    (approx_succ_subset_orect S₀ s 0 (approx_subset_rect S₀ _ _))

theorem isClosed_Islice (s : ℕ) : IsClosed (Islice S₀ s) :=
  isClosed_iInter fun d => (isCompact_approx S₀ s d).isClosed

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

theorem isCompact_heights : IsCompact (heights U) :=
  isCompact_Icc.of_isClosed_subset ((isClosed_Islice _ _).preimage (by fun_prop))
    (heights_subset_Icc U)

theorem box_subset_rect {s t : Set ℝ} (hs : s ⊆ Icc (U.i : ℝ) (U.j + 1)) (ht : t ⊆ Icc 0 1) :
    s ×ˢ t ⊆ rect (stage U.k).L := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  exact fun p hp => ⟨⟨by linarith [(hs hp.1).1], by linarith [(hs hp.1).2]⟩, ht hp.2⟩

theorem closure_carrier :
    closure U.carrier = (stage U.k).φ '' (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  have hcpt : IsCompact (Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U) :=
    isCompact_Icc.prod (isCompact_heights U)
  have hcl : closure (Ioo (U.i : ℝ) (U.j + 1) ×ˢ heights U) =
      Icc (U.i : ℝ) (U.j + 1) ×ˢ heights U := by
    rw [closure_prod_eq, closure_Ioo (by linarith), (isCompact_heights U).isClosed.closure_eq]
  rw [carrier_eq]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self subset_rfl))
      (hcpt.image_of_continuousOn ((stage U.k).emb.cont.mono hsub)).isClosed
  · rw [← hcl]
    exact ContinuousOn.image_closure ((stage U.k).emb.cont.mono (hcl ▸ hsub))

end heights

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology Fin.CommRing
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (U : Section Q)
theorem solution {p : E} : p ∈ closure U.carrier \ U.carrier ↔
    ∃ x y : ℝ, (x = U.i ∨ x = U.j + 1) ∧ y ∈ heights U ∧ p = (stage U.k).φ (x, y) := by
  obtain ⟨hi1, hij, hL⟩ := Section.bounds U
  have hinj := (stage U.k).emb.inj
  have hsub := box_subset_rect U subset_rfl (heights_subset_Icc U)
  rw [closure_carrier, carrier_eq]
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hn⟩
    refine ⟨x, y, ?_, hy, rfl⟩
    by_contra hc
    push Not at hc
    exact hn ⟨(x, y), ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hc.1), lt_of_le_of_ne hx.2 hc.2⟩, hy⟩, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    have hxI : x ∈ Icc (U.i : ℝ) (U.j + 1) := by
      rcases hx with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
    refine ⟨⟨(x, y), ⟨hxI, hy⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩
    have := hinj (hsub ⟨Ioo_subset_Icc_self hx', hy'⟩) (hsub ⟨hxI, hy⟩) he
    simp only [Prod.mk.injEq] at this
    rcases hx with rfl | rfl
    · exact (lt_irrefl _ (this.1 ▸ hx'.1))
    · exact (lt_irrefl _ (this.1 ▸ hx'.2))
