-- Prove2me | solution 1 for Erdos910.Rudin.Plane.coords_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.72522+00:00
-- url     : https://prove2.me/submissions/b211d6b8-8bb1-4143-b717-258f7896a1a8

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_40.hex_1d.Thm_Erdos910_Rudin_Chains_exists_piece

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
theorem solution {W V : Section Q} {d : ℕ} (hd : V.k = W.k + d) {x y : ℝ}
    (hx : x ∈ Ioo (V.i : ℝ) (V.j + 1)) (hy : y ∈ heights V)
    (hW : (stage V.k).φ (x, y) ∈ W.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (W.k + 1) W.i (W.j + 1) d,
      x ∈ Icc (pc.c : ℝ) pc.e ∧ pc.hor x ∈ Ioo (W.i : ℝ) (W.j + 1) ∧ pc.hgt y ∈ heights W ∧
      (stage V.k).φ (x, y) = (stage W.k).φ (pc.hor x, pc.hgt y) := by
  have hab := Section.runI W
  rw [carrier_eq] at hW
  obtain ⟨⟨x', t'⟩, ⟨hx', ht'⟩, he⟩ := hW
  have hxr : (x, y) ∈ rect (stages (base planeHomeomorph) (W.k + 1 + d)).L := by
    have := box_subset_rect V Ioo_subset_Icc_self (heights_subset_Icc V)
      (show (x, y) ∈ _ from ⟨hx, hy⟩)
    rwa [hd, stage_add] at this
  have hφ : (stage V.k).φ = (stage W.k).φ ∘ comp (base planeHomeomorph) (W.k + 1) d := by
    rw [hd, phi_add]
  have he' := he
  rw [hφ, Function.comp_apply] at he'
  have hceq := (stage W.k).emb.inj
    (box_subset_rect W Ioo_subset_Icc_self (heights_subset_Icc W) ⟨hx', ht'⟩)
    (comp_mapsTo _ _ d hxr) he'
  obtain ⟨pc, hpc, hxc⟩ := exists_piece hab d (x, y) hxr (by
    rw [← hceq, cast_succ_prime]; exact Ioo_subset_Icc_self hx')
  have hpi := isPiece_of_mem hab d pc hpc
  rw [hpi.formula _ hxc _ (heights_subset_Icc V hy)] at hceq
  obtain ⟨h1, h2⟩ := Prod.mk.inj hceq
  refine ⟨pc, hpc, hxc, h1 ▸ hx', h2 ▸ ht', ?_⟩
  rw [hφ, Function.comp_apply, hpi.formula _ hxc _ (heights_subset_Icc V hy)]
