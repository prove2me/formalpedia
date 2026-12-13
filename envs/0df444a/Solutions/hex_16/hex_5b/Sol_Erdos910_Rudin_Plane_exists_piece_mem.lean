-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_piece_mem
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:38:13.547041+00:00
-- url     : https://prove2.me/submissions/4590f3b7-5725-431c-9820-34b198788608

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_4f.hex_fc.Thm_Erdos910_Rudin_Chains_comp_Islice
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

theorem Islice_subset_approx (s d : ℕ) : Islice S₀ s ⊆ approx S₀ s d := iInter_subset _ d

theorem Islice_subset_rect (s : ℕ) : Islice S₀ s ⊆ rect (stages S₀ s).L :=
  Islice_subset_approx S₀ s 0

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

end Piece

theorem IsPiece.hor_ends {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    (pc.hor pc.c = a ∨ pc.hor pc.c = b) ∧ (pc.hor pc.e = a ∨ pc.hor pc.e = b) := by
  rcases h.ends with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩
  · exact ⟨Or.inl ha, Or.inr hb⟩
  · exact ⟨Or.inr ha, Or.inl hb⟩

end Chains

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

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

theorem pieceSection_k : (pieceSection U h).k = U.k + d := rfl

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

theorem pieceSection_phi :
    (stage (pieceSection U h).k).φ = (stage U.k).φ ∘ comp (base planeHomeomorph) (U.k + 1) d :=
  phi_add U.k d

end piece

end Plane

end

end Erdos910.Rudin
end

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

variable {E : Type} [MetricSpace E] {S₀ : Stage E}

end Chains

namespace Plane

open Chains
open RudinSeq (Section)

theorem pieceSection_mem_carrier (U : Section Q) {d : ℕ} {pc : Piece}
    (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc) {x y : ℝ}
    (hx : x ∈ Ioo (pc.c : ℝ) pc.e) (hI : (x, y) ∈ Islice (base planeHomeomorph) (U.k + 1 + d)) :
    (stage (pieceSection U h).k).φ (x, y) ∈ (pieceSection U h).carrier := by
  rw [carrier_eq]
  have hxX : x ∈ Ioo ((pieceSection U h).i : ℝ) ((pieceSection U h).j + 1) := by
    rw [pieceSection_i, pieceSection_j]; exact hx
  refine ⟨(x, y), ⟨hxX, ?_⟩, rfl⟩
  have hI' : (x, y) ∈ Islice (base planeHomeomorph) ((pieceSection U h).k + 1) := by
    rw [pieceSection_k, Nat.add_right_comm]; exact hI
  exact (mem_Islice_iff _ (Ioo_subset_Icc_self hxX)).1 hI'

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
theorem solution (V : Section Q) (d : ℕ) {q : E} (hq : q ∈ V.carrier) :
    ∃ pc ∈ pieces (base planeHomeomorph) (V.k + 1) V.i (V.j + 1) d,
      ∀ h : IsPiece (base planeHomeomorph) (V.k + 1) d V.i (V.j + 1) pc,
        q ∈ (pieceSection V h).carrier := by
  have hab := Section.runI V
  have hq' := hq
  rw [carrier_eq] at hq'
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := hq'
  have hI : (x, y) ∈ Islice (base planeHomeomorph) (V.k + 1) :=
    (mem_Islice_iff V (Ioo_subset_Icc_self hx)).2 hy
  rw [← comp_Islice _ (V.k + 1) d] at hI
  obtain ⟨p', hp'I, hp'e⟩ := hI
  have hp'r := Islice_subset_rect _ _ hp'I
  obtain ⟨pc, hpc, hp'c⟩ := exists_piece hab d p' hp'r (by
    rw [hp'e, cast_succ_prime]; exact Ioo_subset_Icc_self hx)
  have hpi := isPiece_of_mem hab d pc hpc
  have hform := hpi.formula p'.1 hp'c p'.2 hp'r.2
  rw [Prod.mk.eta, hp'e] at hform
  obtain ⟨h1, -⟩ := Prod.mk.inj hform
  have hends := hpi.hor_ends
  rw [cast_succ_prime] at hends
  have hp'o : p'.1 ∈ Ioo (pc.c : ℝ) pc.e := by
    refine ⟨lt_of_le_of_ne hp'c.1 ?_, lt_of_le_of_ne hp'c.2 ?_⟩
    · intro hc
      rw [← hc] at h1
      rcases hends.1 with h | h <;> rw [h] at h1 <;> linarith [hx.1, hx.2]
    · intro hc
      rw [hc] at h1
      rcases hends.2 with h | h <;> rw [h] at h1 <;> linarith [hx.1, hx.2]
  refine ⟨pc, hpc, fun h => ?_⟩
  have := pieceSection_mem_carrier V h hp'o (by rw [Prod.mk.eta]; exact hp'I)
  rwa [pieceSection_phi, Function.comp_apply, Prod.mk.eta, hp'e] at this
