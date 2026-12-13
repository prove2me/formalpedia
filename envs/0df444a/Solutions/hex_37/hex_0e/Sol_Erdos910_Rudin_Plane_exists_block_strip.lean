-- Prove2me | solution 1 for Erdos910.Rudin.Plane.exists_block_strip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:43:42.793353+00:00
-- url     : https://prove2.me/submissions/8d2ce021-993a-4dea-9ff3-eb36411d8a2d

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Definitions.hex_19.hex_e1.Def_Rudin_Continuum_BlockSec
import Theorems.hex_66.hex_22.Thm_Erdos910_Rudin_Chains_approx_indep
import Theorems.hex_8b.hex_d4.Thm_Erdos910_Rudin_Plane_Section_inRun
import Theorems.hex_ba.hex_ae.Thm_Erdos910_Rudin_Plane_carrier_eq
import Theorems.hex_cd.hex_ce.Thm_Erdos910_Rudin_Chains_IsPiece_exists_hor_eq
import Theorems.hex_cf.hex_d5.Thm_Erdos910_Rudin_Plane_pieceSection_point
import Theorems.hex_1b.hex_27.Thm_Erdos910_Rudin_Plane_pieceSection_isStrip
import Theorems.hex_16.hex_5b.Thm_Erdos910_Rudin_Plane_exists_piece_mem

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

end Piece

theorem IsPiece.abs_hgt_sub_le {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {y y' : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) : |pc.hgt y - pc.hgt y'| ≤ 1 / pc.P := by
  have hP := h.P_pos
  have : pc.hgt y - pc.hgt y' = pc.σ * (y - y') / pc.P := by simp only [hgt]; ring
  rw [this, abs_div, abs_mul, abs_of_pos hP]
  have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
  rw [hσ, one_mul]
  gcongr
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]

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

theorem pieceSection_i : ((pieceSection U h).i : ℝ) = pc.c := rfl

theorem pieceSection_j : ((pieceSection U h).j : ℝ) + 1 = pc.e := by
  have := h.run.1
  show (((pc.e - 1 : ℕ)) : ℝ) + 1 = pc.e
  rw [Nat.cast_sub (by omega)]; simp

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

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section block

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)

variable {l₁ l₂ : ℕ} (h1 : pc.c ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ + 1 ≤ pc.e)

theorem block_heights {y : ℝ} :
    y ∈ heights (blockSection U h l₁ l₂ h1 h12 h2) ↔ y ∈ heights (pieceSection U h) := by
  show ((l₁ : ℝ), y) ∈ Islice _ ((pieceSection U h).k + 1) ↔ _
  refine mem_Islice_iff (pieceSection U h) ?_
  rw [pieceSection_i, pieceSection_j]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast (show l₁ ≤ pc.e by omega)⟩

theorem block_point {x y : ℝ} (hx : x ∈ Icc (l₁ : ℝ) (l₂ + 1))
    (hy : y ∈ heights (blockSection U h l₁ l₂ h1 h12 h2)) :
    (stage (blockSection U h l₁ l₂ h1 h12 h2).k).φ (x, y) =
        (stage U.k).φ (pc.hor x, pc.hgt y) ∧ pc.hgt y ∈ heights U := by
  have hc : (pc.c : ℝ) ≤ l₁ := by exact_mod_cast h1
  have he : (l₂ : ℝ) + 1 ≤ pc.e := by exact_mod_cast h2
  exact pieceSection_point U h ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ((block_heights U h h1 h12 h2).1 hy)

end block

theorem _root_.Erdos910.Rudin.Chains.IsPiece.hor_image_Ioo {s d a b : ℕ} {pc : Piece}
    (h : IsPiece (base planeHomeomorph) s d a b pc) {u v : ℝ} (huv : u < v) :
    pc.hor '' Ioo u v = Ioo (min (pc.hor u) (pc.hor v)) (max (pc.hor u) (pc.hor v)) := by
  have hP := h.P_pos
  rcases h.sign with hσ | hσ
  · have hmono : ∀ x y, x < y → pc.hor x < pc.hor y := fun x y hxy => by
      simp only [Piece.hor, hσ, one_mul]; gcongr
    rw [min_eq_left (hmono u v huv).le, max_eq_right (hmono u v huv).le]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hmono _ _ hx.1, hmono _ _ hx.2⟩
    · intro ht
      refine ⟨(t - pc.α) * pc.P, ⟨?_, ?_⟩, by simp only [Piece.hor, hσ]; field_simp; ring⟩
      · have := ht.1; simp only [Piece.hor, hσ, one_mul] at this
        exact (div_lt_iff₀ hP).1 (by linarith)
      · have := ht.2; simp only [Piece.hor, hσ, one_mul] at this
        exact (lt_div_iff₀ hP).1 (by linarith)
  · have hmono : ∀ x y, x < y → pc.hor y < pc.hor x := fun x y hxy => by
      simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div]; gcongr
    rw [min_eq_right (hmono u v huv).le, max_eq_left (hmono u v huv).le]
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hmono _ _ hx.2, hmono _ _ hx.1⟩
    · intro ht
      refine ⟨(pc.α - t) * pc.P, ⟨?_, ?_⟩, by simp only [Piece.hor, hσ]; field_simp; ring⟩
      · have := ht.2; simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div] at this
        exact (div_lt_iff₀ hP).1 (by linarith)
      · have := ht.1; simp only [Piece.hor, hσ, neg_mul, one_mul, neg_div] at this
        exact (lt_div_iff₀ hP).1 (by linarith)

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
theorem solution (U : Section Q) {y₀ : ℝ} (hy₀ : y₀ ∈ heights U) {x₁ x₂ : ℝ}
    (h1 : (U.i : ℝ) < x₁) (h12 : x₁ < x₂) (h2 : x₂ < U.j + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Section Q) (u v : ℝ) (g : ℝ → ℝ),
      ((|u - x₁| < ε ∧ |v - x₂| < ε) ∨ (|u - x₂| < ε ∧ |v - x₁| < ε)) ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min u v) (max u v) ×ˢ (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (u, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (v, g t)) ∧
      ∃ Z : Section Q, Z.IsStrip U ∧ W.IsBlock Z := by
  set ε' := min ε ((x₂ - x₁) / 4)
  have hε' : 0 < ε' := lt_min hε (by linarith)
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (1 / ε') (by norm_num : (1 : ℝ) < 6)
  have hab := Section.runI U
  have hq0 := mem_carrier_of U (x := (x₁ + x₂) / 2) ⟨by linarith, by linarith⟩ hy₀
  obtain ⟨pc, hpc, hmem⟩ := exists_piece_mem U d hq0
  have h := isPiece_of_mem hab d pc hpc
  have hP := h.P_pos
  have hPε : 1 / pc.P < ε' := by
    rw [div_lt_iff₀ hP]
    have := h.scale
    rw [div_lt_iff₀ hε'] at hd
    nlinarith
  have hε'1 : ε' ≤ ε := min_le_left _ _
  have hε'2 : ε' ≤ (x₂ - x₁) / 4 := min_le_right _ _
  -- the height `y₀` comes from the piece
  have hq := hmem h
  rw [carrier_eq] at hq
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, he₀⟩ := hq
  rw [pieceSection_i, pieceSection_j] at hs₀
  obtain ⟨hpt, htU⟩ := pieceSection_point U h (Ioo_subset_Icc_self hs₀) ht₀
  rw [hpt] at he₀
  have hhor := hor_mem_Icc_prime U h (Ioo_subset_Icc_self hs₀)
  have := phi_inj_U U hhor (heights_subset_Icc U htU) ⟨by linarith, by linarith⟩
    (heights_subset_Icc U hy₀) he₀
  obtain ⟨-, hgt₀⟩ := this
  -- links near `x₁` and `x₂`
  have hb : ((U.j + 1 : ℕ) : ℝ) = U.j + 1 := cast_succ_prime U.j
  have near : ∀ x₀ : ℝ, x₀ ∈ Ioo (U.i : ℝ) (U.j + 1) → ∃ l : ℕ, pc.c ≤ l ∧ l + 1 ≤ pc.e ∧
      |pc.hor l - x₀| < ε' := by
    intro x₀ hx₀
    obtain ⟨s, hs, hse⟩ := h.exists_hor_eq (x₀ := x₀) (by rw [hb]; exact hx₀)
    refine ⟨⌊s⌋₊, Nat.le_floor hs.1.le, Nat.floor_lt (by linarith [hs.1, (Nat.cast_nonneg pc.c :
      (0 : ℝ) ≤ pc.c)]) |>.2 hs.2, ?_⟩
    have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg _) hs.1.le
    have hfl := Nat.floor_le hs0
    have hfl' := Nat.lt_floor_add_one s
    have : pc.hor ⌊s⌋₊ - x₀ = pc.σ * ((⌊s⌋₊ : ℝ) - s) / pc.P := by
      rw [← hse]; simp only [Piece.hor]; ring
    rw [this, abs_div, abs_mul, abs_of_pos hP]
    have hσ : |pc.σ| = 1 := by rcases h.sign with h | h <;> simp [h]
    rw [hσ, one_mul]
    refine lt_of_le_of_lt ?_ hPε
    gcongr
    rw [abs_le]; constructor <;> linarith
  obtain ⟨l, hl1, hl2, hl⟩ := near x₁ ⟨h1, by linarith⟩
  obtain ⟨l', hl1', hl2', hl'⟩ := near x₂ ⟨by linarith, h2⟩
  -- a block between two links
  have build : ∀ m m' : ℕ, pc.c ≤ m → m < m' → m' ≤ pc.e →
      ∃ (W : Section Q) (g : ℝ → ℝ), (W.i : ℝ) = m ∧ (W.j : ℝ) + 1 = m' ∧
      Continuous g ∧ y₀ ∈ g '' heights W ∧ g '' heights W ⊆ heights U ∩ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ K ⊆ heights W, (stage W.k).φ '' (Ioo (W.i : ℝ) (W.j + 1) ×ˢ K) =
        (stage U.k).φ '' (Ioo (min (pc.hor m) (pc.hor m')) (max (pc.hor m) (pc.hor m')) ×ˢ
          (g '' K))) ∧
      (∀ t ∈ heights W, (stage W.k).φ ((W.i : ℝ), t) = (stage U.k).φ (pc.hor m, g t) ∧
        (stage W.k).φ ((W.j : ℝ) + 1, t) = (stage U.k).φ (pc.hor m', g t)) ∧
      W.IsBlock (pieceSection U h) := by
    intro m m' hm hmm' hm'
    have hj : (((m' - 1 : ℕ) : ℝ)) + 1 = m' := by
      rw [Nat.cast_sub (by omega)]; simp
    refine ⟨blockSection U h m (m' - 1) hm (by omega) (by omega), pc.hgt, rfl, hj,
      by unfold Piece.hgt; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨t₀, (block_heights U h _ _ _).2 ht₀, hgt₀⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' := (block_heights U h _ _ _).1 ht
      refine ⟨(block_point U h hm (by omega) (by omega) (x := m) ⟨le_rfl, by
        rw [hj]; exact_mod_cast hmm'.le⟩ ht).2, ?_⟩
      have := h.abs_hgt_sub_le (heights_subset_Icc _ ht') (heights_subset_Icc _ ht₀)
      rw [hgt₀] at this
      have h3 : 1 / pc.P < ε := lt_of_lt_of_le hPε hε'1
      rw [abs_le] at this
      exact ⟨by linarith, by linarith⟩
    · intro K hK
      show (stage (U.k + d)).φ '' (Ioo (m : ℝ) (((m' - 1 : ℕ) : ℝ) + 1) ×ˢ K) = _
      rw [hj, ← h.hor_image_Ioo (by exact_mod_cast hmm')]
      ext w
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have := block_point U h hm (by omega) (by omega) (x := x) (y := t)
          ⟨hx.1.le, by rw [hj]; exact hx.2.le⟩ (hK ht)
        exact ⟨(pc.hor x, pc.hgt t), ⟨⟨x, hx, rfl⟩, ⟨t, ht, rfl⟩⟩, this.1.symm⟩
      · rintro ⟨⟨x', t'⟩, ⟨⟨x, hx, rfl⟩, ⟨t, ht, rfl⟩⟩, rfl⟩
        have := block_point U h hm (by omega) (by omega) (x := x) (y := t)
          ⟨hx.1.le, by rw [hj]; exact hx.2.le⟩ (hK ht)
        exact ⟨(x, t), ⟨hx, ht⟩, this.1⟩
    · intro t ht
      have hm'R : (m : ℝ) ≤ m' := by exact_mod_cast hmm'.le
      refine ⟨(block_point U h hm (by omega) (by omega) (x := m) ⟨le_rfl, by rw [hj]; exact hm'R⟩
        ht).1, ?_⟩
      have := (block_point U h hm (by omega) (by omega) (x := m') ⟨hm'R, by rw [hj]⟩ ht).1
      rw [← this]
      show (stage (U.k + d)).φ ((((m' - 1 : ℕ) : ℝ) + 1), t) = _
      rw [hj]
      rfl
    · exact ⟨rfl, hm, show m' - 1 ≤ pc.e - 1 by omega⟩
  have hll : l ≠ l' := by
    rintro rfl
    rw [abs_lt] at hl hl'
    linarith [hl.1, hl'.2]
  rcases lt_or_gt_of_ne hll with hlt | hlt
  · obtain ⟨W, g, -, -, hg, hy, hsub, himg, hend, hb⟩ := build l l' hl1 hlt (by omega)
    exact ⟨W, pc.hor l, pc.hor l', g, Or.inl ⟨lt_of_lt_of_le hl hε'1, lt_of_lt_of_le hl' hε'1⟩,
      hg, hy, hsub, himg, hend, pieceSection U h, pieceSection_isStrip U h, hb⟩
  · obtain ⟨W, g, -, -, hg, hy, hsub, himg, hend, hb⟩ := build l' l hl1' hlt (by omega)
    exact ⟨W, pc.hor l', pc.hor l, g, Or.inr ⟨lt_of_lt_of_le hl' hε'1, lt_of_lt_of_le hl hε'1⟩,
      hg, hy, hsub, himg, hend, pieceSection U h, pieceSection_isStrip U h, hb⟩
