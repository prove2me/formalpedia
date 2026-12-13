-- Prove2me | Definitions.hex_37.hex_e4.Def_Rudin_Continuum_Chart
-- name    : Rudin_Continuum_Chart
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:17:13.741969+00:00
-- url     : https://prove2.me/theorems/37e4e22a-e566-5cac-b0db-9bd2a63da074
-- title:
--   Charts and pieces
-- statement:
--   Defines blocks of links inside a run (`RunI`); the numbers of step $n$ (`numN`, `numU`, `numK`); the composite of the step maps from stage $s + d$ down to stage $s$ (`comp`); pieces, a block of links $[c, e]$ with an affine map $(x, y) \mapsto (\alpha + \sigma x/P, \beta + \sigma y/P)$ (`Piece`, `hor`, `hgt`, `hinv`) and the heights $J$ they cover; the two lanes of a step over a piece (`lane1`, `lane2`); and the pieces of the chart of $[a, b]$ at each depth (`IsPiece`, `children`, `pieces`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/Chart.lean

import Mathlib
import Definitions.hex_ae.hex_59.Def_Rudin_Continuum_Product

open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Chains

section Nat

variable {N u k L m L' m' : ℕ}

theorem StepNum.nat (hn : StepNum N u k L m L' m') : u = m * N + 1 ∧ k + m * N + N = L * N := by
  refine ⟨by exact_mod_cast hn.hu, ?_⟩
  have : (k : ℝ) + m * N + N = L * N := by rw [hn.hk]; ring
  exact_mod_cast this

end Nat

/-- A block `[c, e]` of links inside a run of a chain with `L` links and middle link `m`. -/
def RunI (L m c e : ℕ) : Prop := c < e ∧ ((1 ≤ c ∧ e ≤ m) ∨ (m + 1 ≤ c ∧ e + 1 ≤ L))

theorem RunI.e_lt {L m c e : ℕ} (h : RunI L m c e) (hmL : m + 2 ≤ L) : e + 1 ≤ L := by
  obtain ⟨-, ⟨-, h2⟩ | ⟨-, h2⟩⟩ := h <;> omega

variable {E : Type} [MetricSpace E] (S₀ : Stage E)

theorem exists_nums (n : ℕ) : ∃ N u k, StepNum N u k (stages S₀ n).L (stages S₀ n).m
    (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m ∧ stepOf S₀ n = stepMap N u k :=
  (isStep_stepOf S₀ n).stepNum (stages S₀ n).lt

/-- The number of lane squares per link in step `n`. -/
def numN (n : ℕ) : ℕ := (exists_nums S₀ n).choose

/-- The start of the outgoing lane in step `n`. -/
def numU (n : ℕ) : ℕ := (exists_nums S₀ n).choose_spec.choose

/-- The turning point in step `n`. -/
def numK (n : ℕ) : ℕ := (exists_nums S₀ n).choose_spec.choose_spec.choose

theorem nums_spec (n : ℕ) : StepNum (numN S₀ n) (numU S₀ n) (numK S₀ n) (stages S₀ n).L
    (stages S₀ n).m (stages S₀ (n + 1)).L (stages S₀ (n + 1)).m ∧
    stepOf S₀ n = stepMap (numN S₀ n) (numU S₀ n) (numK S₀ n) :=
  (exists_nums S₀ n).choose_spec.choose_spec.choose_spec

/-- The composite of the step maps from stage `s + d` down to stage `s`. -/
def comp (s : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | d + 1 => comp s d ∘ stepOf S₀ (s + d)

theorem comp_zero (s : ℕ) : comp S₀ s 0 = id := rfl

theorem comp_succ (s d : ℕ) : comp S₀ s (d + 1) = comp S₀ s d ∘ stepOf S₀ (s + d) := rfl

theorem phi_comp (s d : ℕ) : (stages S₀ (s + d)).φ = (stages S₀ s).φ ∘ comp S₀ s d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show (stages S₀ (s + d + 1)).φ = _
    rw [phi_succ, ih, comp_succ]
    rfl

theorem stepOf_mapsTo (n : ℕ) :
    MapsTo (stepOf S₀ n) (rect (stages S₀ (n + 1)).L) (orect (stages S₀ n).L) := by
  obtain ⟨η, hs⟩ := stepData_stepOf S₀ n
  exact hs.mapsTo

theorem comp_mapsTo (s d : ℕ) :
    MapsTo (comp S₀ s d) (rect (stages S₀ (s + d)).L) (rect (stages S₀ s).L) := by
  induction d with
  | zero => exact fun p hp => hp
  | succ d ih =>
    intro p hp
    exact ih (orect_subset_rect _ (stepOf_mapsTo S₀ (s + d) hp))

/-- A piece: the block of links `[c, e]` and the affine map `(x, y) ↦ (α + σ x / P, β + σ y / P)`. -/
structure Piece where
  c : ℕ
  e : ℕ
  σ : ℝ
  P : ℝ
  α : ℝ
  β : ℝ

namespace Piece

/-- The height map of a piece. -/
def hgt (pc : Piece) (y : ℝ) : ℝ := pc.β + pc.σ * y / pc.P

/-- The horizontal map of a piece. -/
def hor (pc : Piece) (x : ℝ) : ℝ := pc.α + pc.σ * x / pc.P

/-- The heights covered by a piece. -/
def J (pc : Piece) : Set ℝ := pc.hgt '' Icc 0 1

/-- The outgoing lane of a step, over a piece in the right run. -/
def lane1 (N u : ℕ) (pc : Piece) : Piece :=
  ⟨pc.c * N - u, pc.e * N - u, pc.σ, N * pc.P, pc.α + pc.σ * u / (N * pc.P),
    pc.β + pc.σ / (N * pc.P)⟩

/-- The returning lane of a step. -/
def lane2 (N u k : ℕ) (pc : Piece) : Piece :=
  ⟨u + 2 * k + 1 - pc.e * N, u + 2 * k + 1 - pc.c * N, -pc.σ, N * pc.P,
    pc.α + pc.σ * ((u : ℝ) + 2 * k + 1) / (N * pc.P), pc.β + 5 * pc.σ / (N * pc.P)⟩

end Piece

open Piece

/-- `pc` is a piece of the chart of `[a, b]` (at stage `s`) at depth `d`. -/
structure IsPiece (s d a b : ℕ) (pc : Piece) : Prop where
  run : RunI (stages S₀ (s + d)).L (stages S₀ (s + d)).m pc.c pc.e
  sign : pc.σ = 1 ∨ pc.σ = -1
  scale : (6 : ℝ) ^ d ≤ pc.P
  formula : ∀ x ∈ Icc (pc.c : ℝ) pc.e, ∀ y ∈ Icc (0 : ℝ) 1,
    comp S₀ s d (x, y) = (pc.hor x, pc.hgt y)
  ends : (pc.σ = 1 ∧ pc.hor pc.c = a ∧ pc.hor pc.e = b) ∨
    (pc.σ = -1 ∧ pc.hor pc.c = b ∧ pc.hor pc.e = a)

/-- The children of a piece at stage `n`: one or two lanes. -/
def children (n : ℕ) (pc : Piece) : List Piece :=
  if (stages S₀ n).m + 1 ≤ pc.c then
    [lane1 (numN S₀ n) (numU S₀ n) pc, lane2 (numN S₀ n) (numU S₀ n) (numK S₀ n) pc]
  else [lane2 (numN S₀ n) (numU S₀ n) (numK S₀ n) pc]

/-- The pieces of the chart of `[a, b]` at stage `s`, at depth `d`. -/
def pieces (s a b : ℕ) : ℕ → List Piece
  | 0 => [⟨a, b, 1, 1, 0, 0⟩]
  | d + 1 => (pieces s a b d).flatMap (children S₀ (s + d))

variable {S₀}

theorem IsPiece.P_pos {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) : 0 < pc.P :=
  lt_of_lt_of_le (by positivity) h.scale

theorem IsPiece.child {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {ch : Piece}
    (hch : ch ∈ children S₀ (s + d) pc) : IsPiece S₀ s (d + 1) a b ch := by
  obtain ⟨hn, hM⟩ := nums_spec S₀ (s + d)
  have hrun0 := h.run
  have hmL : (stages S₀ (s + d)).m + 2 ≤ (stages S₀ (s + d)).L := (stages S₀ (s + d)).lt
  have hL' : (stages S₀ (s + (d + 1))).L = numU S₀ (s + d) + 2 * numK S₀ (s + d) := hn.hL'
  have hm' : (stages S₀ (s + (d + 1))).m = numK S₀ (s + d) := hn.hm'
  unfold children at hch
  generalize numN S₀ (s + d) = N at hn hM hch
  generalize numU S₀ (s + d) = u at hn hM hch hL'
  generalize numK S₀ (s + d) = k at hn hM hch hL' hm'
  generalize (stages S₀ (s + d)).L = L at hn hrun0 hmL
  generalize (stages S₀ (s + d)).m = m at hn hrun0 hmL hch
  obtain ⟨hu, hk⟩ := hn.nat
  have hN := hn.six_le
  have hP := h.P_pos
  have hN0 : (0 : ℝ) < N := hn.N_pos
  have hN6 : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have he1 : pc.e + 1 ≤ L := hrun0.e_lt hmL
  obtain ⟨hce, hrun⟩ := hrun0
  have hc1 : 1 ≤ pc.c := by rcases hrun with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
  have m1 := Nat.mul_le_mul_right N hc1
  have m2 := Nat.mul_le_mul_right N (show pc.c + 1 ≤ pc.e by omega)
  have m3 := Nat.mul_le_mul_right N he1
  simp only [Nat.succ_mul, one_mul] at m1 m2 m3
  have hscale : (6 : ℝ) ^ (d + 1) ≤ N * pc.P := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul hN6 h.scale (by positivity) hN0.le
  split_ifs at hch with hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    have hright : pc.c ≥ m + 1 := hc
    have m4 := Nat.mul_le_mul_right N hc
    simp only [Nat.succ_mul] at m4
    rcases hch with rfl | rfl
    · -- the outgoing lane
      have hcN : u ≤ pc.c * N := by omega
      have heN : u ≤ pc.e * N := by omega
      have hc' : ((pc.c * N - u : ℕ) : ℝ) = pc.c * N - u := by
        rw [Nat.cast_sub hcN]; push_cast; ring
      have he' : ((pc.e * N - u : ℕ) : ℝ) = pc.e * N - u := by
        rw [Nat.cast_sub heN]; push_cast; ring
      have hek : pc.e * N - u ≤ k := by omega
      refine ⟨?_, h.sign, hscale, ?_, ?_⟩
      · rw [hL', hm']
        exact ⟨by simp only [lane1]; omega, Or.inl ⟨by simp only [lane1]; omega,
          by simp only [lane1]; omega⟩⟩
      · intro x hx y hy
        simp only [lane1, hc', he'] at hx
        have hxk : x ≤ k := by
          have : (pc.e : ℝ) * N - u ≤ k := by rw [← he']; exact_mod_cast hek
          linarith [hx.2]
        rw [comp_succ, Function.comp_apply, hM, stepMap_of_le hxk]
        have hx' : ((u : ℝ) + x) / N ∈ Icc (pc.c : ℝ) pc.e := by
          constructor
          · rw [le_div_iff₀ hN0]; linarith [hx.1]
          · rw [div_le_iff₀ hN0]; linarith [hx.2]
        have hy' : (1 + y) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hy.1]) hN0.le
          · rw [div_le_iff₀ hN0]; linarith [hy.2]
        rw [h.formula _ hx' _ hy']
        simp only [hor, hgt, lane1, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      · simp only [hor, lane1, hc', he']
        rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
        · left
          simp only [hor] at h1 h2
          refine ⟨hs, ?_, ?_⟩
          · rw [← h1]; field_simp; ring
          · rw [← h2]; field_simp; ring
        · right
          simp only [hor] at h1 h2
          refine ⟨hs, ?_, ?_⟩
          · rw [← h1]; field_simp; ring
          · rw [← h2]; field_simp; ring
    · -- the returning lane, over the right run
      have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
      have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
      have hc' : ((u + 2 * k + 1 - pc.e * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.e * N := by
        rw [Nat.cast_sub hcN]; push_cast; ring
      have he' : ((u + 2 * k + 1 - pc.c * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.c * N := by
        rw [Nat.cast_sub hcN']; push_cast; ring
      have hk1 : k + 1 ≤ u + 2 * k + 1 - pc.e * N := by omega
      refine ⟨?_, ?_, hscale, ?_, ?_⟩
      · rw [hL', hm']
        exact ⟨by simp only [lane2]; omega, Or.inr ⟨by simp only [lane2]; omega,
          by simp only [lane2]; omega⟩⟩
      · simp only [lane2]
        rcases h.sign with hs | hs <;> [right; left] <;> simp [hs]
      · intro x hx y hy
        simp only [lane2, hc', he'] at hx
        have hxk : (k : ℝ) + 1 ≤ x := by
          have : (k : ℝ) + 1 ≤ u + 2 * k + 1 - pc.e * N := by rw [← hc']; exact_mod_cast hk1
          linarith [hx.1]
        rw [comp_succ, Function.comp_apply, hM, stepMap_of_ge hxk]
        have hx' : ((u : ℝ) + 2 * k + 1 - x) / N ∈ Icc (pc.c : ℝ) pc.e := by
          constructor
          · rw [le_div_iff₀ hN0]; linarith [hx.2]
          · rw [div_le_iff₀ hN0]; linarith [hx.1]
        have hy' : (5 - y) / N ∈ Icc (0 : ℝ) 1 := by
          constructor
          · exact div_nonneg (by linarith [hy.2]) hN0.le
          · rw [div_le_iff₀ hN0]; linarith [hy.1]
        rw [h.formula _ hx' _ hy']
        simp only [hor, hgt, lane2, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      · simp only [hor, lane2, hc', he']
        rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
        · right
          simp only [hor] at h1 h2
          refine ⟨by rw [hs], ?_, ?_⟩
          · rw [← h2]; field_simp; ring
          · rw [← h1]; field_simp; ring
        · left
          simp only [hor] at h1 h2
          refine ⟨by rw [hs]; ring, ?_, ?_⟩
          · rw [← h2]; field_simp; ring
          · rw [← h1]; field_simp; ring
  · -- only the returning lane
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    subst hch
    have hcN : pc.e * N ≤ u + 2 * k + 1 := by omega
    have hcN' : pc.c * N ≤ u + 2 * k + 1 := by omega
    have hc' : ((u + 2 * k + 1 - pc.e * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.e * N := by
      rw [Nat.cast_sub hcN]; push_cast; ring
    have he' : ((u + 2 * k + 1 - pc.c * N : ℕ) : ℝ) = u + 2 * k + 1 - pc.c * N := by
      rw [Nat.cast_sub hcN']; push_cast; ring
    have hk1 : k + 1 ≤ u + 2 * k + 1 - pc.e * N := by omega
    refine ⟨?_, ?_, hscale, ?_, ?_⟩
    · rw [hL', hm']
      exact ⟨by simp only [lane2]; omega, Or.inr ⟨by simp only [lane2]; omega,
        by simp only [lane2]; omega⟩⟩
    · simp only [lane2]
      rcases h.sign with hs | hs <;> [right; left] <;> simp [hs]
    · intro x hx y hy
      simp only [lane2, hc', he'] at hx
      have hxk : (k : ℝ) + 1 ≤ x := by
        have : (k : ℝ) + 1 ≤ u + 2 * k + 1 - pc.e * N := by rw [← hc']; exact_mod_cast hk1
        linarith [hx.1]
      rw [comp_succ, Function.comp_apply, hM, stepMap_of_ge hxk]
      have hx' : ((u : ℝ) + 2 * k + 1 - x) / N ∈ Icc (pc.c : ℝ) pc.e := by
        constructor
        · rw [le_div_iff₀ hN0]; linarith [hx.2]
        · rw [div_le_iff₀ hN0]; linarith [hx.1]
      have hy' : (5 - y) / N ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (by linarith [hy.2]) hN0.le
        · rw [div_le_iff₀ hN0]; linarith [hy.1]
      rw [h.formula _ hx' _ hy']
      simp only [hor, hgt, lane2, Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    · simp only [hor, lane2, hc', he']
      rcases h.ends with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
      · right
        simp only [hor] at h1 h2
        refine ⟨by rw [hs], ?_, ?_⟩
        · rw [← h2]; field_simp; ring
        · rw [← h1]; field_simp; ring
      · left
        simp only [hor] at h1 h2
        refine ⟨by rw [hs]; ring, ?_, ?_⟩
        · rw [← h2]; field_simp; ring
        · rw [← h1]; field_simp; ring

theorem isPiece_base {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    IsPiece S₀ s 0 a b ⟨a, b, 1, 1, 0, 0⟩ where
  run := hab
  sign := Or.inl rfl
  scale := by simp
  formula x _ y _ := by simp [comp_zero, hor, hgt]
  ends := Or.inl ⟨rfl, by simp [hor], by simp [hor]⟩

theorem isPiece_of_mem {s a b : ℕ} (hab : RunI (stages S₀ s).L (stages S₀ s).m a b) :
    ∀ d, ∀ pc ∈ pieces S₀ s a b d, IsPiece S₀ s d a b pc := by
  intro d
  induction d with
  | zero =>
    intro pc hpc
    simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hpc
    subst hpc
    exact isPiece_base hab
  | succ d ih =>
    intro pc hpc
    obtain ⟨pc₀, hpc₀, hch⟩ := List.mem_flatMap.1 hpc
    exact (ih pc₀ hpc₀).child hch

namespace Piece

/-- The inverse of the height map. -/
def hinv (pc : Piece) (t : ℝ) : ℝ := (t - pc.β) * pc.P / pc.σ

end Piece

theorem Piece.hor_eq (pc : Piece) (x : ℝ) :
    pc.hor x = pc.α + pc.σ * (x / pc.P) := by
  simp only [hor]; ring

theorem IsPiece.hor_mem_Icc {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) {x : ℝ}
    (hx : x ∈ Icc (pc.c : ℝ) pc.e) : pc.hor x ∈ Icc (a : ℝ) b := by
  have hP := h.P_pos
  have h1 : (pc.c : ℝ) / pc.P ≤ x / pc.P := by gcongr; exact hx.1
  have h2 : x / pc.P ≤ (pc.e : ℝ) / pc.P := by gcongr; exact hx.2
  have := h.ends
  simp only [Piece.hor_eq] at this ⊢
  rcases this with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs] at ha hb ⊢ <;>
    constructor <;> linarith

theorem IsPiece.box_subset_rect {s d a b : ℕ} {pc : Piece} (h : IsPiece S₀ s d a b pc) :
    Icc (pc.c : ℝ) pc.e ×ˢ Icc (0 : ℝ) 1 ⊆ rect (stages S₀ (s + d)).L := by
  have he := h.run.e_lt (stages S₀ (s + d)).lt
  have he' : (pc.e : ℝ) + 1 ≤ (stages S₀ (s + d)).L := by exact_mod_cast he
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨le_trans (Nat.cast_nonneg _) hx.1, by linarith [hx.2]⟩, hy⟩

end Chains

end

end Erdos910.Rudin


