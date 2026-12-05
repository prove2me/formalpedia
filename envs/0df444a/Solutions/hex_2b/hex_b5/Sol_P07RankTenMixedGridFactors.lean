-- Prove2me | solution 1 for P07RankTenMixedGridFactors
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T15:53:47.845844+00:00
-- url     : https://prove2.me/submissions/6bc3cdcf-c522-4c30-b26b-666292aa00a5

import Definitions.hex_fc.hex_5d.Def_P07MixedGrid
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07Pivot

/-- If a matrix has rank at most `n` and contains an `n`-dimensional identity
    minor, every entry is reconstructed from its pivot rows and columns. -/
theorem factor_of_full_identity_minor
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : Nat}
    (M : Matrix ι ι (ZMod 2)) (r c : Fin n → ι)
    (hminor : M.submatrix r c = 1) (hrank : M.rank ≤ n) :
    ∀ u v : ι, M u v = ∑ i : Fin n, M u (c i) * M (r i) v := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro u v
  let f : Fin n ⊕ Unit → ι := Sum.elim r (fun _ => u)
  let g : Fin n ⊕ Unit → ι := Sum.elim c (fun _ => v)
  let N := M.submatrix f g
  let B : Matrix (Fin n) Unit (ZMod 2) := fun i _ => M (r i) v
  let C : Matrix Unit (Fin n) (ZMod 2) := fun _ i => M u (c i)
  let D : Matrix Unit Unit (ZMod 2) := fun _ _ => M u v
  have hblock : N = Matrix.fromBlocks 1 B C D := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        have h := congrFun (congrFun hminor i) j
        simpa [N, f, g] using h
      | inr j => cases j; rfl
    | inr i =>
      cases i
      cases j with
      | inl j => rfl
      | inr j => cases j; rfl
  have hdet : N.det = 0 := by
    by_contra hne
    have hfull := Matrix.rank_of_det_ne_zero hne
    have hle := Matrix.rank_submatrix_le M f g
    change N.rank ≤ M.rank at hle
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hfull
    omega
  rw [hblock, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique] at hdet
  simp only [Matrix.sub_apply, Matrix.mul_apply] at hdet
  change M u v - ∑ i : Fin n, M u (c i) * M (r i) v = 0 at hdet
  exact sub_eq_zero.mp hdet


end P07Pivot

namespace P07FourForm.Gram

private def rows : Fin 10 → Pair :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩,
    ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩,
    ab 0 0, ab 0 1, ab 1 0, ab 1 1]

private def cols : Fin 10 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩,
    ab 1 1, ab 1 0, ab 0 1, ab 0 0]

private def aaCols : Fin 6 → Pair :=
  ![⟨{2, 3}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 2}, by decide⟩,
    ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 1}, by decide⟩]

private theorem pair_comm (g : Finset (Fin 8) → ZMod 2) (p q : Pair) :
    pairing g p q = pairing g q p := by
  by_cases hd : Disjoint p.1 q.1
  · have hd' : Disjoint q.1 p.1 := hd.symm
    simp [pairing, hd, hd', Finset.union_comm]
  · have hd' : ¬Disjoint q.1 p.1 := fun h => hd h.symm
    simp [pairing, hd, hd']

private theorem mixed_aa_zero
    (g : Finset (Fin 8) → ZMod 2)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (a b : Fin 4) (i : Fin 6) : pairing g (ab a b) (aaCols i) = 0 := by
  have shape : ∀ a b : Fin 4, ∀ i : Fin 6,
      let x := (ab a b).1
      let y := (aaCols i).1
      ¬Disjoint x y ∨
        (Disjoint x y ∧ (x ∪ y).card = 4 ∧
          ((x ∪ y) ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3) := by decide
  rcases shape a b i with hn | ⟨hd, hc, hcount⟩
  · simp [pairing, hn]
  · simp only [pairing, hd, ↓reduceIte]
    exact h3 _ hc hcount

/-- Rank at most ten forces the mixed block to be the Gram matrix of the
    explicit four-dimensional symplectic pivot coordinates. -/
theorem mixed_block_symplectic_gram
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    ∀ a b c d : Fin 4,
      pairing g (ab a b) (ab c d) =
        P07Segre.symp (coordinates g a b) (coordinates g c d) := by
  classical
  have hA' : ∀ s : Finset (Fin 8), s = {0, 1, 2, 3} → g s = 1 := by
    intro s hs
    simpa only [hs] using hA
  have hAB' : ∀ s : Finset (Fin 8), s = {0, 1, 4, 5} → g s = 1 := by
    intro s hs
    simpa only [hs] using hAB
  have hminor : (pairing g).submatrix rows cols =
      (1 : Matrix (Fin 10) (Fin 10) (ZMod 2)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairing, rows, cols, ab] <;>
      first
      | apply hA' <;> decide
      | apply hAB' <;> decide
      | apply h3 <;> decide
  intro a b c d
  have h0 := mixed_aa_zero g h3 a b 0
  have h1 := mixed_aa_zero g h3 a b 1
  have h2 := mixed_aa_zero g h3 a b 2
  have h3' := mixed_aa_zero g h3 a b 3
  have h4 := mixed_aa_zero g h3 a b 4
  have h5 := mixed_aa_zero g h3 a b 5
  simp [aaCols] at h0 h1 h2 h3' h4 h5
  have hp := P07Pivot.factor_of_full_identity_minor (pairing g) rows cols hminor hrank (ab a b) (ab c d)
  simp [Fin.sum_univ_succ, rows, cols, h0, h1, h2, h3', h4, h5] at hp
  rw [pair_comm g (ab 0 0) (ab c d), pair_comm g (ab 0 1) (ab c d),
    pair_comm g (ab 1 0) (ab c d), pair_comm g (ab 1 1) (ab c d)] at hp
  simpa [coordinates, P07Segre.symp, add_comm, add_left_comm, add_assoc] using hp


private theorem pair_cross (g : Finset (Fin 8) → ZMod 2) (a b c d : Fin 4) :
    pairing g (ab a b) (ab c d) = pairing g (ab a d) (ab c b) := by
  have shape : ∀ a b c d : Fin 4,
      (Disjoint (ab a b).1 (ab c d).1 ↔ Disjoint (ab a d).1 (ab c b).1) ∧
      ((ab a b).1 ∪ (ab c d).1 = (ab a d).1 ∪ (ab c b).1) := by decide
  rcases shape a b c d with ⟨hd, hu⟩
  simp only [pairing, hd, hu]

/-- The mixed-block pivot coordinates factor on the whole four-by-four grid. -/
theorem mixed_block_grid_factors
    (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (pairing g).rank ≤ 10) :
    ∀ a b : Fin 4, coordinates g a b =
      ![(coordinates g a 0) 0 * (coordinates g 0 b) 0,
        (coordinates g a 0) 0 * (coordinates g 0 b) 1,
        (coordinates g a 0) 2 * (coordinates g 0 b) 0,
        (coordinates g a 0) 2 * (coordinates g 0 b) 1] := by
  classical
  let v : Fin 4 → Fin 4 → P07Segre.FourSpace := coordinates g
  change ∀ a b, v a b =
    ![(v a 0) 0 * (v 0 b) 0, (v a 0) 0 * (v 0 b) 1,
      (v a 0) 2 * (v 0 b) 0, (v a 0) 2 * (v 0 b) 1]
  have cross (a b c d : Fin 4) :
      P07Segre.symp (v a b) (v c d) = P07Segre.symp (v a d) (v c b) := by
    rw [← mixed_block_symplectic_gram g hA hAB h3 hrank a b c d,
      ← mixed_block_symplectic_gram g hA hAB h3 hrank a d c b]
    exact pair_cross g a b c d
  have overlapRow : ∀ a b d : Fin 4, ¬Disjoint (ab a b).1 (ab a d).1 := by decide
  have overlapCol : ∀ a c b : Fin 4, ¬Disjoint (ab a b).1 (ab c b).1 := by decide
  have rowzero (a b d : Fin 4) : P07Segre.symp (v a b) (v a d) = 0 := by
    rw [← mixed_block_symplectic_gram g hA hAB h3 hrank a b a d]
    simp [pairing, overlapRow]
  have colzero (a c b : Fin 4) : P07Segre.symp (v a b) (v c b) = 0 := by
    rw [← mixed_block_symplectic_gram g hA hAB h3 hrank a b c b]
    simp [pairing, overlapCol]
  have hAB' : ∀ s : Finset (Fin 8), s = {0, 1, 4, 5} → g s = 1 := by
    intro s hs
    simpa only [hs] using hAB
  have h00 : v 0 0 = ![1, 0, 0, 0] := by
    funext i
    fin_cases i <;> simp [v, coordinates, ab, pairing] <;>
      apply hAB' <;> decide
  have h01 : v 0 1 = ![0, 1, 0, 0] := by
    funext i
    fin_cases i <;> simp [v, coordinates, ab, pairing] <;>
      apply hAB' <;> decide
  have h10 : v 1 0 = ![0, 0, 1, 0] := by
    funext i
    fin_cases i <;> simp [v, coordinates, ab, pairing] <;>
      apply hAB' <;> decide
  have h11 : v 1 1 = ![0, 0, 0, 1] := by
    funext i
    fin_cases i <;> simp [v, coordinates, ab, pairing] <;>
      apply hAB' <;> decide
  have r02 (b : Fin 4) : (v 0 b) 2 = 0 := by
    have h := rowzero 0 b 1
    rw [h01] at h
    simpa [P07Segre.symp] using h
  have r03 (b : Fin 4) : (v 0 b) 3 = 0 := by
    have h := rowzero 0 b 0
    rw [h00] at h
    simpa [P07Segre.symp] using h
  have r10 (b : Fin 4) : (v 1 b) 0 = 0 := by
    have h := rowzero 1 b 1
    rw [h11] at h
    simpa [P07Segre.symp] using h
  have r11 (b : Fin 4) : (v 1 b) 1 = 0 := by
    have h := rowzero 1 b 0
    rw [h10] at h
    simpa [P07Segre.symp] using h
  have c01 (a : Fin 4) : (v a 0) 1 = 0 := by
    have h := colzero a 1 0
    rw [h10] at h
    simpa [P07Segre.symp] using h
  have c03 (a : Fin 4) : (v a 0) 3 = 0 := by
    have h := colzero a 0 0
    rw [h00] at h
    simpa [P07Segre.symp] using h
  have c10 (a : Fin 4) : (v a 1) 0 = 0 := by
    have h := colzero a 1 1
    rw [h11] at h
    simpa [P07Segre.symp] using h
  have c12 (a : Fin 4) : (v a 1) 2 = 0 := by
    have h := colzero a 0 1
    rw [h01] at h
    simpa [P07Segre.symp] using h
  have gamma0 (b : Fin 4) : (v 1 b) 2 = (v 0 b) 0 := by
    have h := cross 0 b 1 1
    rw [h11, h01] at h
    simpa [P07Segre.symp] using h.symm
  have gamma1 (b : Fin 4) : (v 1 b) 3 = (v 0 b) 1 := by
    have h := cross 0 b 1 0
    rw [h10, h00] at h
    simpa [P07Segre.symp] using h.symm
  have alpha0 (a : Fin 4) : (v a 1) 1 = (v a 0) 0 := by
    have h := cross a 0 1 1
    rw [h11, h10] at h
    simpa [P07Segre.symp] using h.symm
  have alpha1 (a : Fin 4) : (v a 1) 3 = (v a 0) 2 := by
    have h := cross a 0 0 1
    rw [h01, h00] at h
    simpa [P07Segre.symp] using h.symm
  intro a b
  have k3 : (v a b) 3 = (v a 0) 2 * (v 0 b) 1 := by
    have h := cross a b 0 0
    simpa [P07Segre.symp, h00, c01 a, c03 a, r02 b, r03 b] using h
  have k2 : (v a b) 2 = (v a 0) 2 * (v 0 b) 0 := by
    have h := cross a b 0 1
    simpa [P07Segre.symp, h01, c10 a, c12 a, alpha1 a, r02 b, r03 b] using h
  have k1 : (v a b) 1 = (v a 0) 0 * (v 0 b) 1 := by
    have h := cross a b 1 0
    simpa [P07Segre.symp, h10, c01 a, c03 a, r10 b, r11 b, gamma1 b] using h
  have k0 : (v a b) 0 = (v a 0) 0 * (v 0 b) 0 := by
    have h := cross a b 1 1
    simpa [P07Segre.symp, h11, c10 a, c12 a, alpha0 a, r10 b, r11 b, gamma0 b] using h
  funext i
  fin_cases i <;> simp [k0, k1, k2, k3]


end P07FourForm.Gram

theorem solution (g : Finset (Fin 8) → ZMod 2)
    (hA : g {0, 1, 2, 3} = 1)
    (hAB : g {0, 1, 4, 5} = 1)
    (h3 : ∀ s : Finset (Fin 8), s.card = 4 →
      (s ∩ ({0, 1, 2, 3} : Finset (Fin 8))).card = 3 → g s = 0)
    (hrank : (P07FourForm.pairing g).rank ≤ 10) :
    ∀ a b : Fin 4, P07FourForm.Gram.coordinates g a b =
      ![(P07FourForm.Gram.coordinates g a 0) 0 * (P07FourForm.Gram.coordinates g 0 b) 0,
        (P07FourForm.Gram.coordinates g a 0) 0 * (P07FourForm.Gram.coordinates g 0 b) 1,
        (P07FourForm.Gram.coordinates g a 0) 2 * (P07FourForm.Gram.coordinates g 0 b) 0,
        (P07FourForm.Gram.coordinates g a 0) 2 * (P07FourForm.Gram.coordinates g 0 b) 1] :=
  P07FourForm.Gram.mixed_block_grid_factors g hA hAB h3 hrank

#print axioms solution
