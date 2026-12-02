-- Prove2me | solution 1 for QSampVerif.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-02T18:27:41.933147+00:00
-- url     : https://prove2.me/submissions/d8acf43a-8584-4e1a-8fc1-5748657b0cc0

import Definitions.hex_80.hex_ea.Def_QSampVerif_cssGroup
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

-- From Definitions/QSampVerif_SteaneBase.lean

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms
open scoped Matrix

/-- The seven nonzero binary columns, ordered by their binary values. -/
def checkMatrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

/-- The row space used for both types of check in the seven-qubit Steane code. -/
def checkSpace : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  LinearMap.range checkMatrix.vecMulLinear

/-- The word representing the transversal logical Pauli. -/
def transversalWord : Fin 7 → ZMod 2 := fun _ => 1

/-- The Hamming weight of a binary word. -/
def binaryWeight {ι : Type*} [Fintype ι] (x : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

lemma mem_binDual_checkSpace_iff (x : Fin 7 → ZMod 2) :
    x ∈ binDual checkSpace ↔ checkMatrix *ᵥ x = 0 := by
  change (∀ w ∈ checkSpace, w ⬝ᵥ x = 0) ↔ _
  constructor
  · intro h
    ext i
    have hw : checkMatrix.row i ∈ checkSpace :=
      ⟨Pi.single i 1, Matrix.single_one_vecMul i checkMatrix⟩
    exact h _ hw
  · rintro hx _ ⟨a, rfl⟩
    change (a ᵥ* checkMatrix) ⬝ᵥ x = 0
    rw [← Matrix.dotProduct_mulVec, hx, dotProduct_zero]

private lemma coefficients_injective : Function.Injective checkMatrix.vecMulLinear := by
  decide

lemma finrank_checkSpace : Module.finrank (ZMod 2) checkSpace = 3 := by
  rw [checkSpace, LinearMap.finrank_range_of_inj coefficients_injective]
  simp

private lemma checkSpace_orthogonal_coefficients :
    ∀ a : Fin 3 → ZMod 2, checkMatrix *ᵥ (a ᵥ* checkMatrix) = 0 := by
  decide

lemma checkSpace_le_binDual : checkSpace ≤ binDual checkSpace := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  exact (mem_binDual_checkSpace_iff _).2 (checkSpace_orthogonal_coefficients a)

lemma transversalWord_mem_binDual : transversalWord ∈ binDual checkSpace := by
  rw [mem_binDual_checkSpace_iff]
  decide

private lemma coefficients_even :
    ∀ a : Fin 3 → ZMod 2, transversalWord ⬝ᵥ (a ᵥ* checkMatrix) = 0 := by
  decide

lemma checkSpace_even {x : Fin 7 → ZMod 2} (hx : x ∈ checkSpace) : transversalWord ⬝ᵥ x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  exact coefficients_even a

lemma transversalWord_odd : transversalWord ⬝ᵥ transversalWord = 1 := by decide

set_option maxRecDepth 8192 in
private lemma coordinate_decomposition : ∀ x : Fin 7 → ZMod 2, checkMatrix *ᵥ x = 0 →
    ∃ (a : Fin 3 → ZMod 2) (b : ZMod 2), x = a ᵥ* checkMatrix + b • transversalWord := by
  decide

/-- Each binary word orthogonal to the checks has a check-space part and one parity bit. -/
lemma mem_binDual_checkSpace_iff_parts (x : Fin 7 → ZMod 2) :
    x ∈ binDual checkSpace ↔ ∃ u ∈ checkSpace, ∃ b : ZMod 2, x = u + b • transversalWord := by
  constructor
  · intro hx
    obtain ⟨a, b, hab⟩ := coordinate_decomposition x ((mem_binDual_checkSpace_iff x).1 hx)
    exact ⟨a ᵥ* checkMatrix, ⟨a, rfl⟩, b, hab⟩
  · rintro ⟨u, hu, b, rfl⟩
    exact (binDual checkSpace).add_mem (checkSpace_le_binDual hu)
      ((binDual checkSpace).smul_mem b transversalWord_mem_binDual)

/-- Inside the dual, the check space is exactly the even-parity subspace. -/
lemma mem_checkSpace_iff (x : Fin 7 → ZMod 2) :
    x ∈ checkSpace ↔ x ∈ binDual checkSpace ∧ transversalWord ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    exact ⟨checkSpace_le_binDual hx, checkSpace_even hx⟩
  · rintro ⟨hx, hxEven⟩
    obtain ⟨u, hu, b, rfl⟩ := (mem_binDual_checkSpace_iff_parts x).1 hx
    have hb : b = 0 := by simpa [dotProduct_add, dotProduct_smul, checkSpace_even hu,
      transversalWord_odd] using hxEven
    simpa [hb] using hu

private lemma odd_coset_weight :
    ∀ a : Fin 3 → ZMod 2, 3 ≤ binaryWeight (a ᵥ* checkMatrix + transversalWord) := by
  decide

private lemma bit_cases : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

/-- A dual word outside the check space acts as a nontrivial binary logical operator. -/
lemma logical_weight_ge_three {x : Fin 7 → ZMod 2}
    (hx : x ∈ binDual checkSpace) (hNotCheck : x ∉ checkSpace) : 3 ≤ binaryWeight x := by
  obtain ⟨u, hu, b, rfl⟩ := (mem_binDual_checkSpace_iff_parts x).1 hx
  have hb : b = 1 := by
    rcases bit_cases b with hb | hb
    · exact (hNotCheck (by simpa [hb] using hu)).elim
    · exact hb
  obtain ⟨a, rfl⟩ := hu
  simpa [hb] using odd_coset_weight a

/-- A weight-three word that attains the minimum in the odd coset. -/
def minimalLogicalWord : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0]

lemma minimalLogicalWord_mem_binDual : minimalLogicalWord ∈ binDual checkSpace := by
  rw [mem_binDual_checkSpace_iff]
  decide

lemma minimalLogicalWord_not_mem_checkSpace : minimalLogicalWord ∉ checkSpace := by
  intro hw
  have h := checkSpace_even hw
  have hp : transversalWord ⬝ᵥ minimalLogicalWord = 1 := by decide
  rw [hp] at h
  contradiction

lemma binaryWeight_minimalLogicalWord : binaryWeight minimalLogicalWord = 3 := by decide

end QSampVerif.Steane

-- From Definitions/QSampVerif_SteaneConcatenation.lean

/-!
# Binary check spaces for concatenated Steane codes

The inner checks constrain each block to the inner binary dual. The outer
checks constrain the seven block parities. The dual has the same block
constraints and the outer dual condition on parities. This gives a recursive
syndrome test and an exact formula for the minimum weight of an odd dual word.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms
open scoped Matrix

private def ones {n : ℕ} : Fin n → ZMod 2 := fun _ => 1

private def parity {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 := ∑ i, x i

private lemma dot_ones_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : x ⬝ᵥ ones = parity x := by
  simp [ones, parity, dotProduct]

private lemma ones_dot_eq_parity {n : ℕ} (x : Fin n → ZMod 2) : ones ⬝ᵥ x = parity x := by
  rw [dotProduct_comm, dot_ones_eq_parity]

private lemma parity_add {n : ℕ} (x y : Fin n → ZMod 2) :
    parity (x + y) = parity x + parity y := by
  simp [parity, Finset.sum_add_distrib]

private lemma parity_smul {n : ℕ} (a : ZMod 2) (x : Fin n → ZMod 2) :
    parity (a • x) = a * parity x := by
  simp [parity, Finset.mul_sum]

private lemma parity_zero {n : ℕ} : parity (0 : Fin n → ZMod 2) = 0 := by simp [parity]

/-- Restrict a word to one of its seven consecutive blocks. -/
def block {n : ℕ} (x : Fin (7 * n) → ZMod 2) (i : Fin 7) : Fin n → ZMod 2 :=
  fun j => x (finProdFinEquiv (i, j))

private def pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) : Fin (7 * n) → ZMod 2 :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] private lemma block_pack {n : ℕ} (x : Fin 7 → Fin n → ZMod 2) (i : Fin 7) :
    block (pack x) i = x i := by
  ext j
  simp [block, pack]

/-- The seven logical parities of a word grouped into its inner blocks. -/
def blockParity {n : ℕ} (x : Fin (7 * n) → ZMod 2) : Fin 7 → ZMod 2 :=
  fun i => parity (block x i)

private lemma dot_blocks {n : ℕ} (x y : Fin (7 * n) → ZMod 2) :
    x ⬝ᵥ y = ∑ i, block x i ⬝ᵥ block y i := by
  rw [dotProduct, ← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => x j * y j), Fintype.sum_prod_type]
  rfl

private lemma parity_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    parity x = parity (blockParity x) := by
  rw [← dot_ones_eq_parity, dot_blocks]
  exact Finset.sum_congr rfl fun i _ => dot_ones_eq_parity (block x i)

/-- One round of Steane concatenation. Each inner block must pass the inner checks, and
its logical parity participates in the seven-bit Steane check space. -/
def concatCheck {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin (7 * n) → ZMod 2) where
  carrier := {x | (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace}
  zero_mem' := by
    change (∀ _ : Fin 7, (0 : Fin n → ZMod 2) ∈ binDual C) ∧
      (fun _ : Fin 7 => parity (0 : Fin n → ZMod 2)) ∈ checkSpace
    simp only [parity_zero]
    exact ⟨fun _ => (binDual C).zero_mem, checkSpace.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx, hpx⟩ ⟨hy, hpy⟩
    change (∀ i : Fin 7, block x i + block y i ∈ binDual C) ∧
      (fun i : Fin 7 => parity (block x i + block y i)) ∈ checkSpace
    simp only [parity_add]
    exact ⟨fun i => (binDual C).add_mem (hx i) (hy i), checkSpace.add_mem hpx hpy⟩
  smul_mem' := by
    rintro a x ⟨hx, hpx⟩
    change (∀ i : Fin 7, a • block x i ∈ binDual C) ∧
      (fun i : Fin 7 => parity (a • block x i)) ∈ checkSpace
    simp only [parity_smul]
    exact ⟨fun i => (binDual C).smul_mem a (hx i), checkSpace.smul_mem a hpx⟩

private def HasParityDescription {n : ℕ}
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∀ x, x ∈ C ↔ x ∈ binDual C ∧ parity x = 0

private lemma ones_mem_binDual {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) : ones ∈ binDual C := by
  intro u hu
  rw [dot_ones_eq_parity]
  exact ((hC u).1 hu).2

private lemma dot_dual_eq {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1)
    {x y : Fin n → ZMod 2} (hx : x ∈ binDual C) (hy : y ∈ binDual C) :
    x ⬝ᵥ y = parity x * parity y := by
  have hOne := ones_mem_binDual hC
  have hPart : x - parity x • ones ∈ C := by
    apply (hC _).2
    refine ⟨(binDual C).sub_mem hx ((binDual C).smul_mem _ hOne), ?_⟩
    rw [sub_eq_add_neg, ← neg_smul, parity_add, parity_smul, hOdd, mul_one, add_neg_cancel]
  have hDot := hy _ hPart
  rwa [sub_dotProduct, smul_dotProduct, ones_dot_eq_parity, smul_eq_mul, sub_eq_zero] at hDot

private lemma mem_binDual_concatCheck_iff {n : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : HasParityDescription C)
    (hOdd : parity (ones : Fin n → ZMod 2) = 1) (x : Fin (7 * n) → ZMod 2) :
    x ∈ binDual (concatCheck C) ↔
      (∀ i : Fin 7, block x i ∈ binDual C) ∧ blockParity x ∈ binDual checkSpace := by
  have hOne := ones_mem_binDual hC
  constructor
  · intro hx
    have hInner (i : Fin 7) : block x i ∈ binDual C := by
      intro c hc
      let y := pack (Pi.single i c)
      have hBlock (j : Fin 7) : block y j = if j = i then c else 0 := by
        simp [y, Pi.single_apply]
      have hy : y ∈ concatCheck C := by
        change (∀ j, block y j ∈ binDual C) ∧ blockParity y ∈ checkSpace
        constructor
        · intro j
          rw [hBlock]
          split_ifs
          · exact ((hC c).1 hc).1
          · exact (binDual C).zero_mem
        · have hp : blockParity y = 0 := by
            ext j
            simp only [blockParity, hBlock, Pi.zero_apply]
            split_ifs
            · exact ((hC c).1 hc).2
            · exact parity_zero
          rw [hp]
          exact checkSpace.zero_mem
      have h := hx y hy
      rw [dot_blocks, Finset.sum_eq_single i] at h
      · simpa [hBlock] using h
      · intro j _ hji
        simp [hBlock, hji]
      · simp
    refine ⟨hInner, ?_⟩
    intro a ha
    let y := pack (fun i => a i • (ones : Fin n → ZMod 2))
    have hBlock (i : Fin 7) : block y i = a i • ones := block_pack _ _
    have hy : y ∈ concatCheck C := by
      change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace
      have hp : blockParity y = a := by
        ext i
        simp [blockParity, hBlock, parity_smul, hOdd]
      exact ⟨fun i => hBlock i ▸ (binDual C).smul_mem (a i) hOne, hp ▸ ha⟩
    have h := hx y hy
    rw [dot_blocks] at h
    simp_rw [hBlock, smul_dotProduct, ones_dot_eq_parity, smul_eq_mul] at h
    exact h
  · rintro ⟨hx, hpx⟩ y hy
    change (∀ i, block y i ∈ binDual C) ∧ blockParity y ∈ checkSpace at hy
    rw [dot_blocks]
    simp_rw [dot_dual_eq hC hOdd (hy.1 _) (hx _)]
    exact hpx (blockParity y) hy.2

private lemma concatCheck_parity {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1) :
    HasParityDescription (concatCheck C) := by
  intro x
  change ((∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace) ↔ _
  rw [mem_checkSpace_iff, mem_binDual_concatCheck_iff hC hOdd, parity_blocks]
  rw [show transversalWord ⬝ᵥ blockParity x = parity (blockParity x) from ones_dot_eq_parity _]
  exact and_assoc.symm

private lemma weight_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    binaryWeight x = ∑ i, binaryWeight (block x i) := by
  simp only [binaryWeight, Finset.card_filter]
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 7 × Fin n ≃ _)
    (fun j : Fin (7 * n) => if x j ≠ 0 then 1 else 0), Fintype.sum_prod_type]
  rfl

private lemma weight_mul_eq_sum {ι : Type*} [Fintype ι] (x : ι → ZMod 2) (d : ℕ) :
    binaryWeight x * d = ∑ i, if x i ≠ 0 then d else 0 := by
  simp [Finset.sum_ite, binaryWeight]

private lemma binary_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private def LogicalWeight {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) : Prop :=
  IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ binaryWeight x = w} d

private lemma concatCheck_weight {n d : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : HasParityDescription C) (hOdd : parity (ones : Fin n → ZMod 2) = 1)
    (hWeight : LogicalWeight C d) : LogicalWeight (concatCheck C) (3 * d) := by
  constructor
  · obtain ⟨z, hz, hzNot, hzWeight⟩ := hWeight.1
    have hzParity : parity z = 1 := by
      rcases binary_cases (parity z) with h | h
      · exact (hzNot ((hC z).2 ⟨hz, h⟩)).elim
      · exact h
    let x := pack (fun i => minimalLogicalWord i • z)
    have hxBlock (i : Fin 7) : block x i = minimalLogicalWord i • z := block_pack _ _
    have hxParity : blockParity x = minimalLogicalWord := by
      ext i
      simp [blockParity, hxBlock, parity_smul, hzParity]
    have hx : x ∈ binDual (concatCheck C) := by
      apply (mem_binDual_concatCheck_iff hC hOdd x).2
      exact ⟨fun i => hxBlock i ▸ (binDual C).smul_mem _ hz,
        hxParity ▸ minimalLogicalWord_mem_binDual⟩
    refine ⟨x, hx, ?_, ?_⟩
    · intro hxCheck
      change (∀ i, block x i ∈ binDual C) ∧ blockParity x ∈ checkSpace at hxCheck
      exact minimalLogicalWord_not_mem_checkSpace (hxParity ▸ hxCheck.2)
    · rw [weight_blocks]
      have hi (i : Fin 7) : binaryWeight (block x i) = if minimalLogicalWord i ≠ 0 then d else 0 := by
        rw [hxBlock i]
        rcases binary_cases (minimalLogicalWord i) with h | h
        · simp [h, binaryWeight]
        · simp [h, hzWeight]
      simp_rw [hi]
      rw [← weight_mul_eq_sum, binaryWeight_minimalLogicalWord]
  · rintro w ⟨x, hx, hxNot, rfl⟩
    have hxDual := (mem_binDual_concatCheck_iff hC hOdd x).1 hx
    have hxNotCheck : blockParity x ∉ checkSpace := fun h => hxNot ⟨hxDual.1, h⟩
    have hThree := logical_weight_ge_three hxDual.2 hxNotCheck
    have hi (i : Fin 7) : (if blockParity x i ≠ 0 then d else 0) ≤ binaryWeight (block x i) := by
      split_ifs with h
      · apply hWeight.2
        refine ⟨block x i, hxDual.1 i, ?_, rfl⟩
        exact fun hm => h (((hC _).1 hm).2)
      · exact Nat.zero_le _
    calc
      3 * d ≤ binaryWeight (blockParity x) * d := Nat.mul_le_mul_right d hThree
      _ = ∑ i, if blockParity x i ≠ 0 then d else 0 := weight_mul_eq_sum _ _
      _ ≤ ∑ i, binaryWeight (block x i) := Finset.sum_le_sum fun i _ => hi i
      _ = binaryWeight x := (weight_blocks x).symm

/-- At depth zero the single wire has no checks; each successive step concatenates
seven copies of the inner code using the seven-qubit Steane check space. -/
def checks : (v : ℕ) → Submodule (ZMod 2) (Fin (7 ^ v) → ZMod 2)
  | 0 => ⊥
  | v + 1 => (pow_succ' 7 v).symm ▸ concatCheck (checks v)

private lemma parity_ones_pow (v : ℕ) : parity (ones : Fin (7 ^ v) → ZMod 2) = 1 := by
  simp [parity, ones, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma checks_parity_zero : HasParityDescription (checks 0) := by
  intro x
  let bottom : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊥
  change x ∈ bottom ↔ x ∈ binDual bottom ∧ parity x = 0
  have hx : x ∈ binDual bottom := by
    intro w hw
    have hw0 : w = 0 := (Submodule.mem_bot (ZMod 2)).1 hw
    simp [hw0]
  have hp : parity x = x 0 := Fin.sum_univ_one _
  rw [hp, and_iff_right hx]
  exact ⟨fun h => congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0,
    fun h => (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)⟩

private lemma parity_cast {n n' : ℕ} (h : n = n') (C : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    HasParityDescription (h ▸ C) ↔ HasParityDescription C := by
  subst n'
  rfl

private lemma checks_parity (v : ℕ) : HasParityDescription (checks v) := by
  induction v with
  | zero => exact checks_parity_zero
  | succ v ih =>
    rw [checks, parity_cast]
    exact concatCheck_parity ih (parity_ones_pow v)

/-- The check space at every depth is the even-parity part of its binary dual. -/
lemma mem_checks_iff (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) :
    x ∈ checks v ↔ x ∈ binDual (checks v) ∧ (∑ i, x i) = 0 :=
  checks_parity v x

/-- The same self-orthogonal check space can be used for both Pauli types. -/
lemma checks_le_binDual (v : ℕ) : checks v ≤ binDual (checks v) :=
  fun _ hx => ((mem_checks_iff v _).1 hx).1

/-- The all-ones word is a representative of the nontrivial logical coset. -/
lemma allOnes_is_logical (v : ℕ) :
    (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∈ binDual (checks v) ∧
      (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ∉ checks v := by
  constructor
  · intro w hw
    rw [show w ⬝ᵥ (fun _ => (1 : ZMod 2)) = parity w from dot_ones_eq_parity w]
    exact ((mem_checks_iff v w).1 hw).2
  · intro h
    have he : parity (ones : Fin (7 ^ v) → ZMod 2) = 0 := ((mem_checks_iff v _).1 h).2
    rw [parity_ones_pow] at he
    exact one_ne_zero he

/-- The recursive syndrome test reduces to the inner tests and the base test on their parities. -/
lemma mem_binDual_checks_next_iff (v : ℕ) (x : Fin (7 * 7 ^ v) → ZMod 2) :
    x ∈ binDual (concatCheck (checks v)) ↔
      (∀ i : Fin 7, block x i ∈ binDual (checks v)) ∧ blockParity x ∈ binDual checkSpace :=
  mem_binDual_concatCheck_iff (checks_parity v) (parity_ones_pow v) x

private lemma checks_weight_zero : LogicalWeight (checks 0) 1 := by
  change LogicalWeight (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) 1
  constructor
  · refine ⟨ones, ?_, ?_, ?_⟩
    · intro w hw
      simp [(Submodule.mem_bot (ZMod 2)).1 hw]
    · intro h
      have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).1 h) 0
      exact (one_ne_zero : (1 : ZMod 2) ≠ 0) h0
    · decide
  · rintro w ⟨x, _, hx, rfl⟩
    have hx₀ : x 0 ≠ 0 := by
      intro h
      apply hx
      exact (Submodule.mem_bot (ZMod 2)).2 (funext fun i => by simpa [Fin.eq_zero i] using h)
    simp [binaryWeight, Finset.card_filter, hx₀]

private lemma weight_cast {n n' : ℕ} (h : n = n')
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    LogicalWeight (h ▸ C) d ↔ LogicalWeight C d := by
  subst n'
  rfl

/-- The minimum weight of a nontrivial logical binary word is exactly `3 ^ v`. -/
lemma logical_binary_distance (v : ℕ) :
    IsLeast {w | ∃ x ∈ binDual (checks v), x ∉ checks v ∧ binaryWeight x = w} (3 ^ v) := by
  change LogicalWeight (checks v) (3 ^ v)
  induction v with
  | zero => exact checks_weight_zero
  | succ v ih =>
    rw [checks, weight_cast, pow_succ']
    exact concatCheck_weight (checks_parity v) (parity_ones_pow v) ih

end QSampVerif.Steane

-- From Definitions/QSampVerif_PauliBinary.lean

/-!
# Binary representation of Pauli strings

The bit-flip word records the computational-basis translation. The phase-flip
word records the binary character, with the factors of `i` from `Y` included
in the overall phase. This representation gives the phase-free labels, the
Pauli weight, and the commutation condition used by CSS codes.
-/

set_option autoImplicit false

namespace QSampVerif.PauliBinary

open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix

private lemma bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The binary coordinate contributing a bit flip. -/
def xBit : Pauli → ZMod 2
  | .I | .Z => 0
  | .X | .Y => 1

/-- The binary coordinate contributing a phase flip. -/
def zBit : Pauli → ZMod 2
  | .I | .X => 0
  | .Y | .Z => 1

/-- The bit-flip word of a Pauli string. -/
def xWord {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 := xBit ∘ P.ops

/-- The phase-flip word of a Pauli string. -/
def zWord {n : ℕ} (P : PauliString n) : Fin n → ZMod 2 := zBit ∘ P.ops

/-- The sign character of a binary inner product. -/
def sign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] lemma sign_zero : sign 0 = 1 := by simp [sign]
@[simp] lemma sign_one : sign 1 = -1 := by simp [sign]

lemma sign_ne_zero (a : ZMod 2) : sign a ≠ 0 := by
  rcases bit_cases a with rfl | rfl <;> simp

lemma sign_injective : Function.Injective sign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp_all <;> norm_num at h

lemma sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> simp [h]

private lemma sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, sign_add, ih]

private def yPhase : Pauli → ℂ
  | .Y => Complex.I
  | _ => 1

/-- The overall phase after moving every local `Y` factor into `XZ` form. -/
def scalar {n : ℕ} (P : PauliString n) : ℂ :=
  Complex.I ^ P.phase.val * ∏ i, yPhase (P.ops i)

lemma scalar_ne_zero {n : ℕ} (P : PauliString n) : scalar P ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (Finset.prod_ne_zero_iff.2 ?_)
  intro i _
  cases P.ops i <;> simp [yPhase, Complex.I_ne_zero]

private def bit (a : ZMod 2) : Bool := decide (a = 1)

private def unbit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The computational basis, with its indices written as binary vectors. -/
def bitsEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Qubits n where
  toFun := bitsOfZMod
  invFun := fun x i => unbit (x i)
  left_inv := by
    intro x
    funext i
    change unbit (bit (x i)) = x i
    rcases bit_cases (x i) with h | h <;> simp [h, bit, unbit]
  right_inv := by
    intro x
    funext i
    change bit (unbit (x i)) = x i
    cases x i <;> simp [bit, unbit]

@[simp] lemma bitsEquiv_apply {n : ℕ} (x : Fin n → ZMod 2) : bitsEquiv n x = bitsOfZMod x := rfl

private lemma pauli_entry (p : Pauli) (y z : ZMod 2) :
    p.mat (bit y) (bit z) = if y = z + xBit p then yPhase p * sign (zBit p * z) else 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases y with rfl | rfl <;> rcases bit_cases z with rfl | rfl <;> cases p <;>
    simp [bit, Pauli.mat, pauliX, pauliY, pauliZ, xBit, zBit, yPhase, h]

/-- A Pauli string has one nonzero entry per computational-basis column. The row is
translated by its bit-flip word and the coefficient is its phase character. -/
lemma matrix_entry {n : ℕ} (P : PauliString n) (y z : Fin n → ZMod 2) :
    P.toMatrix (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + xWord P then scalar P * sign (zWord P ⬝ᵥ z) else 0 := by
  have hEntry (i : Fin n) := pauli_entry (P.ops i) (y i) (z i)
  simp only [PauliString.toMatrix, Matrix.of_apply]
  change Complex.I ^ P.phase.val * ∏ i, (P.ops i).mat (bit (y i)) (bit (z i)) = _
  simp_rw [hEntry]
  by_cases h : y = z + xWord P
  · have hi (i : Fin n) : y i = z i + xBit (P.ops i) := congrFun h i
    simp only [if_pos h, if_pos (hi _), Finset.prod_mul_distrib, scalar, mul_assoc]
    rw [dotProduct, sign_sum]
    rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hFactor : (if y i = z i + xBit (P.ops i) then
        yPhase (P.ops i) * sign (zBit (P.ops i) * z i) else 0) = 0 := if_neg hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor, mul_zero, if_neg h]

/-- Phase multiples of a Pauli string have identical binary labels. -/
lemma words_eq_of_phase_multiple {n : ℕ} {P Q : PauliString n} {a : ℂ}
    (h : P.toMatrix = a • Q.toMatrix) : xWord P = xWord Q ∧ zWord P = zWord Q := by
  have entry (y z : Fin n → ZMod 2) := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
    M (bitsOfZMod y) (bitsOfZMod z)) h
  simp only [Matrix.smul_apply, smul_eq_mul, matrix_entry] at entry
  have hx : xWord P = xWord Q := by
    have h0 := entry (xWord P) 0
    simp only [zero_add, dotProduct_zero, sign_zero, mul_one, if_true] at h0
    by_contra hne
    rw [if_neg hne, mul_zero] at h0
    exact scalar_ne_zero P h0
  have hc : scalar P = a * scalar Q := by
    simpa [hx] using entry (xWord P) 0
  refine ⟨hx, ?_⟩
  ext i
  let u : Fin n → ZMod 2 := Pi.single i 1
  have hu := entry (u + xWord P) u
  simp only [← hx, if_true, ← mul_assoc, ← hc] at hu
  have hz := sign_injective (mul_left_cancel₀ (scalar_ne_zero P) hu)
  simpa [u, dotProduct_single] using hz

/-- The two binary words determine all individual Pauli factors. -/
lemma ops_eq_of_words_eq {n : ℕ} {P Q : PauliString n}
    (hx : xWord P = xWord Q) (hz : zWord P = zWord Q) : P.ops = Q.ops := by
  funext i
  have hxi := congrFun hx i
  have hzi := congrFun hz i
  change xBit (P.ops i) = xBit (Q.ops i) at hxi
  change zBit (P.ops i) = zBit (Q.ops i) at hzi
  cases hp : P.ops i <;> cases hq : Q.ops i <;> simp_all [xBit, zBit]

/-- Equal binary labels are equivalent to equality up to a Pauli phase. -/
lemma words_eq_iff_pauli_phase {n : ℕ} (P Q : PauliString n) :
    (xWord P = xWord Q ∧ zWord P = zWord Q) ↔
      ∃ c : ZMod 4, P.toMatrix = Complex.I ^ c.val • Q.toMatrix := by
  constructor
  · rintro ⟨hx, hz⟩
    have hOps := ops_eq_of_words_eq hx hz
    let k := P.phase.val + 4 - Q.phase.val
    have hQ := Q.phase.val_lt
    have hPow : Complex.I ^ (k : ZMod 4).val * Complex.I ^ Q.phase.val =
        Complex.I ^ P.phase.val := by
      rw [ZMod.val_natCast, ← Complex.I_pow_eq_pow_mod, ← pow_add]
      have hk : k + Q.phase.val = P.phase.val + 4 := by dsimp [k]; omega
      rw [hk, pow_add, Complex.I_pow_four, mul_one]
    refine ⟨(k : ZMod 4), ?_⟩
    ext y z
    simp only [PauliString.toMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hOps, ← mul_assoc, hPow]
  · rintro ⟨_, h⟩
    exact words_eq_of_phase_multiple h

/-- The Pauli weight counts the union of the supports of its two binary words. -/
lemma weight_eq_binary_support {n : ℕ} (P : PauliString n) :
    P.weight = (Finset.univ.filter fun i => xWord P i ≠ 0 ∨ zWord P i ≠ 0).card := by
  unfold PauliString.weight opsWeight
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ i),
    and_iff_right (Finset.mem_univ i)]
  change P.ops i ≠ .I ↔ xBit (P.ops i) ≠ 0 ∨ zBit (P.ops i) ≠ 0
  cases P.ops i <;> simp [xBit, zBit]

private lemma word_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  ext i
  rcases bit_cases (x i) with hxi | hxi <;> simp [hxi, h]

private lemma translate_eq_iff {n : ℕ} (x y z : Fin n → ZMod 2) :
    y = z + x ↔ z = y + x := by
  constructor <;> intro h <;> rw [h, add_assoc, word_add_self, add_zero]

/-- The output amplitude at `y` comes from `y + xWord P`, multiplied by its phase. -/
lemma act_apply {n : ℕ} (P : PauliString n) (ψ : EuclideanSpace ℂ (Qubits n))
    (y : Fin n → ZMod 2) :
    (act P.toMatrix ψ).ofLp (bitsOfZMod y) =
      scalar P * sign (zWord P ⬝ᵥ (y + xWord P)) * ψ.ofLp (bitsOfZMod (y + xWord P)) := by
  change (∑ j : Qubits n, P.toMatrix (bitsOfZMod y) j * ψ.ofLp j) = _
  rw [Finset.sum_eq_single (bitsOfZMod (y + xWord P))]
  · rw [matrix_entry, if_pos ((translate_eq_iff _ _ _).2 rfl)]
  · intro j _ hj
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hz : z ≠ y + xWord P := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry, translate_eq_iff _ y z, hz]
  · simp

private lemma norm_sign (a : ZMod 2) : ‖sign a‖ = 1 := by
  rcases bit_cases a with rfl | rfl <;> simp

private lemma norm_scalar {n : ℕ} (P : PauliString n) : ‖scalar P‖ = 1 := by
  have h (i : Fin n) : ‖yPhase (P.ops i)‖ = 1 := by
    cases P.ops i <;> simp [yPhase, Complex.norm_I]
  simp [scalar, norm_pow, norm_prod, h, Complex.norm_I]

/-- Every Pauli string defines a unitary operator. -/
lemma matrix_mem_unitary {n : ℕ} (P : PauliString n) :
    P.toMatrix ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective a
  obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective b
  simp only [bitsEquiv_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (bitsOfZMod (a + xWord P))]
  · by_cases h : a = b
    · subst b
      rw [matrix_entry, if_pos ((translate_eq_iff _ _ _).2 rfl), Matrix.one_apply, if_pos rfl]
      let c := scalar P * sign (zWord P ⬝ᵥ (a + xWord P))
      change c * starRingEnd ℂ c = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [c, norm_scalar, norm_sign]
    · have hn : b ≠ a + xWord P + xWord P := by
        rwa [add_assoc, word_add_self, add_zero, ne_comm]
      have hab : bitsOfZMod a ≠ bitsOfZMod b := fun he => h ((bitsEquiv n).injective he)
      simp [matrix_entry P b, hn, Matrix.one_apply, hab]
  · intro j _ hj
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hz : z ≠ a + xWord P := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry P a, translate_eq_iff _ a z, hz]
  · simp

/-- The unitary element represented by a Pauli string. -/
noncomputable def toUnitary {n : ℕ} (P : PauliString n) : Matrix.unitaryGroup (Qubits n) ℂ :=
  ⟨P.toMatrix, matrix_mem_unitary P⟩

@[simp] lemma coe_toUnitary {n : ℕ} (P : PauliString n) :
    ((toUnitary P : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      P.toMatrix := rfl

lemma toUnitary_mem_pauliGroup {n : ℕ} (P : PauliString n) : toUnitary P ∈ pauliGroup n :=
  Subgroup.subset_closure ⟨P, rfl⟩

/-- The product translates by the sum of the bit-flip words, with the phase character of
both phase words and the additional pairing of the first phase word with the second flip. -/
lemma mul_entry {n : ℕ} (P Q : PauliString n) (y z : Fin n → ZMod 2) :
    (P.toMatrix * Q.toMatrix) (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + xWord Q + xWord P then
        (scalar P * scalar Q) * sign ((zWord P + zWord Q) ⬝ᵥ z + zWord P ⬝ᵥ xWord Q)
      else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitsOfZMod (z + xWord Q))]
  · rw [matrix_entry, matrix_entry, if_pos rfl]
    split_ifs
    · simp only [dotProduct_add, add_dotProduct, sign_add]
      ring
    · exact zero_mul _
  · intro j _ hj
    obtain ⟨u, rfl⟩ := (bitsEquiv n).surjective j
    simp only [bitsEquiv_apply] at hj ⊢
    have hu : u ≠ z + xWord Q := fun h => hj (congrArg bitsOfZMod h)
    simp [matrix_entry, hu]
  · simp

/-- Two Pauli strings commute exactly when their two cross pairings agree. -/
lemma commute_iff {n : ℕ} (P Q : PauliString n) :
    P.Commute Q ↔ zWord P ⬝ᵥ xWord Q = zWord Q ⬝ᵥ xWord P := by
  constructor
  · intro h
    have h0 := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ =>
      M (bitsOfZMod (xWord Q + xWord P)) (bitsOfZMod (0 : Fin n → ZMod 2))) h
    simp only [mul_entry, zero_add, dotProduct_zero, add_comm (xWord P) (xWord Q), if_true] at h0
    rw [mul_comm (scalar Q) (scalar P)] at h0
    exact sign_injective (mul_left_cancel₀ (mul_ne_zero (scalar_ne_zero P) (scalar_ne_zero Q)) h0)
  · intro h
    ext y z
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective y
    obtain ⟨z, rfl⟩ := (bitsEquiv n).surjective z
    simp only [bitsEquiv_apply, mul_entry]
    rw [h, add_comm (zWord P) (zWord Q), mul_comm (scalar P) (scalar Q),
      add_right_comm z (xWord Q) (xWord P)]

/-- The positive-sign string of X factors specified by a binary word. -/
def xString {n : ℕ} (u : Fin n → ZMod 2) : PauliString n := ⟨0, xOps u⟩

/-- The positive-sign string of Z factors specified by a binary word. -/
def zString {n : ℕ} (w : Fin n → ZMod 2) : PauliString n := ⟨0, zOps w⟩

@[simp] lemma xWord_xString {n : ℕ} (u : Fin n → ZMod 2) : xWord (xString u) = u := by
  funext i
  rcases bit_cases (u i) with h | h <;> simp [xWord, xString, xOps, xBit, h]

@[simp] lemma zWord_xString {n : ℕ} (u : Fin n → ZMod 2) : zWord (xString u) = 0 := by
  funext i
  by_cases h : u i = 1 <;> simp [zWord, xString, xOps, zBit, h]

@[simp] lemma xWord_zString {n : ℕ} (w : Fin n → ZMod 2) : xWord (zString w) = 0 := by
  funext i
  by_cases h : w i = 1 <;> simp [xWord, zString, zOps, xBit, h]

@[simp] lemma zWord_zString {n : ℕ} (w : Fin n → ZMod 2) : zWord (zString w) = w := by
  funext i
  rcases bit_cases (w i) with h | h <;> simp [zWord, zString, zOps, zBit, h]

@[simp] lemma scalar_xString {n : ℕ} (u : Fin n → ZMod 2) : scalar (xString u) = 1 := by
  have h (i : Fin n) : yPhase (xOps u i) = 1 := by
    by_cases hi : u i = 1 <;> simp [xOps, yPhase, hi]
  simp [scalar, xString, h]

@[simp] lemma scalar_zString {n : ℕ} (w : Fin n → ZMod 2) : scalar (zString w) = 1 := by
  have h (i : Fin n) : yPhase (zOps w i) = 1 := by
    by_cases hi : w i = 1 <;> simp [zOps, yPhase, hi]
  simp [scalar, zString, h]

lemma commute_xString_iff {n : ℕ} (P : PauliString n) (u : Fin n → ZMod 2) :
    P.Commute (xString u) ↔ zWord P ⬝ᵥ u = 0 := by
  rw [commute_iff]
  simp

lemma commute_zString_iff {n : ℕ} (P : PauliString n) (w : Fin n → ZMod 2) :
    P.Commute (zString w) ↔ w ⬝ᵥ xWord P = 0 := by
  rw [commute_iff]
  simp [eq_comm]

end QSampVerif.PauliBinary

-- From Definitions/QSampVerif_CSSDistance.lean

/-!
# Positive-sign CSS stabilizers and their distance

A self-orthogonal binary check space gives a stabilizer whose elements have
normal form `X^u Z^w`. A Pauli commutes with this group if both binary labels
are in the dual, and it belongs to the group up to phase if both labels are
checks. The minimum logical Pauli weight then equals the minimum weight of a
dual word outside the check space.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary
open scoped Matrix

private abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2
private abbrev CheckSpace (n : ℕ) := Submodule (ZMod 2) (BinaryWord n)
private abbrev Operator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev Unitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private noncomputable def X {n : ℕ} (u : BinaryWord n) : Unitary n := toUnitary (xString u)
private noncomputable def Z {n : ℕ} (w : BinaryWord n) : Unitary n := toUnitary (zString w)

private lemma binary_matrix_ext {n : ℕ} {A B : Operator n}
    (h : ∀ y z : BinaryWord n, A (bitsOfZMod y) (bitsOfZMod z) = B (bitsOfZMod y) (bitsOfZMod z)) :
    A = B := by
  ext y z
  obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective y
  obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective z
  exact h a b

private lemma X_mul_X {n : ℕ} (u v : BinaryWord n) : X u * X v = X (u + v) := by
  apply Subtype.ext
  apply binary_matrix_ext
  intro y z
  change ((xString u).toMatrix * (xString v).toMatrix) _ _ = (xString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry, add_assoc, add_comm u v]

private lemma Z_mul_Z {n : ℕ} (u v : BinaryWord n) : Z u * Z v = Z (u + v) := by
  apply Subtype.ext
  apply binary_matrix_ext
  intro y z
  change ((zString u).toMatrix * (zString v).toMatrix) _ _ = (zString (u + v)).toMatrix _ _
  simp [mul_entry, matrix_entry]

@[simp] private lemma X_zero {n : ℕ} : X (0 : BinaryWord n) = 1 := by
  have h := X_mul_X (0 : BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

@[simp] private lemma Z_zero {n : ℕ} : Z (0 : BinaryWord n) = 1 := by
  have h := Z_mul_Z (0 : BinaryWord n) 0
  simp only [zero_add] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

private lemma X_Z_commute {n : ℕ} {u w : BinaryWord n} (h : w ⬝ᵥ u = 0) :
    X u * Z w = Z w * X u := by
  apply Subtype.ext
  exact (commute_zString_iff (xString u) w).2 (by simpa using h)

private lemma word_double {n : ℕ} (w : BinaryWord n) : w + w = 0 := by
  have hb : ∀ b : ZMod 2, b + b = 0 := by decide
  exact funext fun i => hb (w i)

private lemma mul_XZ {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C)
    {u w u' w' : BinaryWord n} (hw : w ∈ C) (hu' : u' ∈ C) :
    (X u * Z w) * (X u' * Z w') = X (u + u') * Z (w + w') := by
  have h : w ⬝ᵥ u' = 0 := hC hu' w hw
  calc
    (X u * Z w) * (X u' * Z w') = X u * (Z w * X u') * Z w' := by simp [mul_assoc]
    _ = X u * (X u' * Z w) * Z w' := by rw [← X_Z_commute h]
    _ = (X u * X u') * (Z w * Z w') := by simp [mul_assoc]
    _ = X (u + u') * Z (w + w') := by rw [X_mul_X, Z_mul_Z]

private def cssWordSubgroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    Subgroup (Unitary n) where
  carrier := {U | ∃ u ∈ C, ∃ w ∈ C, U = X u * Z w}
  one_mem' := by
    exact ⟨0, C.zero_mem, 0, C.zero_mem, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, w, hw, rfl⟩ ⟨u', hu', w', hw', rfl⟩
    exact ⟨u + u', C.add_mem hu hu', w + w', C.add_mem hw hw', mul_XZ C hC hw hu'⟩
  inv_mem' := by
    rintro _ ⟨u, hu, w, hw, rfl⟩
    refine ⟨u, hu, w, hw, inv_eq_of_mul_eq_one_right ?_⟩
    rw [mul_XZ C hC hw hu, word_double, word_double]
    simp

private lemma X_mem_css {n : ℕ} {C : CheckSpace n} {u : BinaryWord n} (hu : u ∈ C) :
    X u ∈ cssGroup C C := Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)

private lemma Z_mem_css {n : ℕ} {C : CheckSpace n} {w : BinaryWord n} (hw : w ∈ C) :
    Z w ∈ cssGroup C C := Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩)

private lemma css_eq_wordSubgroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    cssGroup C C = cssWordSubgroup C hC := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    intro U hU
    rcases hU with ⟨u, hu, hU⟩ | ⟨w, hw, hU⟩
    · have he : U = X u := Subtype.ext hU
      exact ⟨u, hu, 0, C.zero_mem, by simpa using he⟩
    · have he : U = Z w := Subtype.ext hU
      exact ⟨0, C.zero_mem, w, hw, by simpa using he⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (cssGroup C C).mul_mem (X_mem_css hu) (Z_mem_css hw)

private lemma xz_entry {n : ℕ} (u w y z : BinaryWord n) :
    ((X u * Z w : Unitary n) : Operator n) (bitsOfZMod y) (bitsOfZMod z) =
      if y = z + u then sign (w ⬝ᵥ z) else 0 := by
  change ((xString u).toMatrix * (zString w).toMatrix) _ _ = _
  simp [mul_entry]

/-- Identical self-orthogonal binary check spaces give a positive-sign CSS stabilizer group. -/
lemma isStabilizerGroup {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) :
    IsStabilizerGroup (cssGroup C C) := by
  rw [css_eq_wordSubgroup C hC]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, w, hw, rfl⟩
    exact (pauliGroup n).mul_mem (toUnitary_mem_pauliGroup _) (toUnitary_mem_pauliGroup _)
  · rintro _ ⟨u, hu, w, hw, rfl⟩ _ ⟨u', hu', w', hw', rfl⟩
    rw [mul_XZ C hC hw hu', mul_XZ C hC hw' hu, add_comm u' u, add_comm w' w]
  · rintro _ ⟨u, hu, w, hw, rfl⟩ hNeg
    have h := congrArg (fun M : Operator n => M (bitsOfZMod (0 : BinaryWord n))
      (bitsOfZMod (0 : BinaryWord n))) hNeg
    simp only [xz_entry, zero_add, dotProduct_zero, sign_zero, Matrix.neg_apply, Matrix.one_apply,
      if_true] at h
    split_ifs at h <;> norm_num at h

/-- A Pauli commutes with both sets of CSS checks exactly when both binary words lie in the dual. -/
lemma mem_css_centralizer_iff {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ pauliCentralizer (cssGroup C C) ↔ xWord P ∈ binDual C ∧ zWord P ∈ binDual C := by
  constructor
  · intro h
    have hc : toUnitary P ∈ Subgroup.centralizer (cssGroup C C : Set (Unitary n)) := h.2
    refine ⟨?_, ?_⟩
    · intro w hw
      have hZ := (Subgroup.mem_centralizer_iff.1 hc) (Z w) (Z_mem_css hw)
      exact (commute_zString_iff P w).1 (congrArg Subtype.val hZ.symm)
    · intro u hu
      have hX := (Subgroup.mem_centralizer_iff.1 hc) (X u) (X_mem_css hu)
      exact (dotProduct_comm _ _).trans ((commute_xString_iff P u).1 (congrArg Subtype.val hX.symm))
  · rintro ⟨hx, hz⟩
    refine ⟨toUnitary_mem_pauliGroup P, Subgroup.mem_centralizer_iff.2 ?_⟩
    intro U hU
    change U ∈ cssGroup C C at hU
    rw [css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    have hX : X u * toUnitary P = toUnitary P * X u := by
      apply Subtype.ext
      exact ((commute_xString_iff P u).2 ((dotProduct_comm _ _).trans (hz u hu))).symm
    have hZ : Z w * toUnitary P = toUnitary P * Z w := by
      apply Subtype.ext
      exact ((commute_zString_iff P w).2 (hx w hw)).symm
    calc
      (X u * Z w) * toUnitary P = X u * (Z w * toUnitary P) := mul_assoc ..
      _ = X u * (toUnitary P * Z w) := by rw [hZ]
      _ = (X u * toUnitary P) * Z w := (mul_assoc ..).symm
      _ = toUnitary P * (X u * Z w) := by rw [hX, mul_assoc]

private lemma scalar_is_phase {n : ℕ} (P : PauliString n) :
    ∃ c : ZMod 4, scalar P = Complex.I ^ c.val := by
  let exponents (i : Fin n) : ℕ := if P.ops i = .Y then 1 else 0
  let k := P.phase.val + ∑ i, exponents i
  refine ⟨(k : ZMod 4), ?_⟩
  have h0 : P.toMatrix (bitsOfZMod (xWord P)) (bitsOfZMod 0) = scalar P := by
    simp [matrix_entry]
  rw [← h0]
  have hLocal (p : Pauli) : p.mat (decide (xBit p = 1)) false =
      Complex.I ^ (if p = .Y then (1 : ℕ) else 0) := by
    cases p <;> simp [xBit, Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply]
  change Complex.I ^ P.phase.val * ∏ i, (P.ops i).mat (decide (xBit (P.ops i) = 1)) false = _
  simp_rw [hLocal]
  rw [show (∏ i, Complex.I ^ (if P.ops i = .Y then (1 : ℕ) else 0)) =
    Complex.I ^ ∑ i, exponents i from Finset.prod_pow_eq_pow_sum _ _ _, ← pow_add]
  exact (Complex.I_pow_eq_pow_mod k).trans (by rw [ZMod.val_natCast])

private lemma matrix_eq_scalar_XZ {n : ℕ} (P : PauliString n) :
    P.toMatrix = scalar P • ((X (xWord P) * Z (zWord P) : Unitary n) : Operator n) := by
  apply binary_matrix_ext
  intro y z
  simp only [matrix_entry, Matrix.smul_apply, smul_eq_mul, xz_entry]
  split_ifs <;> simp

private def binaryPauli {n : ℕ} (u w : BinaryWord n) : PauliString n :=
  ⟨0, fun i => pauliOfBits (decide (u i = 1)) (decide (w i = 1))⟩

private lemma binaryPauli_words {n : ℕ} (u w : BinaryWord n) :
    xWord (binaryPauli u w) = u ∧ zWord (binaryPauli u w) = w := by
  have bits (b : ZMod 2) : b = 0 ∨ b = 1 := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) b
  constructor <;> funext i <;> rcases bits (u i) with h | h <;> rcases bits (w i) with h' | h' <;>
    simp [xWord, zWord, binaryPauli, pauliOfBits, xBit, zBit, h, h']

/-- A CSS stabilizer contains a Pauli up to phase exactly when both binary words are checks. -/
lemma mem_css_phaseMultiples_iff {n : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C) (P : PauliString n) :
    toUnitary P ∈ phaseMultiples (cssGroup C C) ↔ xWord P ∈ C ∧ zWord P ∈ C := by
  constructor
  · rintro ⟨c, U, hU, h⟩
    rw [css_eq_wordSubgroup C hC] at hU
    obtain ⟨u, hu, w, hw, rfl⟩ := hU
    let Q := binaryPauli u w
    obtain ⟨hx, hz⟩ := binaryPauli_words u w
    have hMulti : P.toMatrix = (Complex.I ^ c.val * (scalar Q)⁻¹) • Q.toMatrix := by
      change P.toMatrix = Complex.I ^ c.val • ((X u * Z w : Unitary n) : Operator n) at h
      rw [h, matrix_eq_scalar_XZ Q, show xWord Q = u from hx, show zWord Q = w from hz,
        smul_smul, mul_assoc, inv_mul_cancel₀ (scalar_ne_zero Q), mul_one]
    obtain ⟨hxu, hzw⟩ := words_eq_of_phase_multiple hMulti
    exact ⟨(hxu.trans hx).symm ▸ hu, (hzw.trans hz).symm ▸ hw⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨c, hc⟩ := scalar_is_phase P
    exact ⟨c, X (xWord P) * Z (zWord P), (cssGroup C C).mul_mem (X_mem_css hx) (Z_mem_css hz),
      (matrix_eq_scalar_XZ P).trans (by rw [hc])⟩

private lemma binaryWeight_le_pauli {n : ℕ} (P : PauliString n) :
    Steane.binaryWeight (xWord P) ≤ P.weight ∧ Steane.binaryWeight (zWord P) ≤ P.weight := by
  rw [weight_eq_binary_support]
  constructor <;> apply Finset.card_le_card <;> intro i hi
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inl hi.2⟩
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, Or.inr hi.2⟩

/-- The Pauli distance is the minimum weight of a binary dual word outside the checks. -/
lemma isLeast_cssDistance {n d : ℕ} (C : CheckSpace n) (hC : C ≤ binDual C)
    (hd : IsLeast {w | ∃ x ∈ binDual C, x ∉ C ∧ Steane.binaryWeight x = w} d) :
    IsLeast (codeDistanceSet (cssGroup C C)) d := by
  constructor
  · obtain ⟨x, hDual, hNot, hWeight⟩ := hd.1
    refine ⟨xString x, ⟨toUnitary (xString x), ?_, rfl⟩, ?_, ?_⟩
    · rw [mem_css_centralizer_iff C hC]
      simpa using hDual
    · intro U hU hEq
      have he : U = toUnitary (xString x) := Subtype.ext hEq
      rw [he, mem_css_phaseMultiples_iff C hC] at hU
      exact hNot (by simpa using hU.1)
    · rw [weight_eq_binary_support, xWord_xString, zWord_xString]
      simpa [Steane.binaryWeight] using hWeight
  · rintro w ⟨P, ⟨U, hU, hEq⟩, hNot, rfl⟩
    have he : U = toUnitary P := Subtype.ext hEq
    rw [he, mem_css_centralizer_iff C hC] at hU
    have hOutside : ¬(xWord P ∈ C ∧ zWord P ∈ C) := by
      intro h
      exact hNot (toUnitary P) ((mem_css_phaseMultiples_iff C hC P).2 h) rfl
    by_cases hx : xWord P ∈ C
    · have hz : zWord P ∉ C := fun h => hOutside ⟨hx, h⟩
      exact (hd.2 ⟨zWord P, hU.2, hz, rfl⟩).trans (binaryWeight_le_pauli P).2
    · exact (hd.2 ⟨xWord P, hU.1, hx, rfl⟩).trans (binaryWeight_le_pauli P).1

/-- The binary check spaces of concatenated Steane codes define stabilizer groups. -/
lemma steane_isStabilizerGroup (v : ℕ) :
    IsStabilizerGroup (cssGroup (Steane.checks v) (Steane.checks v)) :=
  isStabilizerGroup _ (Steane.checks_le_binDual v)

/-- The concatenated Steane CSS group has Pauli distance exactly `3 ^ v`. -/
lemma steane_distance (v : ℕ) :
    IsLeast (codeDistanceSet (cssGroup (Steane.checks v) (Steane.checks v))) (3 ^ v) :=
  isLeast_cssDistance _ (Steane.checks_le_binDual v) (Steane.logical_binary_distance v)

end QSampVerif.CSS

-- From Definitions/QSampVerif_CSSCodespace.lean

/-!
# The concatenated Steane codespace

The CSS checks force amplitudes to vanish outside the binary dual and to be
constant on cosets of the check space. The two parity cosets give an
orthonormal logical basis. Bitwise X and Z and the coordinatewise controlled
NOT act on this basis by the corresponding logical gates.
-/

set_option autoImplicit false

namespace QSampVerif.CSS

open QAlgorithms QAlgorithms.Stabilizer PauliBinary Steane
open scoped Matrix ComplexConjugate

private abbrev Word (n : ℕ) := Fin n → ZMod 2
private abbrev Space (n : ℕ) := EuclideanSpace ℂ (Qubits n)
private abbrev CodespaceOperator (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev CodespaceUnitary (n : ℕ) := Matrix.unitaryGroup (Qubits n) ℂ

private lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  simp [act, Matrix.mulVec_mulVec]

private lemma act_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by simp [act]

private lemma mem_stabilizedSpace_iff {n : ℕ} (S : Subgroup (CodespaceUnitary n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace S ↔ ∀ U ∈ S, act (U : CodespaceOperator n) ψ = ψ := by
  simp only [stabilizedSpace, Submodule.mem_iInf, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
    sub_eq_zero]
  congr! 3
  exact act_one ψ

private def fixingGroup {n : ℕ} (ψ : Space n) : Subgroup (CodespaceUnitary n) where
  carrier := {U | act (U : CodespaceOperator n) ψ = ψ}
  one_mem' := act_one ψ
  mul_mem' := by
    intro A B hA hB
    change act ((A : CodespaceOperator n) * (B : CodespaceOperator n)) ψ = ψ
    rw [act_mul, hB, hA]
  inv_mem' := by
    intro A hA
    change act (A : CodespaceOperator n) ψ = ψ at hA
    change act ((A⁻¹ : CodespaceUnitary n) : CodespaceOperator n) ψ = ψ
    calc
      act ((A⁻¹ : CodespaceUnitary n) : CodespaceOperator n) ψ =
          act ((A⁻¹ : CodespaceUnitary n) : CodespaceOperator n) (act (A : CodespaceOperator n) ψ) := by rw [hA]
      _ = act (((A⁻¹ * A : CodespaceUnitary n) : CodespaceOperator n)) ψ := (act_mul _ _ _).symm
      _ = ψ := by rw [inv_mul_cancel]; exact act_one ψ

private lemma mem_css_space_iff {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ u ∈ C, act (xString u).toMatrix ψ = ψ) ∧ (∀ w ∈ C, act (zString w).toMatrix ψ = ψ) := by
  rw [mem_stabilizedSpace_iff]
  constructor
  · intro h
    exact ⟨fun u hu => h (toUnitary (xString u)) (Subgroup.subset_closure (Or.inl ⟨u, hu, rfl⟩)),
      fun w hw => h (toUnitary (zString w)) (Subgroup.subset_closure (Or.inr ⟨w, hw, rfl⟩))⟩
  · intro h
    have hLe : cssGroup C C ≤ fixingGroup ψ := (Subgroup.closure_le _).2 (by
      rintro U (⟨u, hu, hU⟩ | ⟨w, hw, hU⟩) <;> change act (U : CodespaceOperator n) ψ = ψ
      · rw [hU]; exact h.1 u hu
      · rw [hU]; exact h.2 w hw)
    exact fun U hU => hLe hU

private lemma state_ext_binary {n : ℕ} {ψ φ : Space n}
    (h : ∀ x : Word n, ψ.ofLp (bitsOfZMod x) = φ.ofLp (bitsOfZMod x)) : ψ = φ := by
  apply WithLp.ofLp_injective 2
  funext y
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective y
  exact h x

private lemma act_X_apply {n : ℕ} (u x : Word n) (ψ : Space n) :
    (act (xString u).toMatrix ψ).ofLp (bitsOfZMod x) = ψ.ofLp (bitsOfZMod (x + u)) := by
  simp [act_apply]

private lemma act_Z_apply {n : ℕ} (w x : Word n) (ψ : Space n) :
    (act (zString w).toMatrix ψ).ofLp (bitsOfZMod x) =
      sign (w ⬝ᵥ x) * ψ.ofLp (bitsOfZMod x) := by
  simp [act_apply]

/-- Stabilized amplitudes vanish outside the binary dual and are constant under check translations. -/
lemma mem_css_space_iff_amplitudes {n : ℕ} (C : Submodule (ZMod 2) (Word n)) (ψ : Space n) :
    ψ ∈ stabilizedSpace (cssGroup C C) ↔
      (∀ x : Word n, x ∉ binDual C → ψ.ofLp (bitsOfZMod x) = 0) ∧
      ∀ u ∈ C, ∀ x : Word n, ψ.ofLp (bitsOfZMod (x + u)) = ψ.ofLp (bitsOfZMod x) := by
  rw [mem_css_space_iff]
  constructor
  · rintro ⟨hX, hZ⟩
    refine ⟨?_, fun u hu x => ?_⟩
    · intro x hx
      change ¬∀ w ∈ C, w ⬝ᵥ x = 0 at hx
      push Not at hx
      obtain ⟨w, hw, hPair⟩ := hx
      have h := congrArg (fun φ : Space n => φ.ofLp (bitsOfZMod x)) (hZ w hw)
      rw [act_Z_apply, sign, if_neg hPair, neg_one_mul] at h
      linear_combination -h / 2
    · have h := congrArg (fun φ : Space n => φ.ofLp (bitsOfZMod x)) (hX u hu)
      rwa [act_X_apply] at h
  · rintro ⟨hSupport, hPeriod⟩
    refine ⟨fun u hu => state_ext_binary fun x => ?_, fun w hw => state_ext_binary fun x => ?_⟩
    · rw [act_X_apply, hPeriod u hu x]
    · rw [act_Z_apply]
      by_cases hx : x ∈ binDual C
      · rw [hx w hw, sign_zero, one_mul]
      · rw [hSupport x hx, mul_zero]

private def parity {n : ℕ} (x : Word n) : ZMod 2 := ∑ i, x i
/-- The binary parity of a computational-basis label. -/
def logicalParity {n : ℕ} (x : Word n) : Bool := decide (parity x = 1)

private lemma parity_add {n : ℕ} (x y : Word n) : parity (x + y) = parity x + parity y := by
  simp [parity, Finset.sum_add_distrib]

private lemma bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma logicalParity_eq {n : ℕ} {x y : Word n} : logicalParity x = logicalParity y ↔ parity x = parity y := by
  rcases bit_cases (parity x) with hx | hx <;> rcases bit_cases (parity y) with hy | hy <;>
    simp [logicalParity, hx, hy]

private lemma logicalParity_add {n : ℕ} (x y : Word n) :
    logicalParity (x + y) = xor (logicalParity x) (logicalParity y) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases bit_cases (parity x) with hx | hx <;> rcases bit_cases (parity y) with hy | hy <;>
    simp [logicalParity, parity_add, hx, hy, h]

private lemma parity_checks {v : ℕ} {u : Word (7 ^ v)} (hu : u ∈ checks v) : parity u = 0 :=
  ((mem_checks_iff v u).1 hu).2

private def logicalRep (v : ℕ) (b : Bool) : Word (7 ^ v) := if b then fun _ => 1 else 0

private lemma logicalRep_mem_dual (v : ℕ) (b : Bool) : logicalRep v b ∈ binDual (checks v) := by
  cases b
  · exact (binDual (checks v)).zero_mem
  · exact (allOnes_is_logical v).1

private lemma parity_logicalRep (v : ℕ) (b : Bool) : parity (logicalRep v b) = if b then 1 else 0 := by
  cases b <;> simp [parity, logicalRep, Nat.cast_pow, show (7 : ZMod 2) = 1 by decide]

private lemma logicalParity_logicalRep (v : ℕ) (b : Bool) : logicalParity (logicalRep v b) = b := by
  cases b <;> simp [logicalParity, parity_logicalRep]

private lemma check_translation {v : ℕ} {x y : Word (7 ^ v)}
    (hx : x ∈ binDual (checks v)) (hy : y ∈ binDual (checks v)) (hp : logicalParity x = logicalParity y) :
    x - y ∈ checks v := by
  apply (mem_checks_iff v _).2
  refine ⟨(binDual (checks v)).sub_mem hx hy, ?_⟩
  change parity (x - y) = 0
  rw [sub_eq_add_neg, parity_add]
  have hneg : parity (-y) = -parity y := by simp [parity]
  rw [hneg, (logicalParity_eq.1 hp), add_neg_cancel]

private noncomputable def coefficientMap (v : ℕ) : (Bool → ℂ) →ₗ[ℂ] Space (7 ^ v) where
  toFun f := open Classical in WithLp.toLp 2 fun q =>
    let x := (bitsEquiv (7 ^ v)).symm q
    if x ∈ binDual (checks v) then f (logicalParity x) else 0
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' a f := by
    apply WithLp.ofLp_injective 2
    funext x
    classical
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma coefficientMap_apply (v : ℕ) (f : Bool → ℂ) (x : Word (7 ^ v)) :
    (coefficientMap v f).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks v) then f (logicalParity x) else 0 := by
  classical
  change (if (bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x) ∈ binDual (checks v) then
    f (logicalParity ((bitsEquiv (7 ^ v)).symm (bitsEquiv (7 ^ v) x))) else 0) = _
  simp only [Equiv.symm_apply_apply]

private lemma coefficientMap_injective (v : ℕ) : Function.Injective (coefficientMap v) := by
  intro f g h
  funext b
  have hb := congrArg (fun ψ : Space (7 ^ v) => ψ.ofLp (bitsOfZMod (logicalRep v b))) h
  simpa [coefficientMap_apply, logicalRep_mem_dual, logicalParity_logicalRep] using hb

private lemma coefficientMap_range (v : ℕ) :
    LinearMap.range (coefficientMap v) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  ext ψ
  rw [mem_css_space_iff_amplitudes]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x hx => by rw [coefficientMap_apply, if_neg hx], fun u hu x => ?_⟩
    have huD := checks_le_binDual v hu
    have hDual : x + u ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
      (binDual (checks v)).add_mem_iff_left huD
    have hp : logicalParity (x + u) = logicalParity x := by
      apply logicalParity_eq.2
      rw [parity_add, parity_checks hu, add_zero]
    rw [coefficientMap_apply, coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · rw [if_pos hx, if_pos (hDual.2 hx), hp]
    · rw [if_neg hx, if_neg (fun h => hx (hDual.1 h))]
  · rintro ⟨hSupport, hPeriod⟩
    let f : Bool → ℂ := fun b => ψ.ofLp (bitsOfZMod (logicalRep v b))
    refine ⟨f, state_ext_binary fun x => ?_⟩
    rw [coefficientMap_apply]
    by_cases hx : x ∈ binDual (checks v)
    · let y := logicalRep v (logicalParity x)
      have hy : y ∈ binDual (checks v) := logicalRep_mem_dual _ _
      have hp : logicalParity x = logicalParity y := (logicalParity_logicalRep _ _).symm
      have hu := check_translation hx hy hp
      have hxy := hPeriod (x - y) hu y
      rw [add_comm, sub_add_cancel] at hxy
      exact (if_pos hx).trans hxy.symm
    · exact (if_neg hx).trans (hSupport x hx).symm

/-- The concatenated Steane codespace has one independent amplitude per parity class. -/
lemma steane_codespace_dimension (v : ℕ) :
    Module.finrank ℂ (stabilizedSpace (cssGroup (checks v) (checks v))) = 2 ^ 1 := by
  rw [← coefficientMap_range, LinearMap.finrank_range_of_inj (coefficientMap_injective v)]
  norm_num

private noncomputable def checkSupport (v : ℕ) : Finset (Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ checks v

private noncomputable def cosetSupport (v : ℕ) (b : Bool) : Finset (Word (7 ^ v)) :=
  open Classical in Finset.univ.filter fun x => x ∈ binDual (checks v) ∧ logicalParity x = b

private lemma cosetSupport_card (v : ℕ) (b : Bool) :
    (cosetSupport v b).card = (checkSupport v).card := by
  let r := logicalRep v b
  symm
  apply Finset.card_equiv (Equiv.addRight r)
  intro x
  change x ∈ checkSupport v ↔ x + r ∈ cosetSupport v b
  simp only [checkSupport, cosetSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [mem_checks_iff v x, ← (binDual (checks v)).add_mem_iff_left (logicalRep_mem_dual v b)]
  change (_ ∧ parity x = 0) ↔ _
  have hp : logicalParity (x + r) = b ↔ parity x = 0 := by
    calc
      _ ↔ logicalParity (x + r) = logicalParity r := by rw [show logicalParity r = b from logicalParity_logicalRep v b]
      _ ↔ parity (x + r) = parity r := logicalParity_eq
      _ ↔ _ := by simp [parity_add]
  rw [hp]

private lemma checkSupport_card_pos (v : ℕ) : 0 < (checkSupport v).card := by
  apply Finset.card_pos.2
  refine ⟨0, ?_⟩
  simp [checkSupport]

/-- The common positive amplitude of the two normalized parity-coset states. -/
noncomputable def logicalNormalization (v : ℕ) : ℂ :=
  ((Real.sqrt ((checkSupport v).card : ℝ))⁻¹ : ℝ)

/-- The ideal normalized logical state has constant amplitude on its dual parity coset. -/
noncomputable def logicalState (v : ℕ) (b : Bool) : Space (7 ^ v) :=
  coefficientMap v fun p => if p = b then logicalNormalization v else 0

lemma logicalState_amplitude (v : ℕ) (b : Bool) (x : Word (7 ^ v)) :
    (logicalState v b).ofLp (bitsOfZMod x) = open Classical in
      if x ∈ binDual (checks v) ∧ logicalParity x = b then logicalNormalization v else 0 := by
  rw [logicalState, coefficientMap_apply]
  split_ifs <;> simp_all

lemma logicalState_mem (v : ℕ) (b : Bool) :
    logicalState v b ∈ stabilizedSpace (cssGroup (checks v) (checks v)) := by
  rw [← coefficientMap_range]
  exact LinearMap.mem_range_self _ _

/-- The two ideal logical states span the stabilized space. -/
lemma logicalStates_span (v : ℕ) :
    Submodule.span ℂ (Set.range (logicalState v)) = stabilizedSpace (cssGroup (checks v) (checks v)) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨b, rfl⟩
    exact logicalState_mem v b
  · intro ψ hψ
    rw [← coefficientMap_range] at hψ
    obtain ⟨f, rfl⟩ := hψ
    have hn : 0 < ((checkSupport v).card : ℝ) := by exact_mod_cast checkSupport_card_pos v
    have hNorm : logicalNormalization v ≠ 0 := by
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Real.sqrt_ne_zero'.2 hn))
    have h : coefficientMap v f = (f false / logicalNormalization v) • logicalState v false +
        (f true / logicalNormalization v) • logicalState v true := by
      rw [logicalState, logicalState, ← map_smul, ← map_smul, ← map_add]
      apply congrArg (coefficientMap v)
      funext b
      cases b <;> simp [div_mul_cancel₀ _ hNorm]
    rw [h]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨false, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨true, rfl⟩)

lemma logicalState_norm (v : ℕ) (b : Bool) : ‖logicalState v b‖ = 1 := by
  classical
  rw [EuclideanSpace.norm_eq, ← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => ‖(logicalState v b).ofLp q‖ ^ 2)]
  simp only [bitsEquiv_apply]
  simp_rw [logicalState_amplitude, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero,
    zero_pow (show (2 : ℕ) ≠ 0 by decide)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change √((cosetSupport v b).card * ‖logicalNormalization v‖ ^ 2) = 1
  rw [cosetSupport_card]
  have hn : 0 < ((checkSupport v).card : ℝ) := by exact_mod_cast checkSupport_card_pos v
  simp only [logicalNormalization, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn.le]
  rw [mul_inv_cancel₀ hn.ne', Real.sqrt_one]

lemma logicalState_orthogonal (v : ℕ) :
    inner ℂ (logicalState v false) (logicalState v true) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [← Equiv.sum_comp (bitsEquiv (7 ^ v))
    (fun q => (logicalState v true).ofLp q * star ((logicalState v false).ofLp q))]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [bitsEquiv_apply, logicalState_amplitude]
  cases logicalParity x <;> simp

private lemma allPauli_X (n : ℕ) : allPauli n .X = (xString (fun _ => 1 : Word n)).toMatrix := by
  have h : xOps (fun _ => 1 : Word n) = fun _ => .X := by funext i; simp [xOps]
  simp [allPauli, pauliOps, xString, h]

private lemma allPauli_Z (n : ℕ) : allPauli n .Z = (zString (fun _ => 1 : Word n)).toMatrix := by
  have h : zOps (fun _ => 1 : Word n) = fun _ => .Z := by funext i; simp [zOps]
  simp [allPauli, pauliOps, zString, h]

/-- Bitwise X flips the logical parity coset. -/
lemma logicalState_X (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .X) (logicalState v b) = logicalState v (!b) := by
  classical
  apply state_ext_binary
  intro x
  rw [allPauli_X, act_X_apply, logicalState_amplitude, logicalState_amplitude]
  have hd : x + logicalRep v true ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
    (binDual (checks v)).add_mem_iff_left (logicalRep_mem_dual v true)
  have hp : logicalParity (x + logicalRep v true) = !logicalParity x := by
    rw [logicalParity_add, logicalParity_logicalRep]
    cases logicalParity x <;> rfl
  change (if _ ∧ logicalParity (x + logicalRep v true) = b then _ else 0) = _
  have hb : logicalParity (x + logicalRep v true) = b ↔ logicalParity x = !b := by
    rw [hp]
    cases logicalParity x <;> cases b <;> decide
  exact if_congr (and_congr hd hb) rfl rfl

/-- Bitwise Z multiplies the logical state by the sign of its parity. -/
lemma logicalState_Z (v : ℕ) (b : Bool) :
    act (allPauli (7 ^ v) .Z) (logicalState v b) =
      (if b then (-1 : ℂ) else 1) • logicalState v b := by
  apply state_ext_binary
  intro x
  rw [allPauli_Z, act_Z_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, logicalState_amplitude]
  have hDot : (fun _ : Fin (7 ^ v) => (1 : ZMod 2)) ⬝ᵥ x = parity x := by
    simp [dotProduct, parity]
  rw [hDot]
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = b
  · rw [if_pos hx]
    have hs : sign (parity x) = if b then (-1 : ℂ) else 1 := by
      rcases bit_cases (parity x) with hp | hp <;> cases b <;> simp_all [logicalParity]
    rw [hs]
  · simp [hx]

private lemma bitsOfZMod_add {n : ℕ} (x y : Word n) :
    bitsOfZMod (x + y) = fun i => xor (bitsOfZMod x i) (bitsOfZMod y i) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  funext i
  rcases bit_cases (x i) with hx | hx <;> rcases bit_cases (y i) with hy | hy <;>
    simp [bitsOfZMod, hx, hy, h]

private lemma codespace_word_double {n : ℕ} (x : Word n) : x + x = 0 := by
  have hb : ∀ a : ZMod 2, a + a = 0 := by decide
  exact funext fun i => hb (x i)

private lemma act_transversalCNOT_apply {n : ℕ} (ψ : EuclideanSpace ℂ (Qubits n × Qubits n))
    (x y : Word n) :
    (act (transversalCNOT n) ψ).ofLp (bitsOfZMod x, bitsOfZMod y) =
      ψ.ofLp (bitsOfZMod x, bitsOfZMod (y + x)) := by
  change (∑ p : Qubits n × Qubits n,
    transversalCNOT n (bitsOfZMod x, bitsOfZMod y) p * ψ.ofLp p) = _
  rw [Finset.sum_eq_single (bitsOfZMod x, bitsOfZMod (y + x))]
  · have h : y + x + x = y := by rw [add_assoc, codespace_word_double, add_zero]
    simp [transversalCNOT, ← bitsOfZMod_add, h]
  · rintro ⟨u, w⟩ _ hne
    obtain ⟨a, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨b, rfl⟩ := (bitsEquiv n).surjective w
    simp only [bitsEquiv_apply, transversalCNOT, Matrix.of_apply, ← bitsOfZMod_add]
    split_ifs with h
    · have ha : x = a := (bitsEquiv n).injective h.1
      have hb : y = b + a := (bitsEquiv n).injective h.2
      have he : b = y + x := by rw [ha, hb, add_assoc, codespace_word_double, add_zero]
      exact (hne (by rw [← ha, he]; rfl)).elim
    · exact zero_mul _
  · simp

/-- Coordinatewise CNOT performs the logical CNOT on the ideal parity-coset states. -/
lemma logicalState_CNOT (v : ℕ) (a b : Bool) :
    act (transversalCNOT (7 ^ v)) (tensorVec (logicalState v a) (logicalState v b)) =
      tensorVec (logicalState v a) (logicalState v (xor a b)) := by
  classical
  apply WithLp.ofLp_injective 2
  funext p
  obtain ⟨u, w⟩ := p
  obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv (7 ^ v)).surjective w
  simp only [bitsEquiv_apply, act_transversalCNOT_apply]
  change (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v b).ofLp (bitsOfZMod (y + x)) =
    (logicalState v a).ofLp (bitsOfZMod x) * (logicalState v (xor a b)).ofLp (bitsOfZMod y)
  by_cases hx : x ∈ binDual (checks v) ∧ logicalParity x = a
  · apply congrArg ((logicalState v a).ofLp (bitsOfZMod x) * ·)
    rw [logicalState_amplitude, logicalState_amplitude]
    have hd := (binDual (checks v)).add_mem_iff_left (x := y) hx.1
    have hp : logicalParity (y + x) = b ↔ logicalParity y = xor a b := by
      rw [logicalParity_add, hx.2]
      cases logicalParity y <;> cases a <;> cases b <;> decide
    exact if_congr (and_congr hd hp) rfl rfl
  · rw [logicalState_amplitude, if_neg hx, zero_mul, zero_mul]

end QSampVerif.CSS

-- From Definitions/QSampVerif_SteaneEncoder.lean

/-!
# A Clifford encoder for the Steane code

The seven-wire circuit prepares three free binary check coefficients with
Hadamards. Its CNOT stages expand those coefficients into a word of the
check space and add the logical input to the word. The recursive circuit
applies this outer circuit across the input wires of seven inner blocks,
then runs the inner circuit inside each block.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity PauliBinary CSS
open scoped Matrix

/-- At depth one the check space is the seven-qubit row space. -/
lemma checks_one_eq : checks 1 = checkSpace := by
  ext x
  change (∀ i : Fin 7, block (n := 1) x i ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2))) ∧
      blockParity (n := 1) x ∈ checkSpace ↔ x ∈ checkSpace
  have hDual (i : Fin 7) : block (n := 1) x i ∈ binDual (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) := by
    intro w hw
    rw [(Submodule.mem_bot (ZMod 2)).1 hw, zero_dotProduct]
  have hParity : blockParity (n := 1) x = x := by
    funext i
    change (∑ j : Fin 1, x ((finProdFinEquiv : Fin 7 × Fin 1 ≃ Fin 7) (i, j))) = x i
    rw [Fin.sum_univ_one]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [hParity]
  exact and_iff_right hDual

private lemma checkSpace_card :
    (open Classical in (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace).card) = 8 := by
  classical
  let : Fintype checkSpace := Fintype.ofFinite _
  have hcard := Fintype.card_of_subtype (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace)
    (fun x => by simp : ∀ x, x ∈ (Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace) ↔ x ∈ checkSpace)
  rw [← hcard, Module.card_eq_pow_finrank (K := ZMod 2), finrank_checkSpace, ZMod.card]
  decide

private noncomputable def hFactor : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma base_normalization : logicalNormalization 1 = hFactor ^ 3 := by
  classical
  change ((Real.sqrt ((Finset.univ.filter fun x => x ∈ checks 1).card : ℝ))⁻¹ : ℝ) = hFactor ^ 3
  rw [checks_one_eq]
  change ((Real.sqrt ((Finset.univ.filter fun x : Fin 7 → ZMod 2 => x ∈ checkSpace).card : ℝ))⁻¹ : ℝ) = hFactor ^ 3
  rw [checkSpace_card]
  unfold hFactor
  norm_num only [Nat.cast_ofNat]
  rw [inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
  congr 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hPos : 0 ≤ Real.sqrt 2 ^ 3 := by positivity
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) hPos).1
  calc
    Real.sqrt 8 ^ 2 = 8 := h8
    _ = (Real.sqrt 2 ^ 3) ^ 2 := by rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, h2]; norm_num

private def inputBits {n : ℕ} (i : Fin n) (b : Bool) : Qubits n :=
  Function.update (fun _ => false) i b

private def support {n : ℕ} (opened : Finset (Fin n)) (input y : Qubits n) : Prop :=
  ∀ i ∉ opened, y i = input i

private noncomputable def prepared {n : ℕ} (opened : Finset (Fin n)) (input : Qubits n) : QState n :=
  open Classical in fun y => if support opened input y then hFactor ^ opened.card else 0

private lemma prepared_empty {n : ℕ} (input : Qubits n) :
    prepared ∅ input = fun y => if y = input then 1 else 0 := by
  classical
  funext y
  unfold prepared support
  simp [funext_iff]

private lemma prepared_h {n : ℕ} {opened : Finset (Fin n)} (input : Qubits n) {j : Fin n}
    (hj : j ∉ opened) (hi : input j = false) :
    (Instr.h j).apply (prepared opened input) = prepared (insert j opened) input := by
  classical
  funext y
  have hfalse : support opened input (Function.update y j false) ↔ support (insert j opened) input y := by
    constructor
    · intro h i hi'
      have hiNot : i ≠ j ∧ i ∉ opened := by simpa using hi'
      simpa [Function.update_of_ne hiNot.1] using h i hiNot.2
    · intro h i hi'
      by_cases hEq : i = j
      · subst i; simp [hi]
      · simpa [Function.update_of_ne hEq] using h i (by simp [hEq, hi'])
  have htrue : ¬support opened input (Function.update y j true) := by
    intro h
    simpa [hi] using h j hj
  have hentry : hMat (y j) false = hFactor := by
    cases y j <;> simp [hMat, hFactor]
  change (∑ b : Bool, hMat (y j) b * prepared opened input (Function.update y j b)) = _
  simp only [Fintype.sum_bool, prepared, if_neg htrue, mul_zero, zero_add, hentry]
  by_cases h : support (insert j opened) input y
  · rw [if_pos h, if_pos (hfalse.2 h), Finset.card_insert_of_notMem hj, pow_succ, mul_comm]
  · rw [if_neg h, if_neg (fun hb => h (hfalse.1 hb)), mul_zero]

private structure CNOT (n : ℕ) where
  control : Fin n
  target : Fin n
  distinct : control ≠ target

private def CNOT.instr {n : ℕ} (g : CNOT n) : Instr n := .cnot g.control g.target g.distinct

private def CNOT.flip {n : ℕ} (g : CNOT n) (x : Qubits n) : Qubits n :=
  Function.update x g.target (xor (x g.target) (x g.control))

private def preimage {n : ℕ} : List (CNOT n) → Qubits n → Qubits n
  | [] => id
  | g :: gs => fun x => g.flip (preimage gs x)

private def cnotLayers {n : ℕ} (gs : List (CNOT n)) : Layered n :=
  gs.map fun g => [g.instr]

private lemma cnotLayers_apply {n : ℕ} (gs : List (CNOT n)) (ψ : QState n) (y : Qubits n) :
    runLayered (cnotLayers gs) ψ y = ψ (preimage gs y) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runLayered (cnotLayers gs) (g.instr.apply ψ) y = _
    rw [ih]
    rfl

/-- The logical input is the third wire. The other input wires start in zero. -/
def baseInputWire : Fin 7 := 2

private def rowCnots : List (CNOT 7) :=
  [⟨0, 4, by decide⟩, ⟨3, 4, by decide⟩, ⟨1, 5, by decide⟩, ⟨3, 5, by decide⟩,
    ⟨0, 6, by decide⟩, ⟨1, 6, by decide⟩, ⟨3, 6, by decide⟩]

private def broadcastCnots : List (CNOT 7) :=
  [⟨2, 0, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 3, by decide⟩,
    ⟨2, 4, by decide⟩, ⟨2, 5, by decide⟩, ⟨2, 6, by decide⟩]

private def pivotCnots : List (CNOT 7) := [⟨0, 2, by decide⟩, ⟨1, 2, by decide⟩]

private def baseCnots : List (CNOT 7) := rowCnots ++ broadcastCnots ++ pivotCnots

/-- The seven-wire encoder prepares three free check coefficients and uses CNOT
for the reversible linear map to the selected Steane coset. -/
def baseEncoder : Layered 7 := [[.h 0], [.h 1], [.h 3]] ++ cnotLayers baseCnots

private lemma base_prepare (b : Bool) :
    runLayered ([[.h 0], [.h 1], [.h 3]] : Layered 7)
        (fun y => if y = inputBits baseInputWire b then 1 else 0) =
      prepared {3, 1, 0} (inputBits baseInputWire b) := by
  rw [← prepared_empty]
  change (Instr.h 3).apply ((Instr.h 1).apply ((Instr.h 0).apply (prepared ∅ _))) = _
  rw [prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne]),
    prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne]),
    prepared_h _ (by decide) (by simp [inputBits, baseInputWire, Function.update_of_ne])]
  simp

private def preimageWord {n : ℕ} : List (CNOT n) → (Fin n → ZMod 2) → Fin n → ZMod 2
  | [] => id
  | g :: gs => fun x =>
      let y := preimageWord gs x
      Function.update y g.target (y g.target + y g.control)

private lemma encoder_bit_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private lemma bit_xor (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases encoder_bit_cases a with rfl | rfl <;> rcases encoder_bit_cases b with rfl | rfl <;> simp [h]

private lemma preimage_bits {n : ℕ} (gs : List (CNOT n)) (x : Fin n → ZMod 2) :
    preimage gs (bitsOfZMod x) = bitsOfZMod (preimageWord gs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [preimage, preimageWord, ih]
    funext i
    by_cases h : i = g.target
    · subst i
      simp [CNOT.flip, bitsOfZMod, bit_xor]
    · simp [CNOT.flip, Function.update_of_ne h, bitsOfZMod]

private lemma support_base_iff (b : Bool) (y : Qubits 7) :
    support {3, 1, 0} (inputBits baseInputWire b) y ↔ y 2 = b ∧ y 4 = false ∧
      y 5 = false ∧ y 6 = false := by
  constructor
  · intro h
    exact ⟨by simpa [inputBits, baseInputWire] using h 2 (by decide),
      by simpa [inputBits, baseInputWire] using h 4 (by decide),
      by simpa [inputBits, baseInputWire] using h 5 (by decide),
      by simpa [inputBits, baseInputWire] using h 6 (by decide)⟩
  · rintro ⟨h₂, h₄, h₅, h₆⟩ i hi
    fin_cases i <;> first | contradiction | simpa [inputBits, baseInputWire] using h₂ |
      simpa [inputBits, baseInputWire] using h₄ | simpa [inputBits, baseInputWire] using h₅ |
      simpa [inputBits, baseInputWire] using h₆

private def s₀ (x : Fin 7 → ZMod 2) : ZMod 2 := x 0 + x 2 + x 4 + x 6
private def s₁ (x : Fin 7 → ZMod 2) : ZMod 2 := x 1 + x 2 + x 5 + x 6
private def s₂ (x : Fin 7 → ZMod 2) : ZMod 2 := x 3 + x 4 + x 5 + x 6
private def inputParity (x : Fin 7 → ZMod 2) : ZMod 2 := x 2 + x 1 + x 0

private lemma syndrome_iff (x : Fin 7 → ZMod 2) :
    checkMatrix *ᵥ x = 0 ↔ s₀ x = 0 ∧ s₁ x = 0 ∧ s₂ x = 0 := by
  have h₀ : (checkMatrix *ᵥ x) 0 = s₀ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₀]; ring
  have h₁ : (checkMatrix *ᵥ x) 1 = s₁ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₁]; ring
  have h₂ : (checkMatrix *ᵥ x) 2 = s₂ x := by
    simp [checkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, s₂]; ring
  constructor
  · intro h
    exact ⟨h₀.symm.trans (congrFun h 0), h₁.symm.trans (congrFun h 1), h₂.symm.trans (congrFun h 2)⟩
  · rintro ⟨h₀', h₁', h₂'⟩
    funext i
    fin_cases i
    · exact h₀.trans h₀'
    · exact h₁.trans h₁'
    · exact h₂.trans h₂'

private lemma preimageWord_append {n : ℕ} (gs hs : List (CNOT n)) (x : Fin n → ZMod 2) :
    preimageWord (gs ++ hs) x = preimageWord gs (preimageWord hs x) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, preimageWord, ih]

private lemma pivot_reverse (x : Fin 7 → ZMod 2) :
    preimageWord pivotCnots x = Function.update x 2 (inputParity x) := by
  funext i
  fin_cases i <;> rfl

private lemma broadcast_reverse (x : Fin 7 → ZMod 2) :
    preimageWord broadcastCnots x = fun i => if i = 2 then x i else x i + x 2 := by
  funext i
  fin_cases i <;> rfl

private lemma row_reverse (x : Fin 7 → ZMod 2) :
    preimageWord rowCnots x 2 = x 2 ∧
    preimageWord rowCnots x 4 = x 4 + x 3 + x 0 ∧
    preimageWord rowCnots x 5 = x 5 + x 3 + x 1 ∧
    preimageWord rowCnots x 6 = x 6 + x 3 + x 1 + x 0 := ⟨rfl, rfl, rfl, rfl⟩

private lemma input_after_reverse (x : Fin 7 → ZMod 2) :
    preimageWord baseCnots x 2 = inputParity x := by
  rw [baseCnots, preimageWord_append, preimageWord_append, (row_reverse _).1,
    broadcast_reverse, pivot_reverse]
  simp

private lemma check_after_reverse (x : Fin 7 → ZMod 2) :
    preimageWord baseCnots x 4 = s₁ x + s₂ x ∧
    preimageWord baseCnots x 5 = s₀ x + s₂ x ∧
    preimageWord baseCnots x 6 = s₀ x + s₁ x + s₂ x := by
  simp only [baseCnots, preimageWord_append]
  obtain ⟨_, h₄, h₅, h₆⟩ := row_reverse (preimageWord broadcastCnots (preimageWord pivotCnots x))
  rw [h₄, h₅, h₆, broadcast_reverse, pivot_reverse]
  have neq (i : Fin 7) (hi : i ≠ 2) : (Function.update x 2 (inputParity x)) i = x i :=
    Function.update_of_ne hi _ _
  simp only [if_neg (show (0 : Fin 7) ≠ 2 by decide),
    if_neg (show (1 : Fin 7) ≠ 2 by decide), if_neg (show (3 : Fin 7) ≠ 2 by decide),
    if_neg (show (4 : Fin 7) ≠ 2 by decide), if_neg (show (5 : Fin 7) ≠ 2 by decide),
    if_neg (show (6 : Fin 7) ≠ 2 by decide), neq (0 : Fin 7) (by decide), neq (1 : Fin 7) (by decide),
    neq (3 : Fin 7) (by decide), neq (4 : Fin 7) (by decide), neq (5 : Fin 7) (by decide),
    neq (6 : Fin 7) (by decide), Function.update_self]
  have h₂ : (2 : ZMod 2) = 0 := by decide
  have h₃ : (3 : ZMod 2) = 1 := by decide
  have h₄' : (4 : ZMod 2) = 0 := by decide
  have h₅' : (5 : ZMod 2) = 1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [s₀, s₁, s₂, inputParity]; ring_nf; simp [h₂, h₃, h₄', h₅'])

private lemma logicalParity_eq (x : Fin 7 → ZMod 2) :
    logicalParity x = decide (inputParity x + s₂ x = 1) := by
  unfold logicalParity
  congr 1
  change ((∑ i, x i) = 1) = _
  congr 1
  simp [Fin.sum_univ_succ, inputParity, s₂]; ring

private lemma base_support (x : Fin 7 → ZMod 2) (b : Bool) :
    support {3, 1, 0} (inputBits baseInputWire b) (preimage baseCnots (bitsOfZMod x)) ↔
      checkMatrix *ᵥ x = 0 ∧ logicalParity x = b := by
  rw [preimage_bits, support_base_iff, syndrome_iff, logicalParity_eq]
  obtain ⟨h₄, h₅, h₆⟩ := check_after_reverse x
  simp only [bitsOfZMod, input_after_reverse, h₄, h₅, h₆]
  have hFalse (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by
    rcases encoder_bit_cases a with rfl | rfl <;> decide
  simp only [hFalse]
  constructor
  · rintro ⟨h, h₄, h₅, h₆⟩
    have hz₂ : s₂ x = 0 := by linear_combination h₄ + h₅ - h₆
    have hz₀ : s₀ x = 0 := by simpa [hz₂] using h₅
    have hz₁ : s₁ x = 0 := by simpa [hz₂] using h₄
    exact ⟨⟨hz₀, hz₁, hz₂⟩, by simpa [hz₂] using h⟩
  · rintro ⟨⟨hz₀, hz₁, hz₂⟩, h⟩
    simp_all

private lemma run_baseEncoder (b : Bool) (y : Qubits 7) :
    runLayered baseEncoder (fun x => if x = inputBits baseInputWire b then 1 else 0) y =
      prepared {3, 1, 0} (inputBits baseInputWire b) (preimage baseCnots y) := by
  rw [baseEncoder]
  change (List.foldl (fun st l => runLayer l st) _ (_ ++ _)) y = _
  rw [List.foldl_append]
  change runLayered (cnotLayers baseCnots) (runLayered [[.h 0], [.h 1], [.h 3]] _) y = _
  rw [base_prepare, cnotLayers_apply]

attribute [local irreducible] baseEncoder in
/-- The explicit H/CNOT circuit prepares either normalized logical basis state. -/
lemma baseEncoder_correct (b : Bool) :
    encodedState (N := 7 ^ 1) baseEncoder baseInputWire b = logicalState 1 b := by
  apply WithLp.ofLp_injective 2
  funext q
  obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ 1)).surjective q
  simp only [bitsEquiv_apply, encodedState, WithLp.ofLp_toLp]
  have hRun := run_baseEncoder b (bitsOfZMod x)
  simp only [inputBits] at hRun
  refine hRun.trans ?_
  rw [logicalState_amplitude, base_normalization]
  have hDual : x ∈ binDual (checks 1) ↔ checkMatrix *ᵥ x = 0 := by
    rw [checks_one_eq, mem_binDual_checkSpace_iff]
  unfold prepared
  rw [show ({3, 1, 0} : Finset (Fin 7)).card = 3 by decide]
  classical
  exact if_congr ((base_support x b).trans (and_congr hDual.symm Iff.rfl)) rfl rfl

/-- Move each instruction along a wire embedding. -/
def embedInstr {n m : ℕ} (e : Fin n ↪ Fin m) : Instr n → Instr m
  | .h i => .h (e i)
  | .s i => .s (e i)
  | .t i => .t (e i)
  | .x i => .x (e i)
  | .cnot i j hij => .cnot (e i) (e j) (fun h => hij (e.injective h))

/-- Run a circuit on the embedded wires of a larger register. -/
def embedCircuit {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) : Layered m :=
  c.map (List.map (embedInstr e))

/-- Replace the selected bits and leave the remaining configuration fixed. -/
noncomputable def replaceBits {n m : ℕ} (e : Fin n ↪ Fin m) (outside : Qubits m)
    (inside : Qubits n) : Qubits m := by
  classical
  exact fun j => if h : ∃ i : Fin n, e i = j then inside h.choose else outside j

@[simp] lemma replaceBits_inside {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (i : Fin n) : replaceBits e x y (e i) = y i := by
  classical
  unfold replaceBits
  rw [dif_pos (show ∃ j : Fin n, e j = e i from ⟨i, rfl⟩)]
  congr 1
  exact e.injective (Exists.choose_spec (p := fun j : Fin n => e j = e i) ⟨i, rfl⟩)

lemma replaceBits_outside {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n)
    (j : Fin m) (hj : ¬∃ i, e i = j) : replaceBits e x y j = x j := by
  classical
  unfold replaceBits
  rw [dif_neg hj]

lemma replaceBits_restrict {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) :
    replaceBits e x (x ∘ e) = x := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact replaceBits_inside e x (x ∘ e) i
  · exact replaceBits_outside e x (x ∘ e) j hj

private lemma replaceBits_update {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits n) (i : Fin n) (b : Bool) :
    replaceBits e x (Function.update y i b) = Function.update (replaceBits e x y) (e i) b := by
  funext j
  by_cases hj : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := hj
    by_cases hki : k = i
    · subst k; simp
    · rw [replaceBits_inside, Function.update_of_ne hki,
        Function.update_of_ne (fun h => hki (e.injective h)), replaceBits_inside]
  · have hji : j ≠ e i := fun h => hj ⟨i, h.symm⟩
    rw [replaceBits_outside e x _ j hj, Function.update_of_ne hji, replaceBits_outside e x y j hj]

private lemma apply1_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix Bool Bool ℂ) (i : Fin n)
    (x : Qubits m) (ψ : QState m) :
    (fun y => apply1 U (e i) ψ (replaceBits e x y)) =
      apply1 U i (fun y => ψ (replaceBits e x y)) := by
  funext y
  simp [apply1, ← replaceBits_update]

private lemma cnot_fiber {n m : ℕ} (e : Fin n ↪ Fin m) {i j : Fin n} (hij : i ≠ j)
    (x : Qubits m) (ψ : QState m) :
    (fun y => cnotState (e i) (e j) (fun h => hij (e.injective h)) ψ (replaceBits e x y)) =
      cnotState i j hij (fun y => ψ (replaceBits e x y)) := by
  funext y
  simp [cnotState, ← replaceBits_update]

private lemma instr_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (g : Instr n) (x : Qubits m)
    (ψ : QState m) :
    (fun y => (embedInstr e g).apply ψ (replaceBits e x y)) =
      g.apply (fun y => ψ (replaceBits e x y)) := by
  cases g
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact apply1_fiber e _ _ x ψ
  · exact cnot_fiber e (by assumption) x ψ

private lemma runLayer_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (l : List (Instr n))
    (x : Qubits m) (ψ : QState m) :
    (fun y => runLayer (l.map (embedInstr e)) ψ (replaceBits e x y)) =
      runLayer l (fun y => ψ (replaceBits e x y)) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    change (fun y => runLayer (l.map (embedInstr e)) ((embedInstr e g).apply ψ) (replaceBits e x y)) =
      runLayer l (g.apply (fun y => ψ (replaceBits e x y)))
    rw [ih, instr_fiber]

/-- Evaluating an embedded circuit on a fixed outside configuration is the same as
running the original circuit on the amplitudes in that fiber. -/
lemma runEmbedded_fiber {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (x : Qubits m)
    (ψ : QState m) :
    (fun y => runLayered (embedCircuit e c) ψ (replaceBits e x y)) =
      runLayered c (fun y => ψ (replaceBits e x y)) := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change (fun y => runLayered (embedCircuit e c) (runLayer (l.map (embedInstr e)) ψ)
      (replaceBits e x y)) = runLayered c (runLayer l (fun y => ψ (replaceBits e x y)))
    rw [ih, runLayer_fiber]

lemma runEmbedded_apply {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState m) (x : Qubits m) :
    runLayered (embedCircuit e c) ψ x = runLayered c (fun y => ψ (replaceBits e x y)) (x ∘ e) := by
  have h := congrFun (runEmbedded_fiber e c x ψ) (x ∘ e)
  rwa [replaceBits_restrict] at h


/-- The `j`-th wire in Steane block `i` is numbered by its row-major index. -/
def blockWire (v : ℕ) (i : Fin 7) : Fin (7 ^ v) ↪ Fin (7 ^ (v + 1)) where
  toFun j := Fin.cast (pow_succ' 7 v).symm (finProdFinEquiv (i, j))
  inj' := by
    intro j k h
    have hPair : (i, j) = (i, k) := finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
    exact congrArg Prod.snd hPair

/-- The logical input wire, recursively selected in the third inner block. -/
def encoderInput : (v : ℕ) → Fin (7 ^ v)
  | 0 => 0
  | 1 => baseInputWire
  | v + 2 => blockWire (v + 1) baseInputWire (encoderInput (v + 1))

/-- The input wire of each block forms the outer seven-wire register. -/
def outerWires (v : ℕ) : Fin 7 ↪ Fin (7 ^ (v + 1)) where
  toFun i := blockWire v i (encoderInput v)
  inj' := by
    intro i j h
    have hPair : (i, encoderInput v) = (j, encoderInput v) :=
      finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
    exact congrArg Prod.fst hPair

/-- Apply the base encoder across the seven block input wires, then encode inside each block. -/
def encoder : (v : ℕ) → Layered (7 ^ v)
  | 0 => []
  | 1 => baseEncoder
  | v + 2 => embedCircuit (outerWires (v + 1)) baseEncoder ++
      (List.ofFn fun i => embedCircuit (blockWire (v + 1) i) (encoder (v + 1))).flatten

private lemma baseEncoder_singleton {l : List (Instr 7)} (hl : l ∈ baseEncoder) : l.length = 1 := by
  simp only [baseEncoder, cnotLayers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hl
  rcases hl with (rfl | rfl | rfl) | ⟨_, _, rfl⟩ <;> rfl

private lemma embedCircuit_singleton {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n)
    (h : ∀ l ∈ c, l.length = 1) {l : List (Instr m)} (hl : l ∈ embedCircuit e c) : l.length = 1 := by
  simp only [embedCircuit, List.mem_map] at hl
  obtain ⟨l, hm, rfl⟩ := hl
  simpa using h l hm

private lemma encoder_singleton : ∀ (v : ℕ) (l : List (Instr (7 ^ v))), l ∈ encoder v → l.length = 1
  | 0, l, hl => by simp [encoder] at hl
  | 1, l, hl => baseEncoder_singleton hl
  | v + 2, l, hl => by
    simp only [encoder, List.mem_append, List.mem_flatten, List.mem_ofFn] at hl
    rcases hl with h | ⟨_, ⟨i, rfl⟩, h⟩
    · exact embedCircuit_singleton _ _ (fun _ h => baseEncoder_singleton h) h
    · exact embedCircuit_singleton _ _ (fun c h => encoder_singleton (v + 1) c h) h

/-- Every circuit layer contains a single gate and is well formed. -/
lemma encoder_layerOk (v : ℕ) (l : List (Instr (7 ^ v))) (hl : l ∈ encoder v) : LayerOk l := by
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 (encoder_singleton v l hl)
  simp [LayerOk]

end QSampVerif.Steane

-- From Definitions/QSampVerif_SteaneEncoderCorrectness.lean

/-!
# Semantics of the concatenated Steane encoder

The outer encoder produces a superposition of seven-bit words. Running the
inner encoders separately replaces every basis word by the tensor product
of its seven encoded bits. At each output word, the inner block parities
select at most one outer word. The recursive dual checks determine the
support, and preservation of Born weight fixes the common amplitude.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity CSS PauliBinary
open scoped BigOperators Matrix

open Classical in
private def basisAmp {n : ℕ} (x : Qubits n) : QState n := fun y => if y = x then 1 else 0

private def input {n : ℕ} (i : Fin n) (b : Bool) : Qubits n := Function.update (fun _ => false) i b

private noncomputable def instrLinear {n : ℕ} (g : Instr n) : QState n →ₗ[ℂ] QState n where
  toFun := g.apply
  map_add' f h := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    cases g <;> simp [Instr.apply, apply1, cnotState, smul_eq_mul, mul_left_comm, mul_add]

private noncomputable def layerLinear {n : ℕ} : List (Instr n) → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | g :: l => (layerLinear l).comp (instrLinear g)

private lemma layerLinear_apply {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    layerLinear l ψ = runLayer l ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    exact ih (g.apply ψ)

private noncomputable def circuitLinear {n : ℕ} : Layered n → QState n →ₗ[ℂ] QState n
  | [] => LinearMap.id
  | l :: c => (circuitLinear c).comp (layerLinear l)

private lemma circuitLinear_apply {n : ℕ} (c : Layered n) (ψ : QState n) :
    circuitLinear c ψ = runLayered c ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    change circuitLinear c (layerLinear l ψ) = runLayered c (runLayer l ψ)
    rw [layerLinear_apply, ih]

private lemma runLayered_smul {n : ℕ} (c : Layered n) (a : ℂ) (ψ : QState n) :
    runLayered c (a • ψ) = a • runLayered c ψ := by
  simp only [← circuitLinear_apply, map_smul]

private lemma runLayered_sum {α : Type*} {n : ℕ} (c : Layered n) (s : Finset α) (ψ : α → QState n) :
    runLayered c (∑ x ∈ s, ψ x) = ∑ x ∈ s, runLayered c (ψ x) := by
  simp only [← circuitLinear_apply, map_sum]

private lemma runLayered_append {n : ℕ} (c d : Layered n) (ψ : QState n) :
    runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) := by simp [runLayered, List.foldl_append]

private def blockFactors {v : ℕ} (ψ : Fin 7 → QState (7 ^ v)) : QState (7 ^ (v + 1)) :=
  fun x => ∏ i, ψ i (x ∘ blockWire v i)

private lemma blockWire_eq {v : ℕ} {i k : Fin 7} {j r : Fin (7 ^ v)}
    (h : blockWire v i j = blockWire v k r) : i = k ∧ j = r := by
  have hPair : (i, j) = (k, r) := finProdFinEquiv.injective (Fin.cast_injective (pow_succ' 7 v).symm h)
  exact ⟨congrArg Prod.fst hPair, congrArg Prod.snd hPair⟩

private lemma replaceBits_block_other {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    {i k : Fin 7} (h : k ≠ i) : replaceBits (blockWire v i) x y ∘ blockWire v k = x ∘ blockWire v k := by
  funext j
  exact replaceBits_outside (blockWire v i) x y _ fun ⟨r, he⟩ => h (blockWire_eq he).1.symm

private lemma replaceBits_block_same {v : ℕ} (x : Qubits (7 ^ (v + 1))) (y : Qubits (7 ^ v))
    (i : Fin 7) : replaceBits (blockWire v i) x y ∘ blockWire v i = y := by
  funext j
  exact replaceBits_inside (blockWire v i) x y j

private lemma run_blockFactors {v : ℕ} (c : Layered (7 ^ v)) (i : Fin 7) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (embedCircuit (blockWire v i) c) (blockFactors ψ) =
      blockFactors (Function.update ψ i (runLayered c (ψ i))) := by
  classical
  funext x
  let k : ℂ := ∏ j ∈ (Finset.univ : Finset (Fin 7)).erase i, ψ j (x ∘ blockWire v j)
  have hfiber : (fun y => blockFactors ψ (replaceBits (blockWire v i) x y)) = k • ψ i := by
    funext y
    change (∏ j, ψ j (replaceBits (blockWire v i) x y ∘ blockWire v j)) = k * ψ i y
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), replaceBits_block_same, mul_comm (ψ i y)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [replaceBits_block_other x y (Finset.ne_of_mem_erase hj)]
  rw [runEmbedded_apply, hfiber, runLayered_smul]
  change k * runLayered c (ψ i) (x ∘ blockWire v i) =
    ∏ j, (Function.update ψ i (runLayered c (ψ i))) j (x ∘ blockWire v j)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    mul_comm k]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma run_blocks {v : ℕ} (s : List (Fin 7)) (hs : s.Nodup) (c : Layered (7 ^ v))
    (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (s.flatMap (fun i => embedCircuit (blockWire v i) c)) (blockFactors ψ) =
      blockFactors (fun i => if i ∈ s then runLayered c (ψ i) else ψ i) := by
  induction s generalizing ψ with
  | nil => simp [runLayered]
  | cons j s ih =>
    have hj : j ∉ s := (List.nodup_cons.1 hs).1
    have hs' := (List.nodup_cons.1 hs).2
    rw [List.flatMap_cons, runLayered_append, run_blockFactors, ih hs']
    congr 1
    funext i
    by_cases h : i = j
    · subst i
      simp [hj]
    · simp [h]

private lemma run_each_block {v : ℕ} (c : Layered (7 ^ v)) (ψ : Fin 7 → QState (7 ^ v)) :
    runLayered (List.ofFn fun i => embedCircuit (blockWire v i) c).flatten (blockFactors ψ) =
      blockFactors (fun i => runLayered c (ψ i)) := by
  let f (i : Fin 7) := embedCircuit (blockWire v i) c
  have h (l : List (Fin 7)) : (l.map f).flatten = l.flatMap f := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  rw [List.ofFn_eq_map, h, run_blocks _ (List.nodup_finRange 7)]
  simp

private def outsideZero {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) : Prop :=
  ∀ j, (¬∃ i, e i = j) → x j = false

private noncomputable def onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) : QState m :=
  open Classical in fun x => if outsideZero e x then ψ (x ∘ e) else 0

private lemma outsideZero_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y : Qubits n) :
    outsideZero e (replaceBits e x y) ↔ outsideZero e x := by
  constructor
  · intro h j hj
    rw [← replaceBits_outside e x y j hj]
    exact h j hj
  · intro h j hj
    rw [replaceBits_outside e x y j hj]
    exact h j hj

private lemma onRegister_input {n m : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) (b : Bool) :
    onRegister e (basisAmp (input i b)) = basisAmp (input (e i) b) := by
  classical
  funext x
  have hEq : outsideZero e x ∧ x ∘ e = input i b ↔ x = input (e i) b := by
    constructor
    · rintro ⟨ho, hi⟩
      funext j
      by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        have hk := congrFun hi k
        change x (e k) = input i b k at hk
        by_cases hki : k = i
        · subst k
          simpa [input] using hk
        · simpa [input, Function.update_of_ne hki,
            Function.update_of_ne (fun h => hki (e.injective h))] using hk
      · have hji : j ≠ e i := fun he => hj ⟨i, he.symm⟩
        exact (ho j hj).trans (by simp [input, hji])
    · rintro rfl
      refine ⟨fun j hj => Function.update_of_ne (fun h => hj ⟨i, h.symm⟩) _ _, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [input]
      · have he : e k ≠ e i := fun h => hki (e.injective h)
        simp [input, Function.update_of_ne hki, Function.update_of_ne he]
  unfold onRegister basisAmp
  by_cases hx : x = input (e i) b
  · obtain ⟨ho, hi⟩ := hEq.2 hx
    rw [if_pos ho, if_pos hi, if_pos hx]
  · rw [if_neg hx]
    by_cases ho : outsideZero e x
    · rw [if_pos ho, if_neg (fun h => hx (hEq.1 ⟨ho, h⟩))]
    · rw [if_neg ho]

private lemma run_onRegister {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState n) :
    runLayered (embedCircuit e c) (onRegister e ψ) = onRegister e (runLayered c ψ) := by
  classical
  funext x
  rw [runEmbedded_apply]
  have hFiber : (fun y => onRegister e ψ (replaceBits e x y)) = if outsideZero e x then ψ else 0 := by
    funext y
    by_cases hx : outsideZero e x
    · have he : replaceBits e x y ∘ e = y := funext (replaceBits_inside e x y)
      simp only [onRegister, if_pos hx, if_pos ((outsideZero_replace e x y).2 hx), he]
    · simp only [onRegister, if_neg hx, if_neg (fun h => hx ((outsideZero_replace e x y).1 h)), Pi.zero_apply]
  rw [hFiber, onRegister]
  split_ifs
  · rfl
  · simp [← circuitLinear_apply]

private lemma blockWire_surjective (v : ℕ) (j : Fin (7 ^ (v + 1))) : ∃ i k, blockWire v i k = j := by
  let e : Fin 7 × Fin (7 ^ v) ≃ Fin (7 ^ (v + 1)) :=
    finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv
  obtain ⟨⟨i, k⟩, h⟩ := e.surjective j
  exact ⟨i, k, h⟩

private lemma onRegister_block_basis (v : ℕ) (z : Qubits 7) :
    onRegister (outerWires v) (basisAmp z) =
      blockFactors (fun i => basisAmp (input (encoderInput v) (z i))) := by
  classical
  funext x
  let a := encoderInput v
  have hNo (i : Fin 7) (j : Fin (7 ^ v)) (hj : j ≠ a) :
      ¬∃ i', outerWires v i' = blockWire v i j := by
    rintro ⟨i', hi'⟩
    exact hj (blockWire_eq hi').2.symm
  have hCriterion : outsideZero (outerWires v) x ∧ x ∘ outerWires v = z ↔
      ∀ i, x ∘ blockWire v i = input a (z i) := by
    constructor
    · rintro ⟨ho, hz⟩ i
      funext j
      by_cases hj : j = a
      · subst j
        have hi := congrFun hz i
        change x (blockWire v i a) = z i at hi
        simpa [input] using hi
      · exact (ho _ (hNo i j hj)).trans (by simp [input, hj])
    · intro h
      constructor
      · intro j hj
        obtain ⟨i, k, rfl⟩ := blockWire_surjective v j
        have hk : k ≠ a := fun he => hj ⟨i, by rw [he]; rfl⟩
        have h0 := congrFun (h i) k
        simpa [input, Function.update_of_ne hk] using h0
      · funext i
        have hi := congrFun (h i) a
        change x (blockWire v i a) = z i
        simpa [input] using hi
  simp only [onRegister, basisAmp, blockFactors, Fintype.prod_ite_zero, Finset.prod_const_one]
  by_cases h : ∀ i, x ∘ blockWire v i = input a (z i)
  · obtain ⟨ho, hz⟩ := hCriterion.2 h
    rw [if_pos h, if_pos ho, if_pos hz]
  · rw [if_neg h]
    by_cases ho : outsideZero (outerWires v) x
    · rw [if_pos ho, if_neg (fun hz => h (hCriterion.1 ⟨ho, hz⟩))]
    · rw [if_neg ho]

private lemma onRegister_expansion {n m : ℕ} (e : Fin n ↪ Fin m) (ψ : QState n) :
    onRegister e ψ = ∑ z : Qubits n, ψ z • onRegister e (basisAmp z) := by
  classical
  funext x
  simp only [onRegister, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hx : outsideZero e x
  · simp only [if_pos hx, basisAmp]
    rw [Finset.sum_eq_single (x ∘ e)]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · simp [hx]

private lemma raw_encodedState {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    (encodedState c i b).ofLp = runLayered c (basisAmp (input i b)) := rfl

private lemma encoded_succ_expansion (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = CSS.logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp =
      ∑ z : Qubits 7, (CSS.logicalState 1 b).ofLp z •
        blockFactors (fun i => (CSS.logicalState (v + 1) (z i)).ofLp) := by
  rw [raw_encodedState]
  change runLayered (embedCircuit (outerWires (v + 1)) baseEncoder ++
    (List.ofFn fun i => embedCircuit (blockWire (v + 1) i) (encoder (v + 1))).flatten)
    (basisAmp (input (outerWires (v + 1) baseInputWire) b)) = _
  rw [runLayered_append, ← onRegister_input, run_onRegister, ← raw_encodedState, baseEncoder_correct,
    onRegister_expansion, runLayered_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [runLayered_smul, onRegister_block_basis, run_each_block]
  have hFactors : (fun i : Fin 7 =>
      runLayered (encoder (v + 1)) (basisAmp (input (encoderInput (v + 1)) (z i)))) =
      (fun i : Fin 7 => (logicalState (v + 1) (z i)).ofLp) := by
    funext i
    rw [← raw_encodedState, hInner]
  rw [hFactors]

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private def restrictBlock {v : ℕ} (x : Word (7 ^ (v + 1))) (i : Fin 7) : Word (7 ^ v) :=
  x ∘ blockWire v i

private def parityWord {v : ℕ} (x : Word (7 ^ (v + 1))) : Word 7 :=
  fun i => ∑ j, restrictBlock x i j

private lemma parityWord_bit {v : ℕ} (x : Word (7 ^ (v + 1))) (i : Fin 7) :
    bitsOfZMod (parityWord x) i = logicalParity (restrictBlock x i) := rfl

private lemma parityWord_parity {v : ℕ} (x : Word (7 ^ (v + 1))) :
    logicalParity (parityWord x) = logicalParity x := by
  have h : (∑ i, parityWord x i) = ∑ j, x j := by
    change (∑ i, ∑ j, x (blockWire v i j)) = _
    rw [← Fintype.sum_prod_type (fun p : Fin 7 × Fin (7 ^ v) => x (blockWire v p.1 p.2))]
    exact Equiv.sum_comp (finProdFinEquiv.trans (Fin.castOrderIso (pow_succ' 7 v).symm).toEquiv) x
  change decide ((∑ i, parityWord x i) = 1) = decide ((∑ j, x j) = 1)
  rw [h]

private lemma mem_dual_cast {n m : ℕ} (h : n = m)
    (C : Submodule (ZMod 2) (Word n)) (x : Word m) :
    x ∈ binDual (h ▸ C) ↔ (x ∘ Fin.cast h) ∈ binDual C := by
  subst m
  rfl

private lemma dual_succ_iff (v : ℕ) (x : Word (7 ^ (v + 1))) :
    x ∈ binDual (checks (v + 1)) ↔ (∀ i, restrictBlock x i ∈ binDual (checks v)) ∧
      parityWord x ∈ binDual (checks 1) := by
  rw [checks, mem_dual_cast, mem_binDual_checks_next_iff]
  change (∀ i, restrictBlock x i ∈ binDual (checks v)) ∧ parityWord x ∈ binDual checkSpace ↔ _
  rw [checks_one_eq]

private lemma encoded_succ_amplitude (v : ℕ) (b : Bool) (x : Word (7 ^ (v + 2)))
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    (encodedState (encoder (v + 2)) (encoderInput (v + 2)) b).ofLp (bitsOfZMod x) =
      open Classical in if x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b then
        logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 else 0 := by
  classical
  rw [encoded_succ_expansion v b hInner]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, blockFactors]
  have hRestrict (i : Fin 7) : bitsOfZMod x ∘ blockWire (v + 1) i = bitsOfZMod (restrictBlock x i) := rfl
  simp_rw [hRestrict, logicalState_amplitude]
  let z := bitsOfZMod (parityWord x)
  rw [Finset.sum_eq_single z]
  · rw [show z = bitsOfZMod (parityWord x) from rfl, logicalState_amplitude, parityWord_parity]
    simp only [← parityWord_bit x, and_true, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hDual := dual_succ_iff (v + 1) x
    by_cases hIn : ∀ i, restrictBlock x i ∈ binDual (checks (v + 1))
    · by_cases hOut : parityWord x ∈ binDual (checks 1) ∧ logicalParity x = b
      · have hFull : x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b :=
          ⟨hDual.2 ⟨hIn, hOut.1⟩, hOut.2⟩
        rw [if_pos hIn, if_pos hOut, if_pos hFull]
      · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) :=
          fun h => hOut ⟨(hDual.1 h.1).2, h.2⟩
        rw [if_pos hIn, if_neg hOut, if_neg hFull, zero_mul]
    · have hFull : ¬ (x ∈ binDual (checks (v + 2)) ∧ logicalParity x = b) := fun h => hIn (hDual.1 h.1).1
      rw [if_neg hIn, if_neg hFull, mul_zero]
  · intro w _ hw
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    have hGuard : ¬ (restrictBlock x i ∈ binDual (checks (v + 1)) ∧
        logicalParity (restrictBlock x i) = w i) := by
      intro h
      exact hi (h.2.symm.trans (parityWord_bit x i).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hGuard), mul_zero]
  · simp

private lemma encodedState_norm {n : ℕ} (c : Layered n) (i : Fin n) (b : Bool) :
    ‖encodedState c i b‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change √(∑ x, ‖(encodedState c i b).ofLp x‖ ^ 2) = 1
  rw [raw_encodedState, runLayered_preserves_born_weight,
    Finset.sum_eq_single (input i b)]
  · simp [basisAmp]
  · intro z _ hz
    simp [basisAmp, hz]
  · simp

private lemma logicalNormalization_real_pos (v : ℕ) :
    ∃ r : ℝ, 0 < r ∧ logicalNormalization v = (r : ℂ) := by
  have hNonzero : logicalNormalization v ≠ 0 := by
    intro h0
    have hState : logicalState v false = 0 := by
      apply WithLp.ofLp_injective 2
      funext q
      obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ v)).surjective q
      simp [logicalState_amplitude, h0]
    have h := logicalState_norm v false
    simp [hState] at h
  unfold logicalNormalization
  refine ⟨_, lt_of_le_of_ne (by positivity) ?_, rfl⟩
  intro h0
  apply hNonzero
  unfold logicalNormalization
  rw [← h0, Complex.ofReal_zero]

private lemma encoder_succ_correct (v : ℕ) (b : Bool)
    (hInner : ∀ b, encodedState (encoder (v + 1)) (encoderInput (v + 1)) b = logicalState (v + 1) b) :
    encodedState (encoder (v + 2)) (encoderInput (v + 2)) b = logicalState (v + 2) b := by
  obtain ⟨a, ha, hA⟩ := logicalNormalization_real_pos 1
  obtain ⟨d, hd, hD⟩ := logicalNormalization_real_pos (v + 1)
  obtain ⟨r, hr, hR⟩ := logicalNormalization_real_pos (v + 2)
  let scale := a * d ^ 7 / r
  have hScale : (scale : ℂ) * logicalNormalization (v + 2) =
      logicalNormalization 1 * logicalNormalization (v + 1) ^ 7 := by
    rw [hA, hD, hR, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr.ne']
  have hState : encodedState (encoder (v + 2)) (encoderInput (v + 2)) b =
      (scale : ℂ) • logicalState (v + 2) b := by
    apply WithLp.ofLp_injective 2
    funext q
    obtain ⟨x, rfl⟩ := (bitsEquiv (7 ^ (v + 2))).surjective q
    simp only [bitsEquiv_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      encoded_succ_amplitude v b x hInner, logicalState_amplitude]
    split_ifs
    · exact hScale.symm
    · simp
  have hNorm := encodedState_norm (encoder (v + 2)) (encoderInput (v + 2)) b
  have hScalePos : 0 ≤ scale := by dsimp [scale]; positivity
  rw [hState, norm_smul, logicalState_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hScalePos] at hNorm
  rw [hState, hNorm, Complex.ofReal_one, one_smul]

/-- The explicit concatenated Clifford circuit prepares the normalized logical state at every
positive depth. -/
lemma encoder_correct (v : ℕ) (hv : 1 ≤ v) (b : Bool) :
    encodedState (encoder v) (encoderInput v) b = logicalState v b := by
  have h : ∀ (k : ℕ) (b : Bool),
      encodedState (encoder (k + 1)) (encoderInput (k + 1)) b = logicalState (k + 1) b := by
    intro k
    induction k with
    | zero => exact baseEncoder_correct
    | succ k ih => exact fun b => encoder_succ_correct k b ih
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  exact h k b

end QSampVerif.Steane

-- From Definitions/QSampVerif_SteaneStrictDecoder.lean

/-!
# Strict measurement decoding for concatenated Steane codes

Read the seven children of each block in order. Every child must pass its
inner checks, and the three base checks must vanish on the child parities.
The returned bit is the parity of the whole block.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity
open CSS (logicalParity)
open scoped Matrix

/-- Identify the seven measured bits with a binary word and apply the three Steane checks. -/
def decodeSeven (bits : Str) : Option Bool :=
  let x : Fin 7 → ZMod 2 := fun i => if bits.getD i.val false then 1 else 0
  if checkMatrix *ᵥ x = 0 then some (logicalParity x) else none

/-- Decode a fixed number of consecutive child blocks, keeping their logical bits in order. -/
def readChildren (decode : Str → Option (Bool × Str)) : ℕ → Str → Option (Str × Str)
  | 0, rest => some ([], rest)
  | n + 1, input => do
    let (bit, rest) ← decode input
    let (bits, rest') ← readChildren decode n rest
    return (bit :: bits, rest')

/-- Check a concatenated block at the head of the input, returning its logical bit and the
unconsumed suffix on success. -/
def decodePrefix : ℕ → Str → Option (Bool × Str)
  | 0, [] => none
  | 0, bit :: rest => some (bit, rest)
  | v + 1, input => do
    let (bits, rest) ← readChildren (decodePrefix v) 7 input
    let bit ← decodeSeven bits
    return (bit, rest)

private theorem readChildren_spec {α : Type} (decode : Str → Option (Bool × Str))
    (encode : α → Str) (valid : α → Prop) [DecidablePred valid] (bit : α → Bool)
    (children : List α) (rest : Str)
    (hDecode : ∀ a ∈ children, ∀ tail,
      decode (encode a ++ tail) = if valid a then some (bit a, tail) else none) :
    readChildren decode children.length (children.flatMap encode ++ rest) =
      open Classical in
      if ∀ a ∈ children, valid a then some (children.map bit, rest) else none := by
  classical
  induction children with
  | nil => simp [readChildren]
  | cons a children ih =>
    have hHead := hDecode a (by simp) (children.flatMap encode ++ rest)
    have hTail := ih (fun b hb => hDecode b (List.mem_cons_of_mem _ hb))
    simp only [List.length_cons, readChildren, List.flatMap_cons, List.append_assoc,
      hHead, List.map_cons, List.forall_mem_cons]
    by_cases ha : valid a
    · by_cases hc : ∀ b ∈ children, valid b
      · have hGood := hTail.trans (if_pos hc)
        rw [if_pos ha, if_pos (And.intro ha hc)]
        change (readChildren decode children.length (children.flatMap encode ++ rest)).bind
          (fun p => some (bit a :: p.1, p.2)) = some (bit a :: List.map bit children, rest)
        rw [hGood]
        rfl
      · have hBad := hTail.trans (if_neg hc)
        simp [ha, hc, hBad]
    · simp [ha]

private theorem decoder_logicalParity_eq {n : ℕ} (x : Fin n → ZMod 2) :
    logicalParity x = decide ((∑ i, x i) = 1) := rfl

private theorem strictDecZ_eq {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) :
    strictDecZ C x = (open Classical in if x ∈ binDual C then some (logicalParity x) else none) := by
  classical
  unfold strictDecZ
  by_cases h : x ∈ binDual C
  · have hCheck : ∀ w ∈ C, w ⬝ᵥ x = 0 := h
    rw [if_pos hCheck, if_pos h]
    simp [dotProduct, decoder_logicalParity_eq]
  · have hCheck : ¬∀ w ∈ C, w ⬝ᵥ x = 0 := h
    rw [if_neg hCheck, if_neg h]

private theorem decodePrefix_zero (x : Fin (7 ^ 0) → ZMod 2) (rest : Str) :
    decodePrefix 0 (wordStr x ++ rest) = (strictDecZ (checks 0) x).map (fun b => (b, rest)) := by
  have hx : x ∈ binDual (checks 0) := by
    intro y hy
    change y ∈ (⊥ : Submodule (ZMod 2) (Fin 1 → ZMod 2)) at hy
    rw [(Submodule.mem_bot (ZMod 2)).mp hy, zero_dotProduct]
  rw [strictDecZ_eq, if_pos hx]
  simp [wordStr, decodePrefix, decoder_logicalParity_eq]

private theorem wordStr_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    wordStr x = (List.ofFn (id : Fin 7 → Fin 7)).flatMap (fun i => wordStr (block x i)) := by
  rw [List.flatMap_def, List.map_ofFn, wordStr, List.ofFn_mul]
  simp [wordStr, block, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem logicalParity_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    logicalParity (blockParity x) = logicalParity x := by
  change decide ((∑ i, blockParity x i) = 1) = decide ((∑ i, x i) = 1)
  have h : (∑ i, blockParity x i) = ∑ i, x i := by
    rw [← (finProdFinEquiv : Fin 7 × Fin n ≃ _).sum_comp x, Fintype.sum_prod_type]
    rfl
  rw [h]

private theorem zmod_bit (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by decide +revert

private theorem logicalParity_word {n : ℕ} (x : Fin n → ZMod 2) :
    (if logicalParity x then (1 : ZMod 2) else 0) = ∑ i, x i := by
  change (if decide ((∑ i, x i) = 1) then (1 : ZMod 2) else 0) = _
  simpa using zmod_bit (∑ i, x i)

private theorem decodeSeven_blocks {n : ℕ} (x : Fin (7 * n) → ZMod 2) :
    decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i)) =
      (open Classical in if blockParity x ∈ binDual checkSpace then some (logicalParity x) else none) := by
  have hWord : (fun i : Fin 7 =>
      if (List.ofFn fun j : Fin 7 => logicalParity (block x j)).getD i.val false
      then (1 : ZMod 2) else 0) = blockParity x := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact logicalParity_word (block x i)
  simp only [decodeSeven, hWord, mem_binDual_checkSpace_iff, logicalParity_blocks]

set_option maxHeartbeats 1200000 in
private theorem decodePrefix_succ (v : ℕ)
    (ih : ∀ (c : Fin (7 ^ v) → ZMod 2) (tail : Str),
      decodePrefix v (wordStr c ++ tail) = (strictDecZ (checks v) c).map (fun b => (b, tail)))
    (x : Fin (7 * 7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix (v + 1) (wordStr x ++ rest) =
      (strictDecZ (concatCheck (checks v)) x).map (fun b => (b, rest)) := by
  classical
  let children := List.ofFn (id : Fin 7 → Fin 7)
  have hRead := readChildren_spec (decodePrefix v) (fun i : Fin 7 => wordStr (block x i))
    (fun i : Fin 7 => block x i ∈ binDual (checks v))
    (fun i : Fin 7 => logicalParity (block x i)) children rest (fun i _ tail => by
      rw [ih, strictDecZ_eq]
      split_ifs <;> rfl)
  have hAll : (∀ i ∈ children, block x i ∈ binDual (checks v)) ↔
      ∀ i : Fin 7, block x i ∈ binDual (checks v) := by
    exact ⟨fun h i => h i (List.mem_ofFn.mpr ⟨i, rfl⟩), fun h i _ => h i⟩
  simp only [children, List.length_ofFn, List.map_ofFn, Function.comp_id] at hRead
  rw [wordStr_blocks, decodePrefix, strictDecZ_eq]
  by_cases h : ∀ i : Fin 7, block x i ∈ binDual (checks v)
  · have hGood := hRead.trans (if_pos (hAll.mpr h))
    by_cases hb : blockParity x ∈ binDual checkSpace
    · have hAccept : x ∈ binDual (concatCheck (checks v)) :=
        (mem_binDual_checks_next_iff v x).mpr ⟨h, hb⟩
      rw [hGood, if_pos hAccept]
      change (decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i))).bind
        (fun b => some (b, rest)) = some (logicalParity x, rest)
      rw [decodeSeven_blocks, if_pos hb]
      rfl
    · have hReject : x ∉ binDual (concatCheck (checks v)) :=
        fun hAccept => hb ((mem_binDual_checks_next_iff v x).mp hAccept).2
      rw [hGood, if_neg hReject]
      change (decodeSeven (List.ofFn fun i : Fin 7 => logicalParity (block x i))).bind
        (fun b => some (b, rest)) = none
      rw [decodeSeven_blocks, if_neg hb]
      rfl
  · have hBad := hRead.trans (if_neg (fun hall => h (hAll.mp hall)))
    have hReject : x ∉ binDual (concatCheck (checks v)) :=
      fun hAccept => h ((mem_binDual_checks_next_iff v x).mp hAccept).1
    rw [hBad, if_neg hReject]
    rfl

private theorem cast_wordStr {n n' : ℕ} (h : n = n') (x : Fin n' → ZMod 2) :
    wordStr x = wordStr (fun i : Fin n => x (Fin.cast h i)) := by
  subst n'
  rfl

private theorem cast_strictDecZ {n n' : ℕ} (h : n = n')
    (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (x : Fin n' → ZMod 2) :
    strictDecZ (h ▸ C) x = strictDecZ C (fun i => x (Fin.cast h i)) := by
  subst n'
  rfl

/-- The left-to-right decoder implements the published strict Z measurement check. -/
theorem decodePrefix_strictDecZ (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix v (wordStr x ++ rest) =
      (strictDecZ (checks v) x).map (fun b => (b, rest)) := by
  induction v generalizing rest with
  | zero => exact decodePrefix_zero x rest
  | succ v ih =>
    rw [checks, cast_strictDecZ, cast_wordStr (pow_succ' 7 v).symm x]
    exact decodePrefix_succ v ih (fun i => x (Fin.cast (pow_succ' 7 v).symm i)) rest

/-- The same decoder implements the strict X check, since both check spaces agree. -/
theorem decodePrefix_strictDecX (v : ℕ) (x : Fin (7 ^ v) → ZMod 2) (rest : Str) :
    decodePrefix v (wordStr x ++ rest) =
      (strictDecX (checks v) x).map (fun b => (b, rest)) :=
  decodePrefix_strictDecZ v x rest

private theorem readChildren_length (decode : Str → Option (Bool × Str)) (blockLength : ℕ)
    (hDecode : ∀ input bit rest, decode input = some (bit, rest) →
      rest.length + blockLength = input.length)
    (n : ℕ) (input bits rest : Str)
    (h : readChildren decode n input = some (bits, rest)) :
    rest.length + n * blockLength = input.length := by
  induction n generalizing input bits rest with
  | zero =>
    have hRest : input = rest := by simpa [readChildren] using (congrArg (Option.map Prod.snd) h)
    simp [hRest]
  | succ n ih =>
    cases hb : decode input with
    | none => simp [readChildren, hb] at h
    | some head =>
      rcases head with ⟨bit, mid⟩
      cases ht : readChildren decode n mid with
      | none => simp [readChildren, hb, ht] at h
      | some tail =>
        rcases tail with ⟨bs, suffix⟩
        have hRest : suffix = rest := by
          simpa [readChildren, hb, ht] using (congrArg (Option.map Prod.snd) h)
        have hHead := hDecode input bit mid hb
        have hTail := ih mid bs suffix ht
        rw [← hRest, Nat.succ_mul]
        omega

/-- A successful depth-`v` prefix decode consumes exactly one word of length `7^v`. -/
theorem decodePrefix_length {v : ℕ} {input : Str} {bit : Bool} {rest : Str}
    (h : decodePrefix v input = some (bit, rest)) :
    rest.length + 7 ^ v = input.length := by
  induction v generalizing input bit rest with
  | zero =>
    cases input with
    | nil => simp [decodePrefix] at h
    | cons b input =>
      have hRest : input = rest := by
        simpa [decodePrefix] using (congrArg (Option.map Prod.snd) h)
      simp [hRest]
  | succ v ih =>
    cases hc : readChildren (decodePrefix v) 7 input with
    | none => simp [decodePrefix, hc] at h
    | some child =>
      rcases child with ⟨bits, suffix⟩
      cases hd : decodeSeven bits with
      | none => simp [decodePrefix, hc, hd] at h
      | some b =>
        have hRest : suffix = rest := by
          simpa [decodePrefix, hc, hd] using (congrArg (Option.map Prod.snd) h)
        rw [← hRest, pow_succ']
        exact readChildren_length (decodePrefix v) (7 ^ v) (fun _ _ _ => ih) 7 input bits suffix hc

end QSampVerif.Steane

-- From Definitions/QSampVerif_SteaneDecoderRuntime.lean

/-!
# Polynomial-time strict Steane decoder

The stack machine evaluates the concatenation tree from left to right. Each
frame stores the child position and the parity bits already received. The
same machine implements both measurements because their check spaces agree.
The runtime proof includes malformed inputs, as required by `PolyTimeComputable`.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms.Complexity

namespace DecoderRuntime

open StateTransition Turing Turing.TM2

private abbrev Frame := Fin 7 × (Fin 7 → Bool)

private def emptyFrame : Frame := (0, fun _ => false)

private def writeFrame (frame : Frame) (bit : Bool) : Fin 7 → Bool :=
  Function.update frame.2 frame.1 bit

private def nextFrame (frame : Frame) (bit : Bool) : Frame :=
  (frame.1 + 1, writeFrame frame bit)

private def finishFrame (frame : Frame) (bit : Bool) : Option Bool :=
  decodeSeven (List.ofFn (writeFrame frame bit))

private inductive Stack where
  | input | word | depth | frames | scratch | output
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .word, .depth, .frames, .scratch, .output}
  complete stack := by cases stack <;> decide

private abbrev alphabet : Stack → Type
  | .frames => Frame
  | _ => Bool

private inductive Label where
  | scanDepth | scanWord | clearInput | reverseWord
  | descend | returnBit | clearWord | clearDepth | clearFrames | halt
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.scanDepth, .scanWord, .clearInput, .reverseWord, .descend, .returnBit,
    .clearWord, .clearDepth, .clearFrames, .halt}
  complete label := by cases label <;> decide

private abbrev State := Option Bool × Option Frame
private abbrev Stacks := (stack : Stack) → List (alphabet stack)
private abbrev Stmt := TM2.Stmt alphabet Label State

private def goto (label : Label) (bit : Option Bool := none) : Stmt :=
  .load (fun _ => (bit, none)) (.goto fun _ => label)

private def failure : Stmt :=
  .push .output (fun _ => false) (goto .clearWord)

private def onReturn : Stmt :=
  .pop .frames (fun s frame => (s.1, frame)) <|
    .branch (fun s => s.2.isSome)
      (.branch (fun s => (s.2.getD emptyFrame).1 == 6)
        (.load (fun s => (finishFrame (s.2.getD emptyFrame) (s.1.getD false), none))
          (.branch (fun s => s.1.isSome)
            (.push .depth (fun _ => true) (.goto fun _ => .returnBit))
            failure))
        (.push .frames (fun s => nextFrame (s.2.getD emptyFrame) (s.1.getD false))
          (goto .descend)))
      (.push .output (fun s => s.1.getD false)
        (.push .output (fun _ => true) (goto .clearWord)))

private def drain (stack : Stack) (again next : Label) : Stmt :=
  .pop stack (fun _ seen => (some seen.isSome, none)) <|
    .branch (fun s => s.1.getD false) (goto again) (goto next)

private def scanField (target : Stack) (token : Bool → alphabet target)
    (again next : Label) : Stmt :=
  .pop .input (fun _ bit => (bit, none)) <|
    .branch (fun s => s.1 == some true)
      (.pop .input (fun _ bit => (bit, none)) <|
        .branch (fun s => s.1.isSome) (.push target (fun s => token (s.1.getD false)) (goto again))
          (goto next))
      (goto next)

private def reverseWord : Stmt :=
  .pop .scratch (fun _ bit => (bit, none)) <|
    .branch (fun s => s.1.isSome)
      (.push .word (fun s => s.1.getD false) (goto .reverseWord))
      (goto .descend)

private def program : Label → Stmt
  | .scanDepth => scanField .depth (fun _ => true) .scanDepth .scanWord
  | .scanWord => scanField .scratch id .scanWord .clearInput
  | .clearInput => drain .input .clearInput .reverseWord
  | .reverseWord => reverseWord
  | .descend =>
    .pop .depth (fun _ bit => (bit, none)) <|
      .branch (fun s => s.1.isSome)
        (.push .frames (fun _ => emptyFrame) (goto .descend))
        (.pop .word (fun _ bit => (bit, none)) <|
          .branch (fun s => s.1.isSome) (.goto fun _ => .returnBit) failure)
  | .returnBit => onReturn
  | .clearWord => drain .word .clearWord .clearDepth
  | .clearDepth => drain .depth .clearDepth .clearFrames
  | .clearFrames => drain .frames .clearFrames .halt
  | .halt => .load (fun _ => (none, none)) .halt

private def machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .scanDepth
  σ := State
  initialState := (none, none)
  m := program

private abbrev Cfg := machine.Cfg

private def stackData (depth : Str) (frames : List Frame) (word output : Str) : Stacks
  | .word => word
  | .depth => depth
  | .frames => frames
  | .output => output
  | _ => []

private def config (label : Label) (bit : Option Bool) (depth : Str)
    (frames : List Frame) (word : Str) (output : Str := []) : Cfg :=
  ⟨some label, (bit, none), stackData depth frames word output⟩

private theorem set_word (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .word next = stackData depth frames next out := by
  funext k
  cases k <;> rfl

private theorem set_depth (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .depth next = stackData next frames word out := by
  funext k
  cases k <;> rfl

private theorem set_frames (depth : Str) (frames : List Frame) (word out : Str) (next : List Frame) :
    Function.update (stackData depth frames word out) .frames next = stackData depth next word out := by
  funext k
  cases k <;> rfl

private theorem set_output (depth : Str) (frames : List Frame) (word out next : Str) :
    Function.update (stackData depth frames word out) .output next = stackData depth frames word next := by
  funext k
  cases k <;> rfl

private theorem descend_more (depth : Str) (frames : List Frame) (word : Str) :
    machine.step (config .descend none (true :: depth) frames word) =
      some (config .descend none depth (emptyFrame :: frames) word) := by
  change some (stepAux (program .descend) (none, none) (stackData (true :: depth) frames word [])) = _
  simp [program, stackData, set_depth, set_frames, goto, config]
  rfl

private theorem descend_leaf (frames : List Frame) (bit : Bool) (word : Str) :
    machine.step (config .descend none [] frames (bit :: word)) =
      some (config .returnBit (some bit) [] frames word) := by
  change some (stepAux (program .descend) (none, none) (stackData [] frames (bit :: word) [])) = _
  simp [program, stackData, set_word, set_depth, config]
  rfl

private theorem return_child (depth : Str) (frame : Frame) (frames : List Frame)
    (bit : Bool) (word : Str) (hFrame : frame.1 ≠ 6) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .descend none depth (nextFrame frame bit :: frames) word) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  have hMore : (frame.1 == 6) = false := by simp [hFrame]
  simp [program, onReturn, stackData, set_frames, goto, config, hMore]
  rfl

private theorem return_checked (depth : Str) (frame : Frame) (frames : List Frame)
    (bit parentBit : Bool) (word : Str) (hFrame : frame.1 = 6)
    (hCheck : finishFrame frame bit = some parentBit) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .returnBit (some parentBit) (true :: depth) frames word) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  simp [program, onReturn, stackData, set_frames, set_depth, config, hFrame, hCheck]
  rfl

private theorem return_rejected (depth : Str) (frame : Frame) (frames : List Frame)
    (bit : Bool) (word : Str) (hFrame : frame.1 = 6)
    (hCheck : finishFrame frame bit = none) :
    machine.step (config .returnBit (some bit) depth (frame :: frames) word) =
      some (config .clearWord none depth frames word [false]) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth (frame :: frames) word [])) = _
  simp [program, onReturn, stackData, set_frames, set_output, config, hFrame, hCheck, failure, goto]
  rfl

private theorem return_root (depth : Str) (bit : Bool) (word : Str) :
    machine.step (config .returnBit (some bit) depth [] word) =
      some (config .clearWord none depth [] word [true, bit]) := by
  change some (stepAux (program .returnBit) (some bit, none) (stackData depth [] word [])) = _
  simp [program, onReturn, stackData, set_frames, set_output, config, goto]
  rfl

private def frameOf (bits : Str) (h : bits.length < 7) : Frame :=
  (⟨bits.length, h⟩, fun i => bits.getD i.val false)

private theorem writeFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool) :
    writeFrame (frameOf bits h) bit = fun i => (bits ++ [bit]).getD i.val false := by
  funext i
  change Function.update (fun j : Fin 7 => bits.getD j.val false)
    (⟨bits.length, h⟩ : Fin 7) bit i = _
  by_cases hi : i.val < bits.length
  · have hNe : i ≠ (⟨bits.length, h⟩ : Fin 7) := by
      intro hEq
      exact (Nat.ne_of_lt hi) (Fin.ext_iff.mp hEq)
    rw [Function.update_of_ne hNe]
    exact (List.getD_append bits [bit] false i.val hi).symm
  · have hLarge : bits.length ≤ i.val := by omega
    rw [List.getD_append_right bits [bit] false i.val hLarge]
    by_cases hEq : i.val = bits.length
    · have hk : i = (⟨bits.length, h⟩ : Fin 7) := Fin.ext hEq
      rw [hk, Function.update_self]
      simp
    · rw [Function.update_of_ne (fun h => hEq (Fin.ext_iff.mp h)),
        List.getD_eq_default _ _ (by omega)]
      exact (List.getD_eq_default _ _ (by simp; omega)).symm

private theorem nextFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool)
    (hNext : (bits ++ [bit]).length < 7) :
    nextFrame (frameOf bits h) bit = frameOf (bits ++ [bit]) hNext := by
  apply Prod.ext
  · apply Fin.ext
    change (bits.length + 1) % 7 = (bits ++ [bit]).length
    simp only [List.length_append, List.length_cons, List.length_nil]
    exact Nat.mod_eq_of_lt (by simpa using hNext)
  · exact writeFrame_frameOf bits h bit

private theorem finishFrame_frameOf (bits : Str) (h : bits.length < 7) (bit : Bool)
    (hLength : (bits ++ [bit]).length = 7) :
    finishFrame (frameOf bits h) bit = decodeSeven (bits ++ [bit]) := by
  unfold finishFrame
  rw [writeFrame_frameOf]
  congr 1
  apply List.ext_getElem
  · simp [hLength]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]

private abbrev Execution (start finish : Cfg) (time : ℕ) :=
  EvalsToInTime machine.step start (some finish) time

private def oneStep {a b : Cfg} (h : machine.step a = some b) : Execution a b 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

private def thenRun {a b c : Cfg} {m n : ℕ}
    (first : Execution a b m) (second : Execution b c n) : Execution a c (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

private def weaken {a b : Cfg} {m n : ℕ} (execution : Execution a b m) (h : m ≤ n) :
    Execution a b n :=
  ⟨execution.toEvalsTo, execution.steps_le_m.trans h⟩

private def executeChildrenSuccess (decode : Str → Option (Bool × Str)) (depth : Str)
    (budget : ℕ)
    (hChild : ∀ (frames : List Frame) (input : Str) (bit : Bool) (rest : Str),
      decode input = some (bit, rest) →
      Execution (config .descend none depth frames input)
        (config .returnBit (some bit) depth frames rest) budget)
    (frames : List Frame) (count : ℕ) (prior input bits rest : Str)
    (hPrior : prior.length < 7) (hCount : prior.length + count = 7)
    (hRead : readChildren decode count input = some (bits, rest))
    (parentBit : Bool) (hCheck : decodeSeven (prior ++ bits) = some parentBit) :
    Execution (config .descend none depth (frameOf prior hPrior :: frames) input)
      (config .returnBit (some parentBit) (true :: depth) frames rest) (count * (budget + 1)) := by
  induction count generalizing prior input bits rest with
  | zero => omega
  | succ count ih =>
    cases hb : decode input with
    | none => simp [readChildren, hb] at hRead
    | some result =>
      rcases result with ⟨bit, mid⟩
      cases ht : readChildren decode count mid with
      | none => simp [readChildren, hb, ht] at hRead
      | some children =>
        rcases children with ⟨bits', rest'⟩
        have hOut : bit :: bits' = bits ∧ rest' = rest := by
          simpa [readChildren, hb, ht] using hRead
        rcases hOut with ⟨rfl, rfl⟩
        have hExec := hChild (frameOf prior hPrior :: frames) input bit mid hb
        cases count with
        | zero =>
          have hTail : bits' = [] ∧ rest' = mid := by simpa [readChildren] using ht.symm
          rcases hTail with ⟨hBits, hRest⟩
          subst bits'
          subst rest'
          have hFrame : (frameOf prior hPrior).1 = 6 := by
            apply Fin.ext
            change prior.length = 6
            omega
          have hFinal : finishFrame (frameOf prior hPrior) bit = some parentBit := by
            rw [finishFrame_frameOf prior hPrior bit (by simp; omega)]
            exact hCheck
          have hReturn := oneStep (return_checked depth _ frames bit parentBit mid hFrame hFinal)
          simpa only [Nat.zero_add, Nat.one_mul] using thenRun hExec hReturn
        | succ count =>
          have hFrame : (frameOf prior hPrior).1 ≠ 6 := by
            intro h
            have hi := Fin.ext_iff.mp h
            change prior.length = 6 at hi
            omega
          have hContinue := oneStep (return_child depth _ frames bit mid hFrame)
          have hNew : (prior ++ [bit]).length < 7 := by simp; omega
          rw [nextFrame_frameOf prior hPrior bit hNew] at hContinue
          have hExecRest := ih (prior ++ [bit]) mid bits' rest' hNew
            (by simp; omega) ht (by simpa [List.append_assoc] using hCheck)
          have hBoth := thenRun (thenRun hExec hContinue) hExecRest
          rw [Nat.succ_mul, Nat.add_comm]
          exact hBoth

private def executeSuccess (v : ℕ) (frames : List Frame) (input : Str) (bit : Bool)
    (rest : Str) (hDecode : decodePrefix v input = some (bit, rest)) :
    Execution (config .descend none (List.replicate v true) frames input)
      (config .returnBit (some bit) (List.replicate v true) frames rest) (3 * 7 ^ v - 2) := by
  induction v generalizing frames input bit rest with
  | zero =>
    cases input with
    | nil => simp [decodePrefix] at hDecode
    | cons bit' rest' =>
      have hOut : bit' = bit ∧ rest' = rest := by simpa [decodePrefix] using hDecode
      rcases hOut with ⟨rfl, rfl⟩
      exact oneStep (descend_leaf frames bit' rest')
  | succ v ih =>
    cases hc : readChildren (decodePrefix v) 7 input with
    | none => simp [decodePrefix, hc] at hDecode
    | some children =>
      rcases children with ⟨bits, tail⟩
      cases hb : decodeSeven bits with
      | none => simp [decodePrefix, hc, hb] at hDecode
      | some result =>
        have hOut : result = bit ∧ tail = rest := by simpa [decodePrefix, hc, hb] using hDecode
        rcases hOut with ⟨rfl, rfl⟩
        have hCall := oneStep (descend_more (List.replicate v true) frames input)
        have hChildren := executeChildrenSuccess (decodePrefix v) (List.replicate v true)
          (3 * 7 ^ v - 2) ih frames 7 [] input bits tail (by decide) (by decide) hc result
          (by simpa using hb)
        have h := thenRun hCall hChildren
        change Execution _ _ (3 * 7 ^ (v + 1) - 2)
        apply weaken h
        rw [pow_succ']
        have hPos : 0 < 7 ^ v := by positivity
        omega

private theorem descend_empty (frames : List Frame) :
    machine.step (config .descend none [] frames []) =
      some (config .clearWord none [] frames [] [false]) := by
  change some (stepAux (program .descend) (none, none) (stackData [] frames [] [])) = _
  simp [program, stackData, set_word, set_depth, set_output, failure, goto, config]
  rfl

private def cleanConfig (label : Label) (data : Stacks) : Cfg :=
  ⟨some label, (none, none), data⟩

private theorem drain_empty_step (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (hData : S stack = []) :
    machine.step (cleanConfig again S) =
      some (cleanConfig next (Function.update S stack [])) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  simp [drain, hData, goto, cleanConfig]
  rfl

private theorem drain_cons_step (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (head : alphabet stack) (tail : List (alphabet stack))
    (hData : S stack = head :: tail) :
    machine.step (cleanConfig again S) =
      some (cleanConfig again (Function.update S stack tail)) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  simp [drain, hData, goto, cleanConfig]
  rfl

private def executeDrain (stack : Stack) (again next : Label)
    (hProgram : program again = drain stack again next) (S : Stacks)
    (data : List (alphabet stack)) (hData : S stack = data) :
    Execution (cleanConfig again S) (cleanConfig next (Function.update S stack []))
      (data.length + 1) := by
  induction data generalizing S with
  | nil => exact oneStep (drain_empty_step stack again next hProgram S hData)
  | cons head tail ih =>
    have hStep := oneStep (drain_cons_step stack again next hProgram S head tail hData)
    have hRest := ih (Function.update S stack tail) (Function.update_self _ _ _)
    simpa only [Function.update_idem, List.length_cons, Nat.add_comm 1] using thenRun hStep hRest

private theorem halt_clean (output : Str) :
    machine.step (config .halt none [] [] [] output) = some (haltList machine output) := by
  change some (⟨none, (none, none), stackData [] [] [] output⟩ : Cfg) = _
  congr 1
  have hStack : stackData [] [] [] output = (haltList machine output).stk := by
    funext stack
    cases stack <;> rfl
  rw [hStack]
  rfl

private def executeCleanup (depth : Str) (frames : List Frame) (word output : Str) :
    Execution (config .clearWord none depth frames word output) (haltList machine output)
      (word.length + depth.length + frames.length + 4) := by
  have hWord := executeDrain .word .clearWord .clearDepth rfl
    (stackData depth frames word output) word rfl
  have hDepth := executeDrain .depth .clearDepth .clearFrames rfl
    (stackData depth frames [] output) depth rfl
  have hFrames := executeDrain .frames .clearFrames .halt rfl
    (stackData [] frames [] output) frames rfl
  rw [set_word] at hWord
  rw [set_depth] at hDepth
  rw [set_frames] at hFrames
  have h := thenRun (thenRun (thenRun hWord hDepth) hFrames) (oneStep (halt_clean output))
  have hTime : word.length + 1 + (depth.length + 1) + (frames.length + 1) + 1 =
      word.length + depth.length + frames.length + 4 := by omega
  rw [hTime] at h
  exact h

-- A rejected subtree can terminate with part of its input unconsumed.
private def rejectTime (depth : ℕ) (frames : List Frame) (word : Str) : ℕ :=
  8 * (depth + frames.length + 1) * (word.length + 1) + 2 * depth

private theorem rejectTime_afterSuccess (v : ℕ) (frames : List Frame) (before after : Frame)
    (word rest : Str) (hSize : rest.length + 7 ^ v = word.length) :
    (3 * 7 ^ v - 2) + 1 + rejectTime v (after :: frames) rest ≤
      rejectTime v (before :: frames) word := by
  let coeff := 8 * (v + (frames.length + 1) + 1)
  change (3 * 7 ^ v - 2) + 1 + (coeff * (rest.length + 1) + 2 * v) ≤
    coeff * (word.length + 1) + 2 * v
  rw [← hSize, show rest.length + 7 ^ v + 1 = (rest.length + 1) + 7 ^ v by omega,
    Nat.mul_add coeff (rest.length + 1) (7 ^ v)]
  have hCoeff : 3 ≤ coeff := by dsimp [coeff]; omega
  have hProd := Nat.mul_le_mul_right (7 ^ v) hCoeff
  have hPos : 0 < 7 ^ v := by positivity
  omega

private theorem rejectTime_cleanup (v : ℕ) (frames : List Frame) (before : Frame)
    (word rest : Str) (hSize : rest.length + 7 ^ v = word.length) :
    (3 * 7 ^ v - 2) + 1 + (rest.length + v + frames.length + 4) ≤
      rejectTime v (before :: frames) word := by
  let coeff := 8 * (v + (frames.length + 1) + 1)
  change (3 * 7 ^ v - 2) + 1 + (rest.length + v + frames.length + 4) ≤
    coeff * (word.length + 1) + 2 * v
  rw [← hSize, Nat.mul_add coeff _ 1, Nat.mul_add coeff _ (7 ^ v), Nat.mul_one]
  have hCoeff : 3 ≤ coeff := by dsimp [coeff]; omega
  have hRest := Nat.mul_le_mul_right rest.length (show 1 ≤ coeff by omega)
  have hProd := Nat.mul_le_mul_right (7 ^ v) hCoeff
  rw [one_mul] at hRest
  dsimp [coeff] at *
  omega

private def executeChildrenReject (v : ℕ)
    (hChild : ∀ (frames : List Frame) (input : Str), decodePrefix v input = none →
      Execution (config .descend none (List.replicate v true) frames input)
        (haltList machine [false]) (rejectTime v frames input))
    (frames : List Frame) (count : ℕ) (prior input : Str)
    (hPrior : prior.length < 7) (hCount : prior.length + count = 7)
    (hReject : ((readChildren (decodePrefix v) count input).bind
      fun p => decodeSeven (prior ++ p.1)) = none) :
    Execution (config .descend none (List.replicate v true) (frameOf prior hPrior :: frames) input)
      (haltList machine [false]) (rejectTime v (frameOf prior hPrior :: frames) input) := by
  induction count generalizing prior input with
  | zero => omega
  | succ count ih =>
    cases hb : decodePrefix v input with
    | none => exact hChild (frameOf prior hPrior :: frames) input hb
    | some result =>
      rcases result with ⟨bit, mid⟩
      have hSize := decodePrefix_length hb
      have hExec := executeSuccess v (frameOf prior hPrior :: frames) input bit mid hb
      have hAfter : ((readChildren (decodePrefix v) count mid).bind
          fun p => decodeSeven ((prior ++ [bit]) ++ p.1)) = none := by
        cases hc : readChildren (decodePrefix v) count mid with
        | none => rfl
        | some children =>
          rcases children with ⟨bits, rest⟩
          simpa [readChildren, hb, hc, List.append_assoc] using hReject
      cases count with
      | zero =>
        have hFrame : (frameOf prior hPrior).1 = 6 := by
          apply Fin.ext
          change prior.length = 6
          omega
        have hFinal : finishFrame (frameOf prior hPrior) bit = none := by
          rw [finishFrame_frameOf prior hPrior bit (by simp; omega)]
          simpa [readChildren] using hAfter
        have hReturn := oneStep (return_rejected (List.replicate v true) _ frames bit mid hFrame hFinal)
        have hClean := executeCleanup (List.replicate v true) frames mid [false]
        have hBoth := thenRun (thenRun hExec hReturn) hClean
        apply weaken hBoth
        rw [List.length_replicate]
        exact rejectTime_cleanup v frames _ input mid hSize
      | succ count =>
        have hFrame : (frameOf prior hPrior).1 ≠ 6 := by
          intro h
          have hi := Fin.ext_iff.mp h
          change prior.length = 6 at hi
          omega
        have hContinue := oneStep (return_child (List.replicate v true) _ frames bit mid hFrame)
        have hNew : (prior ++ [bit]).length < 7 := by simp; omega
        rw [nextFrame_frameOf prior hPrior bit hNew] at hContinue
        have hRest := ih (prior ++ [bit]) mid hNew (by simp; omega) hAfter
        exact weaken (thenRun (thenRun hExec hContinue) hRest)
          (rejectTime_afterSuccess v frames _ _ input mid hSize)

private def executeReject (v : ℕ) (frames : List Frame) (word : Str)
    (hReject : decodePrefix v word = none) :
    Execution (config .descend none (List.replicate v true) frames word)
      (haltList machine [false]) (rejectTime v frames word) := by
  induction v generalizing frames word with
  | zero =>
    cases word with
    | nil =>
      have hStart := oneStep (descend_empty frames)
      have hClear := executeCleanup [] frames [] [false]
      apply weaken (thenRun hStart hClear)
      simp [rejectTime]
      omega
    | cons bit tail => simp [decodePrefix] at hReject
  | succ v ih =>
    have hStart := oneStep (descend_more (List.replicate v true) frames word)
    have hChildrenReject : ((readChildren (decodePrefix v) 7 word).bind
        fun p => decodeSeven (([] : Str) ++ p.1)) = none := by
      cases hRead : readChildren (decodePrefix v) 7 word with
      | none => rfl
      | some result =>
        rcases result with ⟨bits, tail⟩
        cases hCheck : decodeSeven bits with
        | none => exact hCheck
        | some bit => simp [decodePrefix, hRead, hCheck] at hReject
    have hEnd := executeChildrenReject v ih frames 7 [] word (by decide) (by decide) hChildrenReject
    apply weaken (thenRun hStart hEnd)
    simp only [rejectTime, List.length_cons]
    rw [show v + (frames.length + 1) + 1 = (v + 1) + frames.length + 1 by omega]
    omega

-- Read the machine'/s self-delimited depth and word fields.
private def splitField : Str → Str × Str
  | true :: bit :: remainder =>
      let (bits, next) := splitField remainder
      (bit :: bits, next)
  | false :: remainder => ([], remainder)
  | _ => ([], [])

private theorem splitField_selfDelim (bits rest : Str) :
    splitField (selfDelim bits ++ rest) = (bits, rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    change splitField (true :: bit :: (selfDelim bits ++ rest)) = _
    simp [splitField, ih]

private theorem splitField_length (input : Str) :
    (splitField input).1.length + (splitField input).2.length ≤ input.length := by
  fun_induction splitField <;> (simp_all <;> omega)

private def scanNext (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (S : Stacks) : Str → Cfg
  | true :: bit :: rest =>
    cleanConfig again (Function.update (Function.update S .input rest) target
      (token bit :: S target))
  | false :: rest => cleanConfig next (Function.update S .input rest)
  | _ => cleanConfig next (Function.update S .input [])

private theorem scan_step (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (hProgram : program again = scanField target token again next) (hTarget : target ≠ .input)
    (S : Stacks) (input : Str) (hInput : S .input = input) :
    machine.step (cleanConfig again S) = some (scanNext target token again next S input) := by
  change some (stepAux (program again) (none, none) S) = _
  rw [hProgram]
  cases input with
  | nil =>
    simp [scanField, scanNext, hInput, goto, cleanConfig]
    rfl
  | cons b tail =>
    cases b with
    | false =>
      simp [scanField, scanNext, hInput, goto, cleanConfig]
      rfl
    | true =>
      cases tail with
      | nil =>
        simp [scanField, scanNext, hInput, goto, cleanConfig, Function.update_idem]
        rfl
      | cons b rest =>
        simp [scanField, scanNext, hInput, goto, cleanConfig, Function.update_idem,
          Function.update_of_ne hTarget]
        rfl

private def scanExecution (target : Stack) (token : Bool → alphabet target) (again next : Label)
    (hProgram : program again = scanField target token again next) (hTarget : target ≠ .input)
    (S : Stacks) (input : Str) (hInput : S .input = input) :
    Execution (cleanConfig again S) (cleanConfig next
      (Function.update (Function.update S .input (splitField input).2) target
        (((splitField input).1.map token).reverse ++ S target)))
      ((splitField input).1.length + 1) := by
  have hStep := scan_step target token again next hProgram hTarget S input hInput
  cases input with
  | nil =>
    apply oneStep
    rw [hStep]
    change some (cleanConfig next (Function.update S .input [])) = _
    have hUpdate : Function.update (Function.update S .input []) target (S target) =
        Function.update S .input [] :=
      Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget [] S).symm
    exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
  | cons marker tail =>
    cases marker with
    | false =>
      apply oneStep
      rw [hStep]
      change some (cleanConfig next (Function.update S .input tail)) = _
      have hUpdate : Function.update (Function.update S .input tail) target (S target) =
          Function.update S .input tail :=
        Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget tail S).symm
      exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
    | true =>
      cases tail with
      | nil =>
        apply oneStep
        rw [hStep]
        change some (cleanConfig next (Function.update S .input [])) = _
        have hUpdate : Function.update (Function.update S .input []) target (S target) =
            Function.update S .input [] :=
          Function.update_eq_self_iff.mpr (Function.update_of_ne hTarget [] S).symm
        exact congrArg (fun data => some (cleanConfig next data)) hUpdate.symm
      | cons bit rest =>
        let S' := Function.update (Function.update S .input rest) target (token bit :: S target)
        have hS' : S' .input = rest := by simp [S', Function.update_of_ne (Ne.symm hTarget)]
        have hStep' : machine.step (cleanConfig again S) = some (cleanConfig again S') := hStep
        have hRest := scanExecution target token again next hProgram hTarget S' rest hS'
        have hBoth := thenRun (oneStep hStep') hRest
        have hStacks : Function.update (Function.update S' .input (splitField rest).2) target
            (((splitField rest).1.map token).reverse ++ S' target) =
            Function.update (Function.update S .input (splitField (true :: bit :: rest)).2) target
              (((splitField (true :: bit :: rest)).1.map token).reverse ++ S target) := by
          simp [S', splitField, Function.update_comm hTarget, Function.update_idem, List.append_assoc]
        rw [hStacks] at hBoth
        simpa only [splitField, List.length_cons, Nat.add_comm 1] using hBoth
termination_by input.length
decreasing_by simp_all

private theorem reverser_step (S : Stacks) :
    machine.step (cleanConfig .reverseWord S) =
      some (match S .scratch with
      | [] => cleanConfig .descend S
      | head :: tail => cleanConfig .reverseWord
          (Function.update (Function.update S .scratch tail) .word (head :: S .word))) := by
  change some (stepAux (program .reverseWord) (none, none) S) = _
  cases hs : S .scratch with
  | nil =>
    have hClear : Function.update S .scratch [] = S := by rw [← hs, Function.update_eq_self]
    simp [program, reverseWord, hs, hClear, goto, cleanConfig]
    rfl
  | cons head tail =>
    simp [program, reverseWord, hs, goto, cleanConfig]
    rfl

private def reverseExecution (S : Stacks) (input : Str) (hInput : S .scratch = input) :
    Execution (cleanConfig .reverseWord S) (cleanConfig .descend
      (Function.update (Function.update S .scratch []) .word (input.reverse ++ S .word)))
      (input.length + 1) := by
  induction input generalizing S with
  | nil =>
    apply oneStep
    rw [reverser_step, hInput]
    have hClear : Function.update S .scratch [] = S := by rw [← hInput, Function.update_eq_self]
    simp [hClear, Function.update_eq_self]
  | cons head tail ih =>
    let S' := Function.update (Function.update S .scratch tail) .word (head :: S .word)
    have hStep : machine.step (cleanConfig .reverseWord S) = some (cleanConfig .reverseWord S') := by
      rw [reverser_step, hInput]
    have hRest := ih S' (by simp [S'])
    have hBoth := thenRun (oneStep hStep) hRest
    have hStacks : Function.update (Function.update S' .scratch []) .word
        (tail.reverse ++ S' .word) =
        Function.update (Function.update S .scratch []) .word
          ((head :: tail).reverse ++ S .word) := by
      simp [S', Function.update_comm (show Stack.word ≠ .scratch by decide),
        Function.update_idem, List.append_assoc]
    rw [hStacks] at hBoth
    simpa only [List.length_cons, Nat.add_comm 1] using hBoth

private def parse (input : Str) : Str × Str × Str :=
  let (depth, next) := splitField input
  let (word, rest) := splitField next
  (depth, word, rest)

private theorem parse_length (input : Str) :
    (parse input).1.length + (parse input).2.1.length + (parse input).2.2.length ≤ input.length := by
  rcases hDepth : splitField input with ⟨depth, next⟩
  rcases hWord : splitField next with ⟨word, rest⟩
  have h₁ := splitField_length input
  have h₂ := splitField_length next
  rw [hDepth] at h₁
  rw [hWord] at h₂
  change depth.length + next.length ≤ input.length at h₁
  change word.length + rest.length ≤ next.length at h₂
  simp only [parse, hDepth, hWord]
  omega

private theorem parse_encoded (depth word : Str) :
    parse (tup [depth, word]) = (depth, word, []) := by
  change parse (selfDelim depth ++ (selfDelim word ++ [])) = _
  simp only [parse, splitField_selfDelim]

private def initialData (input : Str) : Stacks
  | .input => input
  | _ => []

private theorem initList_config (input : Str) :
    initList machine input = cleanConfig .scanDepth (initialData input) := by
  change cleanConfig .scanDepth (initList machine input).stk = _
  congr 1
  funext stack
  cases stack <;> rfl

private def parseExecution (input : Str) :
    let (depth, word, rest) := parse input
    Execution (initList machine input)
      (config .descend none (List.replicate depth.length true) [] word)
      (depth.length + 1 + (word.length + 1) + (rest.length + 1) + (word.length + 1)) := by
  rcases hDepth : splitField input with ⟨depth, next⟩
  rcases hWord : splitField next with ⟨word, rest⟩
  simp only [parse, hDepth, hWord]
  let S₀ := initialData input
  let S₁ := Function.update (Function.update S₀ .input next) .depth
    (List.replicate depth.length true)
  let S₂ := Function.update (Function.update S₁ .input rest) .scratch word.reverse
  let S₃ := Function.update S₂ .input []
  have h₁ := scanExecution .depth (fun _ => true) .scanDepth .scanWord rfl (by decide)
    S₀ input rfl
  have h₂ := scanExecution .scratch id .scanWord .clearInput rfl (by decide)
    S₁ next (by simp [S₁])
  rw [hDepth] at h₁
  rw [hWord] at h₂
  have hEq₁ :
      Function.update (Function.update S₀ .input next) .depth
        ((depth.map (fun _ => true)).reverse ++ S₀ .depth) = S₁ := by
    simp [S₁, S₀, initialData]
  have hEq₂ :
      Function.update (Function.update S₁ .input rest) .scratch
        ((word.map id).reverse ++ S₁ .scratch) = S₂ := by
    simp [S₂, S₁, S₀, initialData]
  rw [hEq₁] at h₁
  rw [hEq₂] at h₂
  have h₃ := executeDrain .input .clearInput .reverseWord rfl S₂ rest (by simp [S₂])
  have h₄ := reverseExecution S₃ word.reverse (by simp [S₃, S₂])
  have hBoth := thenRun (thenRun (thenRun h₁ h₂) h₃) h₄
  have hData : Function.update (Function.update S₃ .scratch []) .word
      (word.reverse.reverse ++ S₃ .word) = stackData (List.replicate depth.length true) [] word [] := by
    funext stack
    cases stack <;> simp [S₃, S₂, S₁, S₀, initialData, stackData]
  rw [initList_config]
  rw [hData, List.length_reverse] at hBoth
  exact hBoth

private def compile (input : Str) : Str :=
  let (depth, word, _) := parse input
  encOptBool ((decodePrefix depth.length word).map Prod.fst)

private def compileExecution (input : Str) :
    TM2OutputsInTime machine input (some (compile input)) (20 * (input.length + 1) ^ 2) := by
  rcases hp : parse input with ⟨depth, word, rest⟩
  have hParse := parseExecution input
  rw [hp] at hParse
  have hLen := parse_length input
  rw [hp] at hLen
  change depth.length + word.length + rest.length ≤ input.length at hLen
  let n := depth.length
  have hn : n ≤ input.length := by dsimp [n]; omega
  have hw : word.length ≤ input.length := by omega
  have hSquare : input.length + 1 ≤ (input.length + 1) ^ 2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (input.length + 1) (Nat.le_add_left 1 input.length)
  cases hd : decodePrefix n word with
  | none =>
    have hOutput : compile input = [false] := by simp [compile, hp, encOptBool, ← show n = depth.length from rfl, hd]
    rw [hOutput]
    have hEnd := executeReject n [] word hd
    have hBoth := thenRun hParse hEnd
    have hProd : 8 * (n + 1) * (word.length + 1) ≤ 8 * (input.length + 1) ^ 2 := by
      rw [pow_two, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    refine ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans ?_⟩
    simp only [rejectTime, List.length_nil, Nat.add_zero]
    omega
  | some result =>
    rcases result with ⟨bit, tail⟩
    have hOutput : compile input = [true, bit] := by
      simp [compile, hp, encOptBool, ← show n = depth.length from rfl, hd]
    rw [hOutput]
    have hEval := executeSuccess n [] word bit tail hd
    have hFinish := oneStep (return_root (List.replicate n true) bit tail)
    have hClear := executeCleanup (List.replicate n true) [] tail [true, bit]
    have hBoth := thenRun (thenRun (thenRun hParse hEval) hFinish) hClear
    have hConsumed := decodePrefix_length hd
    refine ⟨hBoth.toEvalsTo, hBoth.steps_le_m.trans ?_⟩
    simp only [List.length_replicate, List.length_nil, Nat.add_zero]
    omega

private noncomputable def computation : TM2ComputableInPolyTime (id : Str → Str) id compile where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 20 * (Polynomial.X + 1) ^ 2
  outputsFun input := by
    let Runs (i o : Str) (time : ℕ) := TM2OutputsInTime machine i (some o) time
    change Runs (input.map id) ((compile input).map id)
      ((Polynomial.C 20 * (Polynomial.X + 1) ^ 2).eval input.length)
    rw [List.map_id, List.map_id, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact compileExecution input

private theorem compile_target (v : ℕ) (word : Fin (7 ^ v) → ZMod 2) :
    compile (tup [unary v, wordStr word]) = encOptBool (strictDecZ (checks v) word) := by
  have h := decodePrefix_strictDecZ v word []
  rw [List.append_nil] at h
  cases caseResult : strictDecZ (checks v) word <;>
    simp [compile, parse_encoded, unary, h, caseResult]

end DecoderRuntime

/-- The common strict Steane X and Z decoder has a polynomial-time implementation in the
published string machine model. -/
theorem strictDecoder_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (v : ℕ) (word : Fin (7 ^ v) → ZMod 2),
        f (tup [unary v, wordStr word]) = encOptBool (strictDecZ (checks v) word) ∧
        f (tup [unary v, wordStr word]) = encOptBool (strictDecX (checks v) word) :=
  ⟨DecoderRuntime.compile, ⟨DecoderRuntime.computation⟩, fun v word =>
    ⟨DecoderRuntime.compile_target v word, DecoderRuntime.compile_target v word⟩⟩
end QSampVerif.Steane

-- From Definitions/QSampVerif_UnaryTM2.lean

/-!
# Boolean stack loops

A sweep consumes one source stack, applies a fixed finite list of writes
at each symbol, and then runs its continuation. Its runtime counts one
transition for each symbol and one for the empty stack.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.UnaryTM2

open StateTransition Turing Turing.TM2

universe u v w

variable {K : Type u} {Λ : Type v}

abbrev Stacks (K : Type u) := K → List Bool
abbrev Stmt (K : Type u) (Λ : Type v) := TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)
abbrev Cfg (K : Type u) (Λ : Type v) := TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

/-- A configuration at the entry to a stack loop has an empty local register. -/
def cfg (label : Λ) (data : Stacks K) : Cfg K Λ :=
  ⟨some label, none, data⟩

/-- Jump to the next label after clearing the local register. -/
def jump (label : Λ) : Stmt K Λ := .load (fun _ => none) (.goto fun _ => label)

/-- Push a fixed sequence of symbols, in the listed order, and run the continuation. -/
def write (letters : List (K × Bool)) (tail : Stmt K Λ) : Stmt K Λ :=
  letters.foldr (fun (stack, bit) tail => .push stack (fun _ => bit) tail) tail

/-- Pop one bit and select its continuation, with a separate continuation for an empty stack. -/
def onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ) : Stmt K Λ :=
  .pop stack (fun _ result => result) (.branch Option.isSome
    (.branch (Option.getD · false) (present true) (present false)) absent)

variable [DecidableEq K]

/-- The stack update performed by `write`. -/
def deposit (letters : List (K × Bool)) (S : Stacks K) : Stacks K :=
  letters.foldl (fun S (stack, bit) => Function.update S stack (bit :: S stack)) S

theorem deposit_append (first second : List (K × Bool)) (S : Stacks K) :
    deposit (first ++ second) S = deposit second (deposit first S) :=
  List.foldl_append

theorem deposit_apply (letters : List (K × Bool)) (S : Stacks K) (stack : K) :
    deposit letters S stack =
      (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse ++ S stack := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨k, b⟩
    change deposit letters (Function.update S k (b :: S k)) stack = _
    rw [ih]
    by_cases h : stack = k
    · subst k
      simp [List.append_assoc]
    · simp [h, Ne.symm h]

theorem deposit_flatMap_apply (bytes : List Bool) (letters : Bool → List (K × Bool))
    (S : Stacks K) (stack : K) :
    deposit (bytes.flatMap letters) S stack =
      (bytes.flatMap fun b => (letters b).filterMap
        (fun (k, bit) => if k = stack then some bit else none)).reverse ++ S stack := by
  rw [deposit_apply, List.filterMap_flatMap]

theorem deposit_replicate_apply (n : ℕ) (letters : List (K × Bool)) (S : Stacks K)
    (stack : K) :
    deposit (List.replicate n letters).flatten S stack =
      (List.replicate n
        (letters.filterMap fun (k, b) => if k = stack then some b else none).reverse).flatten ++
          S stack := by
  simp only [deposit_apply, List.filterMap_flatten, List.map_replicate, List.reverse_flatten,
    List.reverse_replicate]

theorem deposit_other (letters : List (K × Bool)) (S : Stacks K) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) :
    deposit letters S source = S source := by
  induction letters generalizing S with
  | nil => rfl
  | cons a letters ih =>
    rcases a with ⟨target, bit⟩
    change deposit letters (Function.update S target (bit :: S target)) source = _
    rw [ih _ (fun lt h => hLetters lt (List.mem_cons_of_mem _ h))]
    exact Function.update_of_ne (hLetters _ (List.mem_cons_self ..)).symm _ _

private theorem deposit_overwrite (letters : List (K × Bool)) (source : K)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) (old new : List Bool) :
    Function.update (deposit letters (Function.update S source old)) source new =
      deposit letters (Function.update S source new) := by
  funext stack
  by_cases h : stack = source
  · subst stack
    rw [Function.update_self, deposit_other letters _ _ hLetters, Function.update_self]
  · simp [deposit_apply, h]

theorem stepAux_write (letters : List (K × Bool)) (tail : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (write letters tail) state S = stepAux tail state (deposit letters S) := by
  induction letters generalizing S with
  | nil => rfl
  | cons lt letters ih =>
    rcases lt with ⟨stack, bit⟩
    simp only [write, List.foldr_cons, stepAux.eq_1, deposit, List.foldl_cons]
    exact ih _

theorem stepAux_jump (label : Λ) (state : Option Bool) (S : Stacks K) :
    stepAux (jump label) state S = cfg label S := rfl

theorem stepAux_onPop (stack : K) (present : Bool → Stmt K Λ) (absent : Stmt K Λ)
    (state : Option Bool) (S : Stacks K) :
    stepAux (onPop stack present absent) state S =
      match S stack with
      | [] => stepAux absent none S
      | b :: tail => stepAux (present b) (some b) (Function.update S stack tail) := by
  cases hs : S stack with
  | nil =>
    simp [onPop, hs, show Function.update S stack [] = S by rw [← hs, Function.update_eq_self]]
  | cons bit tail => cases bit <;> simp [onPop, hs]

/-- A single successful transition as a bounded execution. -/
def oneStep {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ}
    (h : step a = some b) : EvalsToInTime step a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

/-- Sequence two bounded executions, listing their budgets in execution order. -/
def thenRun {step : Cfg K Λ → Option (Cfg K Λ)} {a b c : Cfg K Λ} {m n : ℕ}
    (first : EvalsToInTime step a (some b) m) (second : EvalsToInTime step b (some c) n) :
    EvalsToInTime step a (some c) (m + n) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ first second

/-- Increase the permitted number of steps without changing the execution. -/
def weaken {step : Cfg K Λ → Option (Cfg K Λ)} {a b : Cfg K Λ} {m n : ℕ}
    (execution : EvalsToInTime step a (some b) m) (h : m ≤ n) :
    EvalsToInTime step a (some b) n :=
  ⟨execution.toEvalsTo, execution.steps_le_m.trans h⟩

/-- Repeatedly consume one bit from a source and write to other stacks. -/
def sweep (source : K) (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => write (letters bit) (jump again)) done

theorem step_sweep (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) = some
      (match S source with
      | [] => stepAux done none S
      | bit :: tail => cfg again (deposit (letters bit) (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, sweep, stepAux_onPop]
  split
  · rfl
  · rw [stepAux_write, stepAux_jump]

private def sweepExecutionAux (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (bytes.flatMap letters) (Function.update S source []))))
      (bytes.length + 1) := by
  induction bytes generalizing S with
  | nil =>
    have hUpdate : Function.update S source [] = S := by rw [← hS, Function.update_eq_self]
    apply oneStep
    rw [step_sweep program source letters again done hProgram S, hS]
    simp only [List.flatMap_nil, deposit, List.foldl_nil, hUpdate]
  | cons bit bytes ih =>
    let S' := deposit (letters bit) (Function.update S source bytes)
    have hS' : S' source = bytes := by
      rw [show S' = deposit (letters bit) (Function.update S source bytes) from rfl,
        deposit_other _ _ _ (hLetters bit), Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_sweep program source letters again done hProgram S, hS]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simpa only [S', List.flatMap_cons, deposit_append, deposit_overwrite _ _ (hLetters bit),
      List.length_cons, Nat.add_comm 1] using h

/-- A sweep consumes the entire source and performs its writes in source order within
`source.length + 1` transitions. The per-bit writes must leave the source untouched. -/
def sweepExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : Bool → List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = sweep source letters again done)
    (hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit ((S source).flatMap letters) (Function.update S source []))))
      ((S source).length + 1) :=
  sweepExecutionAux program source letters again done hProgram hLetters (S source) S rfl

private def popQuota (source : K) : ℕ → Stmt K Λ → Stmt K Λ → Stmt K Λ
  | 0, success, _ => success
  | quota + 1, success, exhausted =>
      onPop source (fun _ => popQuota source quota success exhausted) exhausted

private theorem stepAux_popQuota (source : K) (quota : ℕ) (success exhausted : Stmt K Λ)
    (hSuccess : ∀ state S, stepAux success state S = stepAux success none S)
    (state : Option Bool) (S : Stacks K) :
    stepAux (popQuota source quota success exhausted) state S =
      if quota ≤ (S source).length then
        stepAux success none (Function.update S source ((S source).drop quota))
      else stepAux exhausted none (Function.update S source []) := by
  induction quota generalizing state S with
  | zero => simp [popQuota, hSuccess, Function.update_eq_self]
  | succ quota ih =>
    rw [popQuota, stepAux_onPop]
    cases hs : S source with
    | nil =>
      have hUpdate : Function.update S source [] = S := by rw [← hs, Function.update_eq_self]
      simp [hUpdate]
    | cons bit tail => simp [ih, Function.update_idem]

/-- Consume groups of a fixed size and write the same symbols after each full group. The
continuation runs once the source is exhausted, after discarding any short final group. -/
def divide (source : K) (quota : ℕ) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  popQuota source quota (write letters (jump again)) done

theorem step_divide (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (S : Stacks K) :
    TM2.step program (cfg again S) =
      if quota ≤ (S source).length then
        some (cfg again (deposit letters (Function.update S source ((S source).drop quota))))
      else some (stepAux done none (Function.update S source [])) := by
  change some (stepAux (program again) none S) = _
  rw [hProgram, divide, stepAux_popQuota]
  · split <;> simp [stepAux_write, stepAux_jump]
  · intro state data
    simp [stepAux_write, stepAux_jump]

private def divideExecutionAux (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source)
    (bytes : List Bool) (S : Stacks K) (hS : S source = bytes) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate (bytes.length / quota) letters).flatten
        (Function.update S source [])))) (bytes.length / quota + 1) := by
  by_cases hFull : quota ≤ bytes.length
  · let rest := bytes.drop quota
    let S' := deposit letters (Function.update S source rest)
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have hStep : TM2.step program (cfg again S) = some (cfg again S') := by
      rw [step_divide program source quota letters again done hProgram S, hS, if_pos hFull]
    have hTail := divideExecutionAux program source quota letters again done hProgram hQuota
      hLetters rest S' hS'
    have h := thenRun (oneStep hStep) hTail
    have hLen : rest.length + quota = bytes.length := by
      simp only [rest, List.length_drop]
      exact Nat.sub_add_cancel hFull
    have hDiv : rest.length / quota + 1 = bytes.length / quota := by
      rw [← hLen, Nat.add_div_right _ hQuota]
    simp only [← hDiv, List.replicate_succ, List.flatten_cons, deposit_append, ←
      deposit_overwrite letters source hLetters S rest []]
    simpa only [Nat.add_comm 1, S'] using h
  · have hDiv : bytes.length / quota = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hFull)
    rw [hDiv]
    apply oneStep
    rw [step_divide program source quota letters again done hProgram S, hS, if_neg hFull]
    rfl
termination_by bytes.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- A fixed-quota loop takes one transition per complete group and one final transition. -/
def divideExecution (program : Λ → Stmt K Λ) (source : K) (quota : ℕ)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = divide source quota letters again done) (hQuota : 0 < quota)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done none (deposit (List.replicate ((S source).length / quota) letters).flatten
        (Function.update S source [])))) ((S source).length / quota + 1) :=
  divideExecutionAux program source quota letters again done hProgram hQuota hLetters (S source) S rfl

/-- Read the initial unary field, including its false delimiter, then run the continuation. -/
def scanUnaryWithDefault (source : K) (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ) :
    Stmt K Λ :=
  onPop source (fun bit => if bit then write letters (jump again) else done) exhausted

theorem step_scanUnaryWithDefault_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource, stepAux_write, stepAux_jump]

theorem step_scanUnaryWithDefault_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) := by
  change some (stepAux (program again) none S) = _
  simp [hProgram, scanUnaryWithDefault, stepAux_onPop, hSource]

/-- A terminated unary field of length `n` is processed in `n+1` transitions, with one
copy of the fixed writes for each true symbol. -/
def scanUnaryWithDefaultExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done exhausted : Stmt K Λ)
    (hProgram : program again = scanUnaryWithDefault source letters again done exhausted)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) := by
  induction n generalizing S with
  | zero =>
    change S source = false :: tail at hSource
    exact oneStep (step_scanUnaryWithDefault_false program source letters again done exhausted hProgram S tail hSource)
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := deposit letters (Function.update S source rest)
    have hStep : TM2.step program (cfg again S) = some (cfg again S') :=
      step_scanUnaryWithDefault_true program source letters again done exhausted hProgram S rest hSource
    have hS' : S' source = rest := by
      rw [show S' = deposit letters (Function.update S source rest) from rfl,
        deposit_other _ _ _ hLetters, Function.update_self]
    have h := thenRun (oneStep hStep) (ih S' hS')
    simp only [List.replicate_succ, List.flatten_cons, deposit_append,
      ← deposit_overwrite letters source hLetters S rest tail]
    simpa only [Nat.add_comm 1, S'] using h


/-- A unary scan whose delimiter and empty-input continuations agree. -/
def scanUnary (source : K) (letters : List (K × Bool)) (again : Λ)
    (done : Stmt K Λ) : Stmt K Λ :=
  scanUnaryWithDefault source letters again done done

theorem step_scanUnary_true (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = true :: tail) :
    TM2.step program (cfg again S) =
      some (cfg again (deposit letters (Function.update S source tail))) :=
  step_scanUnaryWithDefault_true program source letters again done done hProgram S tail hSource

theorem step_scanUnary_false (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (S : Stacks K) (tail : List Bool) (hSource : S source = false :: tail) :
    TM2.step program (cfg again S) =
      some (stepAux done (some false) (Function.update S source tail)) :=
  step_scanUnaryWithDefault_false program source letters again done done hProgram S tail hSource

/-- A terminated unary field is processed in one transition per true symbol and one for
the delimiter. -/
def scanUnaryExecution (program : Λ → Stmt K Λ) (source : K)
    (letters : List (K × Bool)) (again : Λ) (done : Stmt K Λ)
    (hProgram : program again = scanUnary source letters again done)
    (hLetters : ∀ lt ∈ letters, lt.1 ≠ source) (S : Stacks K)
    (n : ℕ) (tail : List Bool) (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg again S)
      (some (stepAux done (some false) (deposit (List.replicate n letters).flatten
        (Function.update S source tail)))) (n + 1) :=
  scanUnaryWithDefaultExecution program source letters again done done hProgram hLetters S n tail
    hSource

/-- Consume a unary field, advancing the control label for each true symbol. -/
def countUnary {R : Type w} (source : K) (label : R → Λ) (advance : R → R)
    (done exhausted : R → Stmt K Λ) (state : R) : Stmt K Λ :=
  onPop source (fun bit => if bit then jump (label (advance state)) else done state)
    (exhausted state)

/-- Reading a terminated unary field of length `n` applies the control update `n` times and
takes `n+1` transitions, including the delimiter. -/
def countUnaryExecution {R : Type w} (program : Λ → Stmt K Λ) (source : K)
    (label : R → Λ) (advance : R → R) (done exhausted : R → Stmt K Λ)
    (hProgram : ∀ r, program (label r) = countUnary source label advance done exhausted r)
    (state : R) (S : Stacks K) (n : ℕ) (tail : List Bool)
    (hSource : S source = List.replicate n true ++ false :: tail) :
    EvalsToInTime (TM2.step program) (cfg (label state) S)
      (some (stepAux (done (advance^[n] state)) (some false) (Function.update S source tail)))
      (n + 1) := by
  induction n generalizing state S with
  | zero =>
    apply oneStep
    change some (stepAux (program (label state)) none S) = _
    simp [hProgram, countUnary, stepAux_onPop, hSource]
  | succ n ih =>
    let rest := List.replicate n true ++ false :: tail
    let S' := Function.update S source rest
    have hStep : TM2.step program (cfg (label state) S) =
        some (cfg (label (advance state)) S') := by
      change some (stepAux (program (label state)) none S) = _
      have hCons : S source = true :: rest := hSource
      simp [hProgram, countUnary, stepAux_onPop, hCons, stepAux_jump, S']
    have hTail := ih (advance state) S' (by simp [S', rest])
    simpa only [S', Function.iterate_succ_apply, Function.update_idem, Nat.add_comm 1] using
      thenRun (oneStep hStep) hTail

end QSampVerif.Steane.UnaryTM2

-- From Definitions/QSampVerif_SteaneCompiler.lean

/-!
# Executable serialization of the Steane encoder

The serializer traverses the seven-way concatenation tree in preorder.
Each node writes the base gates at its seven block input indices. The
index formula allows the traversal to use ordinary natural numbers. The
serialization theorem checks the result against the published wire,
layer, and tuple encodings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane

open QAlgorithms QAlgorithms.Complexity

private lemma blockWire_index (v : ℕ) (i : Fin 7) (j : Fin (7 ^ v)) :
    (blockWire v i j).val = i.val * 7 ^ v + j.val := by
  change j.val + 7 ^ v * i.val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- The input wire in a block of `7^v` wires has index `(7^v - 1) / 3`. -/
lemma encoderInput_index (v : ℕ) : (encoderInput v).val = (7 ^ v - 1) / 3 := by
  have h : ∀ v, 3 * (encoderInput v).val + 1 = 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        rw [encoderInput, blockWire_index]
        change 3 * (2 * 7 ^ (v + 1) + (encoderInput (v + 1)).val) + 1 = 7 ^ (v + 1 + 1)
        rw [pow_succ 7 (v + 1)]
        omega
  have hv := h v
  omega

private def emitInstr {n : ℕ} (wire : Fin n → ℕ) : Instr n → Str
  | .h i => encNat 0 ++ encNat (wire i)
  | .s i => encNat 1 ++ encNat (wire i)
  | .t i => encNat 2 ++ encNat (wire i)
  | .x i => encNat 3 ++ encNat (wire i)
  | .cnot i j _ => encNat 4 ++ encNat (wire i) ++ encNat (wire j)

private def emitLayer {n : ℕ} (wire : Fin n → ℕ) (l : List (Instr n)) : Str :=
  encStr (l.map (emitInstr wire))

private def emitBody {n : ℕ} (wire : Fin n → ℕ) (c : Layered n) : Str :=
  c.flatMap (emitLayer wire)

private lemma emitInstr_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (g : Instr n) :
    emitInstr wire (embedInstr e g) = emitInstr (wire ∘ e) g := by
  cases g <;> rfl

private lemma emitLayer_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m)
    (l : List (Instr n)) : emitLayer wire (l.map (embedInstr e)) = emitLayer (wire ∘ e) l := by
  simp [emitLayer, List.map_map, Function.comp_def, emitInstr_embed]

private lemma emitBody_embed {n m : ℕ} (wire : Fin m → ℕ) (e : Fin n ↪ Fin m) (c : Layered n) :
    emitBody wire (embedCircuit e c) = emitBody (wire ∘ e) c := by
  simp [emitBody, embedCircuit, List.flatMap_map, Function.comp_def, emitLayer_embed]

private lemma emitBody_append {n : ℕ} (wire : Fin n → ℕ) (c d : Layered n) :
    emitBody wire (c ++ d) = emitBody wire c ++ emitBody wire d := List.flatMap_append

private lemma emitBody_flatten {n : ℕ} (wire : Fin n → ℕ) (cs : List (Layered n)) :
    emitBody wire cs.flatten = (cs.map (emitBody wire)).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.flatten_cons, emitBody_append, ih, List.map_cons]

/-- Serialize the layers of one block in preorder. Its width is `7^v` and its first wire has
index `offset`. The output contains the layer bodies and leaves the layer count to the caller. -/
def compileBody : ℕ → ℕ → Str
  | 0, _ => []
  | v + 1, offset =>
      let stride := 7 ^ v
      let shift := (stride - 1) / 3
      emitBody (fun i => offset + i.val * stride + shift) baseEncoder ++
        (List.ofFn fun i : Fin 7 => compileBody v (offset + i.val * stride)).flatten

private lemma compileBody_emit (v offset : ℕ) :
    compileBody v offset = emitBody (fun i => offset + i.val) (encoder v) := by
  induction v generalizing offset with
  | zero => rfl
  | succ v ih =>
    cases v with
    | zero =>
      simp [compileBody, encoder, emitBody]
    | succ v =>
      have hWire (i : Fin 7) : (outerWires (v + 1) i).val =
          i.val * 7 ^ (v + 1) + (7 ^ (v + 1) - 1) / 3 := by
        change (blockWire (v + 1) i (encoderInput (v + 1))).val = _
        rw [blockWire_index, encoderInput_index]
      rw [compileBody, encoder]
      simp only [emitBody_append, emitBody_flatten, emitBody_embed, List.map_ofFn,
        Function.comp_def, blockWire_index, hWire, ih, Nat.add_assoc]

private lemma baseEncoder_length : baseEncoder.length = 18 := by decide

/-- Every internal node contributes eighteen singleton layers, for `3 * (7^v - 1)` layers. -/
lemma encoder_length (v : ℕ) : (encoder v).length = 3 * (7 ^ v - 1) := by
  have h : ∀ v, (encoder v).length + 3 = 3 * 7 ^ v := by
    intro v
    induction v with
    | zero => decide
    | succ v ih =>
      cases v with
      | zero => decide
      | succ v =>
        simp only [encoder, List.length_append, embedCircuit, List.length_map, baseEncoder_length,
          List.length_flatten, List.map_ofFn, Function.comp_def, List.ofFn_const, List.sum_replicate]
        rw [pow_succ 7 (v + 1)]
        simp only [nsmul_eq_mul]
        omega
  have hv := h v
  omega

/-- The executable serializer determines the number of seven-qubit concatenations from the
input length and writes the two fields expected by the published circuit syntax. -/
def compileEncoder (s : Str) : Str :=
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  tup [unary ((n - 1) / 3), encNat (3 * (n - 1)) ++ compileBody v 0]

/-- On the advertised unary input, the serializer produces exactly the published circuit code. -/
lemma compileEncoder_correct (v : ℕ) :
    compileEncoder (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  simp only [compileEncoder, unary, List.length_replicate, Nat.log_pow (by decide : 1 < 7),
    encoderInput_index, compileBody_emit, zero_add, encCirc, encStr, List.length_map, encoder_length]
  rfl

private lemma encInstr_length {n : ℕ} (g : Instr n) : (encInstr g).length ≤ 2 * n + 7 := by
  cases g with
  | h i | s i | t i | x i =>
    have hi := i.isLt
    simp [encInstr, encNat]; omega
  | cnot i j _ =>
    have hi := i.isLt
    have hj := j.isLt
    simp [encInstr, encNat]; omega

private lemma flatMap_length_bound {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private lemma encLayer_length {n : ℕ} (l : List (Instr n)) :
    (encLayer l).length ≤ 1 + (2 * n + 8) * l.length := by
  have h := flatMap_length_bound l encInstr (2 * n + 7) (fun g _ => encInstr_length g)
  simp only [encLayer, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (l.length + 1) + (l.flatMap encInstr).length ≤ _
  rw [show (2 * n + 8) * l.length = l.length * (2 * n + 7) + l.length by ring]
  omega

private lemma encCirc_length {n : ℕ} (c : Layered n) :
    (encCirc c).length ≤ 1 + 2 * c.length + (2 * n + 8) * numInstr c := by
  have hBody : (c.flatMap encLayer).length ≤ c.length + (2 * n + 8) * numInstr c := by
    induction c with
    | nil => simp [numInstr]
    | cons l c ih =>
      have hl := encLayer_length l
      simp only [List.flatMap_cons, List.length_append, List.length_cons, numInstr, List.map_cons,
        List.sum_cons, Nat.mul_add] at *
      omega
  simp only [encCirc, encStr, encNat, List.length_map, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  change (c.length + 1) + (c.flatMap encLayer).length ≤ _
  omega

private lemma numInstr_append {n : ℕ} (c d : Layered n) :
    numInstr (c ++ d) = numInstr c + numInstr d := by simp [numInstr]

private lemma numInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    numInstr (embedCircuit e c) = numInstr c := by
  simp [numInstr, embedCircuit, List.map_map, Function.comp_def]

private lemma numInstr_flatten {n : ℕ} (c : List (Layered n)) :
    numInstr c.flatten = (c.map numInstr).sum := by
  induction c with
  | nil => rfl
  | cons a c ih => simp [List.flatten_cons, numInstr_append, ih]

/-- The number of gates equals the number of layers because each layer has one gate. -/
lemma encoder_numInstr (v : ℕ) : numInstr (encoder v) = (encoder v).length := by
  induction v with
  | zero => decide
  | succ v ih =>
    cases v with
    | zero => decide
    | succ v =>
      have hb : numInstr baseEncoder = baseEncoder.length := by decide
      have hLen {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
          (embedCircuit e c).length = c.length := by simp [embedCircuit]
      rw [encoder]
      simp only [numInstr_append, numInstr_flatten, List.length_append, List.length_flatten,
        List.map_ofFn, Function.comp_def, numInstr_embed, ih, hb, hLen]

private lemma selfDelim_length (x : Str) : (selfDelim x).length = 2 * x.length + 1 := by
  have h : (x.flatMap (fun b => [true, b])).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [ih, Nat.mul_succ]
  simp [selfDelim, h]

/-- Includes all layer headers, unary wire indices, and both self-delimiting fields. -/
lemma compileEncoder_length (s : Str) : (compileEncoder s).length ≤ 100 * (s.length + 1) ^ 2 := by
  let v := Nat.log 7 s.length
  let n := 7 ^ v
  let t := s.length + 1
  have hCompile : compileEncoder s = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
    simp only [compileEncoder, v, encoderInput_index, compileBody_emit, zero_add, encCirc, encStr,
      List.length_map, encoder_length]
    rfl
  have ht : 1 ≤ t := by simp [t]
  have hn : n ≤ t := by
    by_cases h : s.length = 0
    · simp [n, v, t, h]
    · exact (Nat.pow_log_le_self 7 h).trans (by omega)
  have hWire : (encoderInput v).val ≤ t := (encoderInput v).isLt.le.trans hn
  have hLayers : (encoder v).length ≤ 3 * t := by
    rw [encoder_length]
    change 3 * (n - 1) ≤ 3 * t
    omega
  have hGate : (2 * n + 8) * numInstr (encoder v) ≤ (2 * t + 8) * (3 * t) := by
    rw [encoder_numInstr]
    exact Nat.mul_le_mul (by omega) hLayers
  have hc : (encCirc (encoder v)).length ≤ 1 + 2 * (encoder v).length +
      (2 * n + 8) * numInstr (encoder v) := encCirc_length _
  have hCode : (encCirc (encoder v)).length ≤ 1 + 6 * t + (2 * t + 8) * (3 * t) :=
    hc.trans (by omega)
  rw [hCompile]
  simp only [tup, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    selfDelim_length, unary, List.length_replicate]
  change 2 * (encoderInput v).val + 1 + (2 * (encCirc (encoder v)).length + 1) ≤ 100 * t ^ 2
  have ht_sq : t ≤ t ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left t ht
  nlinarith

end QSampVerif.Steane

-- From Definitions/QSampVerif_SteaneCompilerMachine.lean

/-!
# A polynomial-time machine for the Steane encoder description

The machine represents counters in unary. A preorder traversal stores the
width and number of unvisited siblings in a delimited frame. The running
wire offset counts visited leaves. Each node writes the eighteen relocated
base gates. To write a wire index, the machine emits the offset, a small
fixed multiple of the child width, and the input-wire shift, preserving the
three counters. The proof bounds valid traversals and uses a verified clock
to obtain a total polynomial-time computation on binary strings.
-/

set_option autoImplicit false

namespace QSampVerif.Steane.CompilerMachine

open QAlgorithms QAlgorithms.Complexity StateTransition Turing Turing.TM2 UnaryTM2

inductive Stack where
  | input | output | wireCode | circCode | width | stride | offset | shift | scratch
  | headerFuel | wireFuel | frames
  deriving DecidableEq

private instance : Fintype Stack where
  elems := {.input, .output, .wireCode, .circCode, .width, .stride, .offset, .shift,
    .scratch, .headerFuel, .wireFuel, .frames}
  complete x := by cases x <;> decide

inductive Label where
  | start | countInput | countWire | emitHeader
  | enter | testStride | copyStride | makeShift | emitGate (g : Fin 18)
  | arg (g : Fin 18) (second : Bool) (stage : Fin 6)
  | clearShift | copyWidth | restoreWidth
  | returnCount (r : Fin 7) | returnDiscard | returnWidth (r : Fin 7) | returnRestore (r : Fin 7)
  | reverseCircuit | reverseWire | halt
  deriving DecidableEq, Fintype

private abbrev Cmd := UnaryTM2.Stmt Stack Label
private abbrev Config := UnaryTM2.Cfg Stack Label
private abbrev Store := UnaryTM2.Stacks Stack

private def bitsAt (dest : Stack) (s : Str) : List (Stack × Bool) := s.map fun b => (dest, b)

private def trueAt (dest : Stack) (n : ℕ) : List (Stack × Bool) := List.replicate n (dest, true)

private def gate (g : Fin 18) : Instr 7 :=
  (baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g)).headD (.h 0)

private def tag (g : Fin 18) : ℕ :=
  match gate g with
  | .h _ => 0
  | .s _ => 1
  | .t _ => 2
  | .x _ => 3
  | .cnot .. => 4

private def argumentWire (g : Fin 18) (second : Bool) : Fin 7 :=
  match gate g with
  | .h i | .s i | .t i | .x i => i
  | .cnot i j _ => if second then j else i

private def returnForArgument (g : Fin 18) (second : Bool) : Label :=
  if tag g = 4 ∧ second = false then .arg g true 0
  else if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def beginFrame (r : ℕ) (next : Label) : Cmd :=
  write ((.frames, false) :: trueAt .frames r) (jump next)

private def argSource (s : Fin 6) : Stack :=
  if s = 0 then .offset else if s = 2 then .width else if s = 4 then .shift else .scratch

private def argWrites (g : Fin 18) (second : Bool) (s : Fin 6) : List (Stack × Bool) :=
  if s = 0 ∨ s = 4 then (.scratch, true) :: trueAt .circCode 2
  else if s = 1 then [(.offset, true)]
  else if s = 2 then (.scratch, true) :: trueAt .circCode (2 * (argumentWire g second).val)
  else if s = 3 then [(.width, true)]
  else [(.shift, true)]

private def argDone (g : Fin 18) (second : Bool) (s : Fin 6) : Cmd :=
  if h : s.val + 1 < 6 then jump (.arg g second ⟨s.val + 1, h⟩)
  else write (bitsAt .circCode [true, false]) (jump (returnForArgument g second))

private def program : Label → Cmd
  | .start => onPop .input (fun _ => write [(.width, true)] (jump .countInput)) (jump .countInput)
  | .countInput => sweep .input (fun _ => [(.width, true), (.headerFuel, true), (.wireFuel, true)])
      .countInput (jump .countWire)
  | .countWire => divide .wireFuel 3 (trueAt .wireCode 2) .countWire
      (write [(.wireCode, false)] (jump .emitHeader))
  | .emitHeader => sweep .headerFuel (fun _ => trueAt .circCode 6) .emitHeader
      (write (bitsAt .circCode [true, false]) (jump .enter))
  | .enter => divide .width 7 [(.stride, true)] .enter (jump .testStride)
  | .testStride => .peek .stride (fun _ x => x) (.branch Option.isSome (jump .copyStride)
      (write [(.offset, true)] (jump (.returnCount 0))))
  | .copyStride => sweep .stride (fun _ => [(.width, true), (.scratch, true)]) .copyStride
      (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift))
  | .makeShift => divide .scratch 3 [(.shift, true)] .makeShift (jump (.emitGate 0))
  | .emitGate g => write (bitsAt .circCode (padEnc (encNat 1 ++ encNat (tag g))))
      (jump (.arg g false 0))
  | .arg g second stage => sweep (argSource stage) (fun _ => argWrites g second stage)
      (.arg g second stage) (argDone g second stage)
  | .clearShift => sweep .shift (fun _ => []) .clearShift
      (write [(.frames, false)] (jump .copyWidth))
  | .copyWidth => sweep .width (fun _ => [(.frames, true), (.scratch, true)]) .copyWidth
      (beginFrame 6 .restoreWidth)
  | .restoreWidth => sweep .scratch (fun _ => [(.width, true)]) .restoreWidth (jump .enter)
  | .returnCount r => countUnary .frames Label.returnCount (fun r => r + 1)
      (fun r => if r = 0 then jump .returnDiscard else jump (.returnWidth r))
      (fun _ => write [(.circCode, false)] (jump .reverseCircuit)) r
  | .returnDiscard => scanUnary .frames [] .returnDiscard (jump (.returnCount 0))
  | .returnWidth r => scanUnary .frames [(.width, true), (.scratch, true)] (.returnWidth r)
      (write [(.frames, false)] (jump (.returnRestore r)))
  | .returnRestore r => sweep .scratch (fun _ => [(.frames, true)]) (.returnRestore r)
      (beginFrame (r.val - 1) .enter)
  | .reverseCircuit => sweep .circCode (fun bit => [(.output, bit)]) .reverseCircuit (jump .reverseWire)
  | .reverseWire => sweep .wireCode (fun bit => [(.output, bit)]) .reverseWire (jump .halt)
  | .halt => .load (fun _ => none) .halt

private def initial (s : Str) : Config := cfg .start (Function.update (fun _ => []) .input s)

private abbrev Run (a b : Config) (time : ℕ) :=
  EvalsToInTime (TM2.step program) a (some b) time

private def appendCircuit (S : Store) (bits : Str) : Store :=
  Function.update S .circCode (bits.reverse ++ S .circCode)

private lemma appendCircuit_append (S : Store) (a b : Str) :
    appendCircuit (appendCircuit S a) b = appendCircuit S (a ++ b) := by
  funext key
  by_cases h : key = .circCode <;> simp [appendCircuit, h, List.reverse_append, List.append_assoc]

private lemma deposit_bitsAt (dest : Stack) (bits : Str) (S : Store) :
    deposit (bitsAt dest bits) S = Function.update S dest (bits.reverse ++ S dest) := by
  funext k
  by_cases h : k = dest
  · subst k
    simp [bitsAt, deposit_apply, List.filterMap_map]
  · simp [bitsAt, deposit_apply, List.filterMap_map, h, Ne.symm h]

private def frame (remaining width : ℕ) (tail : Str) : Str :=
  unary remaining ++ false :: (unary width ++ false :: tail)

private lemma beginFrame_stepAux (r : ℕ) (next : Label) (localState : Option Bool) (S : Store) :
    stepAux (beginFrame r next) localState S =
      cfg next (Function.update S .frames (unary r ++ false :: S .frames)) := by
  have hBits : ((Stack.frames, false) :: trueAt .frames r) = bitsAt .frames (false :: unary r) := by
    simp [trueAt, bitsAt, unary]
  rw [beginFrame, hBits, stepAux_write, stepAux_jump, deposit_bitsAt]
  simp [unary, List.append_assoc]

private lemma iterate_returnCount (r : ℕ) (h : r < 7) :
    (fun x : Fin 7 => x + 1)^[r] 0 = ⟨r, h⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply Fin.ext
    exact Nat.mod_eq_of_lt h

private def countFrameRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : Store) (hFrames : S .frames = frame remaining width tail) :
    Run (cfg (.returnCount 0) S)
      (cfg (if remaining = 0 then .returnDiscard else .returnWidth ⟨remaining, bound⟩)
        (Function.update S .frames (unary width ++ false :: tail))) (remaining + 1) := by
  let done (r : Fin 7) : Cmd := if r = 0 then jump .returnDiscard else jump (.returnWidth r)
  let exhausted (_ : Fin 7) : Cmd := write [(.circCode, false)] (jump .reverseCircuit)
  have h := countUnaryExecution program .frames Label.returnCount (fun r => r + 1)
    done exhausted (fun r => by rfl) 0 S remaining (unary width ++ false :: tail) hFrames
  rw [iterate_returnCount remaining bound] at h
  have hZero : (⟨remaining, bound⟩ : Fin 7) = 0 ↔ remaining = 0 := Fin.ext_iff
  by_cases hr : remaining = 0
  · simpa only [done, hZero, if_pos hr, stepAux_jump] using h
  · simpa only [done, hZero, if_neg hr, stepAux_jump] using h

private def discardFrameRun (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = unary width ++ false :: tail) :
    Run (cfg .returnDiscard S) (cfg (.returnCount 0) (Function.update S .frames tail)) (width + 1) := by
  have h := scanUnaryExecution program .frames [] .returnDiscard (jump (.returnCount 0))
    rfl (by simp) S width tail hFrames
  simpa only [List.flatten_replicate_nil, deposit, List.foldl_nil, stepAux_jump] using h

private def returnWidthData (S : Store) (width : ℕ) (tail : Str) : Store :=
  Function.update (Function.update (Function.update S .frames (false :: tail))
    .width (unary width)) .scratch (unary width)

private def readFrameWidthRun (r : Fin 7) (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = unary width ++ false :: tail) (hWidth : S .width = [])
    (hScratch : S .scratch = []) :
    Run (cfg (.returnWidth r) S) (cfg (.returnRestore r) (returnWidthData S width tail)) (width + 1) := by
  let letters : List (Stack × Bool) := [(.width, true), (.scratch, true)]
  let done : Cmd := write [(.frames, false)] (jump (.returnRestore r))
  have hLetters : ∀ lt ∈ letters, lt.1 ≠ Stack.frames := by
    simp [letters]
  have h := scanUnaryExecution program .frames letters (.returnWidth r) done
    rfl hLetters S width tail hFrames
  let S' := deposit (List.replicate width letters).flatten (Function.update S .frames tail)
  change Run (cfg (.returnWidth r) S) (stepAux done (some false) S') (width + 1) at h
  have hData : deposit [(.frames, false)] S' = returnWidthData S width tail := by
    change Function.update S' .frames (false :: S' .frames) = returnWidthData S width tail
    funext stack
    cases stack <;>
      simp [S', letters, returnWidthData, deposit_replicate_apply, hWidth, hScratch, unary]
  rw [show stepAux done (some false) S' =
      cfg (.returnRestore r) (deposit [(.frames, false)] S') by
    simp [done, stepAux_write, stepAux_jump], hData] at h
  exact h

private def returnedFrameData (S : Store) (remaining width : ℕ) (tail : Str) : Store :=
  Function.update (Function.update S .frames (frame remaining width tail)) .width (unary width)

private def restoreFrameRun (r : Fin 7) (width : ℕ) (tail : Str) (S : Store)
    (hScratch : S .scratch = []) :
    Run (cfg (.returnRestore r) (returnWidthData S width tail))
      (cfg .enter (returnedFrameData S (r.val - 1) width tail)) (width + 1) := by
  let S₀ := returnWidthData S width tail
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true)]
  have hLetters : ∀ b lt, lt ∈ letters b → lt.1 ≠ Stack.scratch := by
    simp [letters]
  have h := sweepExecution program .scratch letters (.returnRestore r) (beginFrame (r.val - 1) .enter)
    rfl hLetters S₀
  have hSrc : S₀ .scratch = unary width := by simp [S₀, returnWidthData]
  rw [hSrc] at h
  let S' := deposit ((unary width).flatMap letters) (Function.update S₀ .scratch [])
  have hStore : S' = Function.update (Function.update S .width (unary width))
      .frames (unary width ++ false :: tail) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₀, letters, returnWidthData, unary, hScratch, List.flatMap_replicate]
  have hData : Function.update S' .frames (unary (r.val - 1) ++ false :: S' .frames) =
      returnedFrameData S (r.val - 1) width tail := by
    rw [hStore]
    funext stack
    cases stack <;> simp [returnedFrameData, frame]
  change Run (cfg (.returnRestore r) S₀)
    (stepAux (beginFrame (r.val - 1) .enter) none S') ((unary width).length + 1) at h
  rw [beginFrame_stepAux, hData] at h
  simpa only [unary, List.length_replicate] using h

/-- Return to the next sibling, or remove a frame when its last child has returned. -/
private def frameReturnRun (remaining width : ℕ) (bound : remaining < 7)
    (tail : Str) (S : Store) (hFrames : S .frames = frame remaining width tail)
    (hWidth : S .width = []) (hScratch : S .scratch = []) :
    Run (cfg (.returnCount 0) S)
      (if remaining = 0 then cfg (.returnCount 0) (Function.update S .frames tail)
        else cfg .enter (returnedFrameData S (remaining - 1) width tail))
      (remaining + 1 + 2 * (width + 1)) := by
  have hCount := countFrameRun remaining width bound tail S hFrames
  let S₀ := Function.update S .frames (unary width ++ false :: tail)
  by_cases hLast : remaining = 0
  · simp only [hLast, if_true] at hCount ⊢
    have hDiscard := discardFrameRun width tail S₀ (Function.update_self _ _ _)
    have hData : Function.update S₀ .frames tail = Function.update S .frames tail :=
      Function.update_idem _ _ _
    rw [hData] at hDiscard
    exact weaken (thenRun hCount hDiscard) (by omega)
  · simp only [hLast, if_false] at hCount ⊢
    let r : Fin 7 := ⟨remaining, bound⟩
    have hRead := readFrameWidthRun r width tail S₀ (Function.update_self _ _ _)
      (by simpa [S₀] using hWidth) (by simpa [S₀] using hScratch)
    have hRestore := restoreFrameRun r width tail S₀ (by simpa [S₀] using hScratch)
    have hData : returnedFrameData S₀ (r.val - 1) width tail =
        returnedFrameData S (remaining - 1) width tail := by
      simp [returnedFrameData, S₀, r, Function.update_idem]
    rw [hData] at hRestore
    exact weaken (thenRun (thenRun hCount hRead) hRestore) (by omega)

/-- Save a child's width and six remaining sibling jobs, then enter the first child. -/
private def pushFrameRun (width : ℕ) (tail : Str) (S : Store)
    (hFrames : S .frames = false :: tail) (hWidth : S .width = unary width)
    (hScratch : S .scratch = []) :
    Run (cfg .copyWidth S) (cfg .enter (Function.update S .frames (frame 6 width tail)))
      (2 * (width + 1)) := by
  let letters : Bool → List (Stack × Bool) := fun _ => [(.frames, true), (.scratch, true)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ Stack.width := by simp [letters]
  have hFirst := sweepExecution program .width letters .copyWidth (beginFrame 6 .restoreWidth)
    rfl hLetters S
  rw [hWidth] at hFirst
  let S' := deposit ((unary width).flatMap letters) (Function.update S .width [])
  let S₁ := Function.update (Function.update (Function.update S .width [])
    .frames (frame 6 width tail)) .scratch (unary width)
  have hStore : S' = Function.update (Function.update (Function.update S .width [])
      .frames (unary width ++ false :: tail)) .scratch (unary width) := by
    funext stack
    unfold S'
    rw [deposit_flatMap_apply]
    cases stack <;> simp [letters, unary, hFrames, hScratch, List.flatMap_replicate]
  have hFirstData : Function.update S' .frames (unary 6 ++ false :: S' .frames) = S₁ := by
    rw [hStore]
    funext stack
    cases stack <;> simp [S₁, frame]
  change Run (cfg .copyWidth S)
    (stepAux (beginFrame 6 .restoreWidth) none S') ((unary width).length + 1) at hFirst
  rw [beginFrame_stepAux, hFirstData] at hFirst
  let restoreLetters : Bool → List (Stack × Bool) := fun _ => [(.width, true)]
  have hRestoreLetters : ∀ bit lt, lt ∈ restoreLetters bit → lt.1 ≠ Stack.scratch := by
    simp [restoreLetters]
  have hRestore := sweepExecution program .scratch restoreLetters .restoreWidth (jump .enter)
    rfl hRestoreLetters S₁
  have hSrc : S₁ .scratch = unary width := by simp [S₁]
  rw [hSrc] at hRestore
  let S₂ := deposit ((unary width).flatMap restoreLetters) (Function.update S₁ .scratch [])
  have hRestoreData : S₂ = Function.update S .frames (frame 6 width tail) := by
    funext stack
    unfold S₂
    rw [deposit_flatMap_apply]
    cases stack <;> simp [S₁, restoreLetters, unary, hWidth, hScratch, List.flatMap_replicate]
  change Run (cfg .restoreWidth S₁) (stepAux (jump .enter) none S₂) ((unary width).length + 1) at hRestore
  rw [stepAux_jump, hRestoreData] at hRestore
  simpa only [unary, List.length_replicate, Nat.two_mul] using thenRun hFirst hRestore

/-- After returning from the entire tree, terminate the second tuple field. -/
private def emptyFramesRun (S : Store) (hFrames : S .frames = []) :
    Run (cfg (.returnCount 0) S)
      (cfg .reverseCircuit (Function.update S .circCode (false :: S .circCode))) 1 := by
  apply oneStep
  change some (stepAux (program (.returnCount 0)) none S) = _
  rw [program, countUnary, stepAux_onPop, hFrames, stepAux_write, stepAux_jump]
  rfl

private def reverseFieldRun (source : Stack) (hSource : source ≠ .output)
    (again next : Label) (hProgram : program again =
      sweep source (fun bit => [(.output, bit)]) again (jump next)) (S : Store) :
    Run (cfg again S) (cfg next
      (Function.update (Function.update S source []) .output ((S source).reverse ++ S .output)))
      ((S source).length + 1) := by
  let letters : Bool → List (Stack × Bool) := fun bit => [(.output, bit)]
  have hLetters : ∀ bit lt, lt ∈ letters bit → lt.1 ≠ source := by
    simp [letters, Ne.symm hSource]
  have h := sweepExecution program source letters again (jump next) hProgram hLetters S
  rw [stepAux_jump] at h
  have hData : deposit ((S source).flatMap letters) (Function.update S source []) =
      Function.update (Function.update S source []) .output ((S source).reverse ++ S .output) := by
    funext key
    rw [deposit_flatMap_apply]
    by_cases hk : key = .output
    · subst key
      simp [letters, Ne.symm hSource]
    · simp [letters, hk, Ne.symm hk]
  rw [hData] at h
  exact h

private def finished (S : Store) : Config :=
  ⟨none, none, Function.update (Function.update (Function.update S .circCode []) .wireCode [])
    .output ((S .wireCode).reverse ++ (S .circCode).reverse ++ S .output)⟩

/-- Restore both fields to forward order and halt. -/
private def finishEncoderRun (S : Store) :
    Run (cfg .reverseCircuit S) (finished S)
      ((S .circCode).length + 1 + ((S .wireCode).length + 1) + 1) := by
  let S₁ := Function.update (Function.update S .circCode []) .output
    ((S .circCode).reverse ++ S .output)
  let S₂ := Function.update (Function.update S₁ .wireCode []) .output
    ((S₁ .wireCode).reverse ++ S₁ .output)
  have hCircuit := reverseFieldRun .circCode (by decide) .reverseCircuit .reverseWire rfl S
  have hWire := reverseFieldRun .wireCode (by decide) .reverseWire .halt rfl S₁
  have hWireSize : S₁ .wireCode = S .wireCode := by simp [S₁]
  have hData : S₂ = (finished S).stk := by
    funext stack
    cases stack <;> simp [S₂, S₁, finished, List.append_assoc]
  have hHalt : TM2.step program (cfg .halt S₂) = some (finished S) := by
    change some (⟨none, none, S₂⟩ : Config) = _
    rw [hData]
    rfl
  have h := thenRun (thenRun hCircuit hWire) (oneStep hHalt)
  simpa only [hWireSize] using h

private def closedFields (S : Store) : Config :=
  finished (Function.update S .circCode (false :: S .circCode))

private lemma closedFields_output (S : Store) (hOutput : S .output = []) :
    (closedFields S).stk .output =
      (S .wireCode).reverse ++ (S .circCode).reverse ++ [false] := by
  simp [closedFields, finished, hOutput, List.append_assoc]

/-- Finish after the root has returned. The remaining work is proportional to the output. -/
private def finishRootRun (S : Store) (hEmpty : S .frames = []) (hOutput : S .output = []) :
    Run (cfg (.returnCount 0) S) (closedFields S) (((closedFields S).stk .output).length + 4) := by
  let S₁ := Function.update S .circCode (false :: S .circCode)
  have hStart := emptyFramesRun S hEmpty
  have hEnd := finishEncoderRun S₁
  have h := thenRun hStart hEnd
  change Run _ (closedFields S) _ at h
  apply weaken h
  rw [closedFields_output S hOutput]
  simp [S₁]
  omega

/-- Convert a bounded run to the witness shape used by the clocking theorem. -/
private theorem runClockWitness {start stop : Config} {bound : ℕ}
    (hRun : Run start stop bound) (hStart : start.l.isSome = true) (hStop : stop.l = none) :
    ∃ t ≤ bound, (flip bind (TM2.step program))^[t + 1] (some start) = some stop := by
  have hPos : hRun.steps ≠ 0 := by
    intro hZero
    have hSame : start = stop := by
      have he := hRun.evals_in_steps
      rw [hZero] at he
      exact Option.some.inj he
    simp [hSame, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  refine ⟨t, ?_, ?_⟩
  · have hB := hRun.steps_le_m
    omega
  · have he := hRun.evals_in_steps
    rw [ht] at he
    exact he

private def fixedWrite (label next : Label) (letters : List (Stack × Bool))
    (hProg : program label = write letters (jump next)) (S : Store) :
    Run (cfg label S) (cfg next (deposit letters S)) 1 := by
  apply oneStep
  change some (stepAux (program label) none S) = _
  rw [hProg, stepAux_write, stepAux_jump]

private def fixedSweep (source : Stack) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : program again = sweep source (fun _ => letters) again
      (write tail (jump done))) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : Store) (n : ℕ) (hS : S source = unary n) :
    Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate n letters).flatten (Function.update S source [])))) (n + 1) := by
  have h := sweepExecution program source (fun _ => letters) again (write tail (jump done))
    hProg (fun _ => hLetters) S
  simpa only [hS, unary, List.length_replicate, List.flatMap_replicate, stepAux_write, stepAux_jump] using h

private lemma componentLetters_mem (copies : ℕ) (x : Stack × Bool)
    (hx : x ∈ (.scratch, true) :: trueAt .circCode copies) : x.1 = .scratch ∨ x.1 = .circCode := by
  have h := List.mem_cons.1 hx
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (congrArg Prod.fst (List.eq_of_mem_replicate h))

private lemma componentDeposit (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies n : ℕ) (S : Store) (hs : S .scratch = []) :
    deposit (List.replicate n ((.scratch, true) :: trueAt .circCode copies)).flatten
      (Function.update S src []) =
      Function.update (Function.update (appendCircuit S (unary (n * copies))) src []) .scratch (unary n) := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hS : k = .scratch
  · subst k
    simp [appendCircuit, trueAt, Ne.symm hScratch, hs, unary]
  · by_cases hC : k = .circCode
    · subst k
      simp [appendCircuit, trueAt, Ne.symm hCircuit, unary]
    · by_cases hk : k = src
      · subst k
        simp [appendCircuit, trueAt, hScratch, Ne.symm hScratch, Ne.symm hCircuit]
      · simp [appendCircuit, trueAt, hk, hS, hC, Ne.symm hS, Ne.symm hC]

private lemma componentRestore (src : Stack) (hScratch : src ≠ .scratch)
    (n : ℕ) (S : Store) (hsrc : S src = unary n) (hs : S .scratch = []) :
    deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S src []) .scratch (unary n)) .scratch []) = S := by
  funext k
  rw [deposit_replicate_apply]
  by_cases hk : k = src
  · subst k
    simp [hScratch, hsrc, unary]
  · by_cases hks : k = .scratch
    · subst k
      simp [hScratch, hs]
    · simp [hk, hks, Ne.symm hk]

private def componentRun (src : Stack) (hScratch : src ≠ .scratch) (hCircuit : src ≠ .circCode)
    (copies : ℕ) (emitting restore next : Label) (tail : Str)
    (hEmit : program emitting = sweep src (fun _ => (.scratch, true) :: trueAt .circCode copies)
      emitting (jump restore))
    (hRestore : program restore = sweep .scratch (fun _ => [(src, true)]) restore
      (write (bitsAt .circCode tail) (jump next)))
    (S : Store) (n : ℕ) (hsrc : S src = unary n) (hs : S .scratch = []) :
    Run (cfg emitting S) (cfg next (appendCircuit S (unary (n * copies) ++ tail)))
      ((n + 1) + (n + 1)) := by
  let S' := appendCircuit S (unary (n * copies))
  let S₁ := Function.update (Function.update S' src []) .scratch (unary n)
  have hFirst := fixedSweep src ((.scratch, true) :: trueAt .circCode copies) emitting restore []
    hEmit (fun x hx => (componentLetters_mem copies x hx).elim (fun h => by simpa [h] using hScratch.symm)
      (fun h => by simpa [h] using hCircuit.symm)) S n hsrc
  change Run (cfg emitting S) (cfg restore
    (deposit (List.replicate n ((.scratch, true) :: trueAt .circCode copies)).flatten
      (Function.update S src []))) (n + 1) at hFirst
  rw [componentDeposit src hScratch hCircuit copies n S hs] at hFirst
  have hSecond := fixedSweep .scratch [(src, true)] restore next (bitsAt .circCode tail)
    hRestore (fun x hx => by
      have h : x = (src, true) := List.mem_singleton.1 hx
      rw [h]
      exact hScratch) S₁ n (Function.update_self ..)
  have hSrc' : S' src = unary n := by simp [S', appendCircuit, hCircuit, hsrc]
  have hs' : S' .scratch = [] := by simp [S', appendCircuit, hs]
  change Run (cfg restore S₁) (cfg next (deposit (bitsAt .circCode tail)
    (deposit (List.replicate n [(src, true)]).flatten
      (Function.update (Function.update (Function.update S' src []) .scratch (unary n)) .scratch []))))
    (n + 1) at hSecond
  rw [componentRestore src hScratch n S' hSrc' hs', deposit_bitsAt] at hSecond
  change Run (cfg restore S₁) (cfg next (appendCircuit S' tail)) (n + 1) at hSecond
  exact (appendCircuit_append S _ tail) ▸ thenRun hFirst hSecond

private lemma padEnc_encNat (n : ℕ) : padEnc (encNat n) = unary (2 * n) ++ [true, false] := by
  simp only [padEnc, encNat, List.flatMap_append, List.flatMap_replicate,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [true, false] =
    unary (2 * n) ++ [true, false]
  rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rfl

private lemma argBytes (o k d i : ℕ) :
    unary (o * 2) ++ unary (k * (2 * i)) ++ (unary (d * 2) ++ [true, false]) =
      padEnc (encNat (o + i * k + d)) := by
  simp only [padEnc_encNat, unary, ← List.append_assoc, List.replicate_append_replicate]
  congr 2
  ring

private def argRun (g : Fin 18) (second : Bool) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.arg g second 0) S)
      (cfg (returnForArgument g second)
        (appendCircuit S (padEnc (encNat (o + (argumentWire g second).val * k + d)))))
      (2 * (o + k + d) + 6) := by
  let S₁ := appendCircuit S (unary (o * 2))
  let S₂ := appendCircuit S₁ (unary (k * (2 * (argumentWire g second).val)))
  have hO := componentRun .offset (by decide) (by decide) 2
    (.arg g second 0) (.arg g second 1) (.arg g second 2) [] rfl rfl S o ho hs
  simp only [List.append_nil] at hO
  have hK := componentRun .width (by decide) (by decide) (2 * (argumentWire g second).val)
    (.arg g second 2) (.arg g second 3) (.arg g second 4) [] rfl rfl S₁ k
    (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hs)
  simp only [List.append_nil] at hK
  have hD := componentRun .shift (by decide) (by decide) 2
    (.arg g second 4) (.arg g second 5) (returnForArgument g second) [true, false] rfl rfl S₂ d
    (by simpa [S₂, S₁, appendCircuit] using hd) (by simpa [S₂, S₁, appendCircuit] using hs)
  have h := thenRun (thenRun hO hK) hD
  simp only [S₂, S₁, appendCircuit_append, List.append_assoc] at h
  have hBytes := argBytes o k d (argumentWire g second).val
  simp only [List.append_assoc] at hBytes
  rw [hBytes] at h
  exact weaken h (by omega)

private def nextGate (g : Fin 18) : Label :=
  if h : g.val + 1 < 18 then .emitGate ⟨g.val + 1, h⟩ else .clearShift

private def wireEncoding (o k d : ℕ) (q : Fin 7) : Str := encNat (o + q.val * k + d)

private def gateCode (o k d : ℕ) (g : Fin 18) : Str :=
  encNat 1 ++ encNat (tag g) ++ wireEncoding o k d (argumentWire g false) ++
    if tag g = 4 then wireEncoding o k d (argumentWire g true) else []

private lemma padEnc_append (a b : Str) : padEnc (a ++ b) = padEnc a ++ padEnc b :=
  List.flatMap_append

private def gateRun (g : Fin 18) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.emitGate g) S) (cfg (nextGate g) (appendCircuit S (padEnc (gateCode o k d g))))
      (4 * (o + k + d) + 13) := by
  let headBits := padEnc (encNat 1 ++ encNat (tag g))
  let first := padEnc (wireEncoding o k d (argumentWire g false))
  let second := padEnc (wireEncoding o k d (argumentWire g true))
  let S₁ := appendCircuit S headBits
  let S₂ := appendCircuit S₁ first
  have hHeader := fixedWrite (.emitGate g) (.arg g false 0) (bitsAt .circCode headBits) rfl S
  rw [deposit_bitsAt] at hHeader
  change Run (cfg (.emitGate g) S) (cfg (.arg g false 0) S₁) 1 at hHeader
  have hFirst := argRun g false S₁ o k d (by simpa [S₁, appendCircuit] using ho)
    (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hd)
    (by simpa [S₁, appendCircuit] using hs)
  change Run (cfg (.arg g false 0) S₁) (cfg (returnForArgument g false) S₂)
    (2 * (o + k + d) + 6) at hFirst
  by_cases hTag : tag g = 4
  · have hNext : returnForArgument g false = .arg g true 0 := by simp [returnForArgument, hTag]
    rw [hNext] at hFirst
    have hSecond := argRun g true S₂ o k d (by simpa [S₂, S₁, appendCircuit] using ho)
      (by simpa [S₂, S₁, appendCircuit] using hk) (by simpa [S₂, S₁, appendCircuit] using hd)
      (by simpa [S₂, S₁, appendCircuit] using hs)
    have hDone : returnForArgument g true = nextGate g := by simp [returnForArgument, nextGate]
    change Run (cfg (.arg g true 0) S₂) (cfg (returnForArgument g true) (appendCircuit S₂ second))
      (2 * (o + k + d) + 6) at hSecond
    rw [hDone] at hSecond
    have h := thenRun (thenRun hHeader hFirst) hSecond
    simp only [S₂, S₁, appendCircuit_append, List.append_assoc] at h
    simp only [headBits, first, second, padEnc_append, gateCode, hTag, if_true, List.append_assoc] at h ⊢
    exact weaken h (by omega)
  · have hDone : returnForArgument g false = nextGate g := by simp [returnForArgument, nextGate, hTag]
    rw [hDone] at hFirst
    have h := thenRun hHeader hFirst
    simp only [S₂, S₁, appendCircuit_append] at h
    simp only [headBits, first, padEnc_append, gateCode, hTag, if_false, List.append_nil, List.append_assoc] at h ⊢
    exact weaken h (by omega)

private def gatesFrom (o k d start : ℕ) : Str :=
  ((List.finRange 18).drop start).flatMap (gateCode o k d)

private lemma gatesFrom_cons (o k d : ℕ) (g : Fin 18) :
    gatesFrom o k d g.val = gateCode o k d g ++ gatesFrom o k d (g.val + 1) := by
  unfold gatesFrom
  rw [List.drop_eq_getElem_cons (show g.val < (List.finRange 18).length by simp),
    List.getElem_finRange, List.flatMap_cons]
  congr 2

private def gateRoundsRun (g : Fin 18) (S : Store) (o k d : ℕ)
    (ho : S .offset = unary o) (hk : S .width = unary k) (hd : S .shift = unary d)
    (hs : S .scratch = []) :
    Run (cfg (.emitGate g) S) (cfg .clearShift (appendCircuit S (padEnc (gatesFrom o k d g.val))))
      ((18 - g.val) * (4 * (o + k + d) + 13)) := by
  let S₁ := appendCircuit S (padEnc (gateCode o k d g))
  have hGate := gateRun g S o k d ho hk hd hs
  by_cases hNext : g.val + 1 < 18
  · let next : Fin 18 := ⟨g.val + 1, hNext⟩
    have hNextEq : nextGate g = .emitGate next := dif_pos hNext
    rw [hNextEq] at hGate
    have hRest := gateRoundsRun next S₁ o k d (by simpa [S₁, appendCircuit] using ho)
      (by simpa [S₁, appendCircuit] using hk) (by simpa [S₁, appendCircuit] using hd)
      (by simpa [S₁, appendCircuit] using hs)
    have h := thenRun hGate hRest
    rw [gatesFrom_cons, padEnc_append, ← appendCircuit_append]
    have hTime : 1 + (18 - next.val) = 18 - g.val := by dsimp [next]; omega
    rw [← hTime, Nat.add_mul, one_mul]
    exact h
  · have hEnd : nextGate g = .clearShift := dif_neg hNext
    rw [hEnd] at hGate
    have hDrop : gatesFrom o k d (g.val + 1) = [] := by
      unfold gatesFrom
      have he : 18 ≤ g.val + 1 := by omega
      have ht : (List.finRange 18).length ≤ g.val + 1 := by simpa using he
      rw [List.drop_eq_nil_of_le ht]
      rfl
    have hg : 18 - g.val = 1 := by omega
    rw [gatesFrom_cons, hDrop, List.append_nil, hg, one_mul]
    exact hGate
termination_by 18 - g.val
decreasing_by omega

private lemma baseLayers : baseEncoder = List.ofFn (fun g : Fin 18 => [gate g]) := by
  have hk (g : Fin 18) : baseEncoder.get (Fin.cast (show 18 = baseEncoder.length by decide) g) =
      [gate g] := by fin_cases g <;> rfl
  have hLen : baseEncoder.length = 18 := by decide
  have he : (List.ofFn fun g : Fin 18 => baseEncoder.get (Fin.cast hLen.symm g)) = baseEncoder := by
    have ho := List.ofFn_get baseEncoder
    exact ho
  simp_rw [hk] at he
  exact he.symm

private lemma compileBody_cons (v o : ℕ) :
    compileBody (v + 1) o = gatesFrom o (7 ^ v) ((7 ^ v - 1) / 3) 0 ++
      (List.ofFn fun i : Fin 7 => compileBody v (o + i.val * 7 ^ v)).flatten := by
  rw [compileBody]
  congr 1
  unfold gatesFrom
  simp only [List.drop_zero]
  change baseEncoder.flatMap (fun l => encStr (l.map fun g => match g with
    | .h i => encNat 0 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .s i => encNat 1 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .t i => encNat 2 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .x i => encNat 3 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i
    | .cnot i j _ => encNat 4 ++ wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) i ++
        wireEncoding o (7 ^ v) ((7 ^ v - 1) / 3) j)) = _
  rw [baseLayers, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext g
  cases he : gate g <;> simp [tag, argumentWire, he, gateCode, encStr, List.append_assoc]

private structure Registers where
  input : Str := []
  output : Str := []
  wireCode : Str := []
  circCode : Str := []
  width : ℕ := 0
  stride : ℕ := 0
  offset : ℕ := 0
  shift : ℕ := 0
  scratch : ℕ := 0
  headerFuel : ℕ := 0
  wireFuel : ℕ := 0
  frames : Str := []

private def Registers.store (R : Registers) : Store
  | .input => R.input
  | .output => R.output
  | .wireCode => R.wireCode
  | .circCode => R.circCode
  | .width => unary R.width
  | .stride => unary R.stride
  | .offset => unary R.offset
  | .shift => unary R.shift
  | .scratch => unary R.scratch
  | .headerFuel => unary R.headerFuel
  | .wireFuel => unary R.wireFuel
  | .frames => R.frames

private def fixedDivide (source : Stack) (d : ℕ) (letters : List (Stack × Bool)) (again done : Label)
    (tail : List (Stack × Bool)) (hProg : program again = divide source d letters again
      (write tail (jump done))) (hd : 0 < d) (hLetters : ∀ x ∈ letters, x.1 ≠ source)
    (S : Store) (n : ℕ) (hS : S source = unary n) :
    Run (cfg again S) (cfg done (deposit tail
      (deposit (List.replicate (n / d) letters).flatten (Function.update S source [])))) (n / d + 1) := by
  have h := divideExecution program source d letters again (write tail (jump done))
    hProg hd hLetters S
  simpa only [hS, unary, List.length_replicate, stepAux_write, stepAux_jump] using h

private def pushedNode (R : Registers) : Registers :=
  {R with shift := 0, frames := frame 6 R.width R.frames}

/-- Clear the shift and install the frame before visiting a node's first child. -/
private def closeNodeRun (R : Registers) (hScratch : R.scratch = 0) :
    Run (cfg .clearShift R.store) (cfg .enter (pushedNode R).store)
      ((R.shift + 1) + 2 * (R.width + 1)) := by
  let R₁ : Registers := {R with shift := 0, frames := false :: R.frames}
  have hClear := fixedSweep .shift [] .clearShift .copyWidth [(.frames, false)] rfl
    (by simp) R.store R.shift rfl
  have hData : deposit [(.frames, false)] (deposit (List.replicate R.shift []).flatten
      (Function.update R.store .shift [])) = R₁.store := by
    simp only [List.flatten_replicate_nil, deposit, List.foldl_nil]
    funext k
    cases k <;> rfl
  rw [hData] at hClear
  have hPush := pushFrameRun R.width R.frames R₁.store rfl rfl
    (by simp [R₁, Registers.store, hScratch, unary])
  have hEnd : Function.update R₁.store .frames (frame 6 R.width R.frames) = (pushedNode R).store := by
    funext k
    cases k <;> rfl
  rw [hEnd] at hPush
  exact thenRun hClear hPush

private def resumedNode (R : Registers) (remaining width : ℕ) (tail : Str) : Registers :=
  { R with
    width := if remaining = 0 then 0 else width
    frames := if remaining = 0 then tail else frame (remaining - 1) width tail }

/-- Resume the parent after a child return. A nonempty sibling queue goes to `enter`. -/
private def resumeFrameRun (R : Registers) (remaining width : ℕ) (hCount : remaining < 7)
    (tail : Str) (hFrames : R.frames = frame remaining width tail)
    (hWidth : R.width = 0) (hScratch : R.scratch = 0) :
    Run (cfg (.returnCount 0) R.store)
      (cfg (if remaining = 0 then .returnCount 0 else .enter)
        (resumedNode R remaining width tail).store) (remaining + 1 + 2 * (width + 1)) := by
  have h := frameReturnRun remaining width hCount tail R.store hFrames
    (by simp [Registers.store, hWidth, unary]) (by simp [Registers.store, hScratch, unary])
  by_cases hLast : remaining = 0
  · rw [if_pos hLast] at h ⊢
    have hData : Function.update R.store .frames tail = (resumedNode R remaining width tail).store := by
      funext k
      cases k <;> simp [Registers.store, resumedNode, hLast, hWidth]
    rw [hData] at h
    exact h
  · rw [if_neg hLast] at h ⊢
    have hData : returnedFrameData R.store (remaining - 1) width tail =
        (resumedNode R remaining width tail).store := by
      funext k
      cases k <;> simp [Registers.store, resumedNode, hLast, returnedFrameData]
    rw [hData] at h
    exact h

private lemma appendCircuit_store (R : Registers) (bits : Str) :
    appendCircuit R.store bits = ({R with circCode := bits.reverse ++ R.circCode} : Registers).store := by
  funext k
  cases k <;> rfl

private lemma selfDelim_unary (n : ℕ) : selfDelim (unary n) = unary (2 * n) ++ [false] := by
  simp only [selfDelim, unary, List.flatMap_replicate]
  change (List.replicate n (List.replicate 2 true)).flatten ++ [false] = _
  rw [List.flatten_replicate_replicate, Nat.mul_comm]

private def rootRec (n : ℕ) : Registers :=
  { width := n, wireCode := (selfDelim (unary ((n - 1) / 3))).reverse,
    circCode := (padEnc (encNat (3 * (n - 1)))).reverse }

private def initialRun (n : ℕ) : Run (initial (unary (n + 1)))
    (cfg .enter (rootRec (n + 1)).store) (1 + (n + 1) + (n / 3 + 1) + (n + 1)) := by
  let R₀ : Registers := { input := unary n, width := 1 }
  let R₁ : Registers := { width := n + 1, wireFuel := n, headerFuel := n }
  let R₂ : Registers := { R₁ with wireFuel := 0, wireCode := false :: unary (2 * (n / 3)) }
  have hStart : Run (initial (unary (n + 1))) (cfg .countInput R₀.store) 1 := by
    apply oneStep
    change some (stepAux (program .start) none (Function.update (fun _ => []) .input (unary (n + 1)))) = _
    rw [program, stepAux_onPop]
    simp only [Function.update_self, unary, List.replicate_succ, stepAux_write, stepAux_jump]
    congr 2
    funext k
    cases k <;> simp [deposit_apply, R₀, Registers.store, unary]
  have hScan := fixedSweep .input [(.width, true), (.headerFuel, true), (.wireFuel, true)]
    .countInput .countWire [] rfl (by simp) R₀.store n rfl
  have hScanStore : deposit (List.replicate n
      [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.store .input []) = R₁.store := by
    funext k
    rw [deposit_replicate_apply]
    cases k <;> simp [R₀, R₁, Registers.store, unary, List.replicate_succ]
    change List.replicate n true ++ List.replicate 1 true = _
    rw [List.replicate_append_replicate, List.replicate_succ]
  change Run (cfg .countInput R₀.store) (cfg .countWire
    (deposit (List.replicate n [(.width, true), (.headerFuel, true), (.wireFuel, true)]).flatten
      (Function.update R₀.store .input []))) (n + 1) at hScan
  rw [hScanStore] at hScan
  have hWire := fixedDivide .wireFuel 3 (trueAt .wireCode 2) .countWire .emitHeader
    [(.wireCode, false)] rfl (by decide) (by decide) R₁.store n rfl
  have hWireStore : deposit [(.wireCode, false)]
      (deposit (List.replicate (n / 3) (trueAt .wireCode 2)).flatten
        (Function.update R₁.store .wireFuel [])) = R₂.store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp [R₁, R₂, Registers.store, trueAt, unary]
    change (List.replicate (n / 3) (List.replicate 2 true)).flatten = _
    rw [List.flatten_replicate_replicate, Nat.mul_comm]
  rw [hWireStore] at hWire
  have hHeader := fixedSweep .headerFuel (trueAt .circCode 6) .emitHeader .enter
    (bitsAt .circCode [true, false]) rfl (by decide) R₂.store n rfl
  have hHeaderStore : deposit (bitsAt .circCode [true, false])
      (deposit (List.replicate n (trueAt .circCode 6)).flatten
        (Function.update R₂.store .headerFuel [])) = (rootRec (n + 1)).store := by
    funext k
    rw [deposit_apply, deposit_replicate_apply]
    cases k <;> simp only [rootRec, selfDelim_unary, padEnc_encNat, List.reverse_append] <;>
      simp [R₁, R₂, Registers.store, trueAt, bitsAt, unary]
    change (List.replicate n (List.replicate 6 true)).flatten = List.replicate (2 * (3 * n)) true
    rw [List.flatten_replicate_replicate]
    congr 1
    omega
  rw [hHeaderStore] at hHeader
  exact thenRun (thenRun (thenRun hStart hScan) hWire) hHeader

private def visitedLeaf (R : Registers) : Registers := {R with width := 0, offset := R.offset + 1}

private def leafRun (R : Registers) (hw : R.width = 1) (hs : R.stride = 0) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (visitedLeaf R).store) 2 := by
  let R₁ : Registers := {R with width := 0}
  have hDivide := fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.store 1 (by simp [Registers.store, hw])
  have hS : Function.update R.store .width [] = R₁.store := by
    funext k
    cases k <;> rfl
  change Run (cfg .enter R.store) (cfg .testStride (Function.update R.store .width [])) 1 at hDivide
  rw [hS] at hDivide
  have hVisit : Run (cfg .testStride R₁.store) (cfg (.returnCount 0) (visitedLeaf R).store) 1 := by
    apply oneStep
    change some (stepAux (program .testStride) none R₁.store) = _
    have hl : (R₁.store .stride).head? = none := by simp [R₁, Registers.store, hs, unary]
    simp only [program, stepAux.eq_2, hl, stepAux.eq_5, Option.isSome_none, stepAux_write, stepAux_jump]
    change some (cfg (Label.returnCount 0) (deposit [(.offset, true)] R₁.store)) = _
    congr 2
    funext k
    cases k <;> simp [R₁, Registers.store, visitedLeaf, deposit_apply, unary, List.replicate_succ]
  exact thenRun hDivide hVisit

private def prepNode (R : Registers) (k : ℕ) : Registers :=
  { R with width := k, stride := 0, scratch := 0, shift := (k - 1) / 3 }

private def prepareNodeRun (R : Registers) (k : ℕ) (hk : 0 < k)
    (hw : R.width = 7 * k) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0) :
    Run (cfg .enter R.store) (cfg (.emitGate 0) (prepNode R k).store) (4 * (k + 1)) := by
  let R₁ : Registers := {R with width := 0, stride := k}
  let R₂ : Registers := {R₁ with width := k, stride := 0, scratch := k}
  let R₃ : Registers := {R₂ with scratch := k - 1}
  have hDivide := fixedDivide .width 7 [(.stride, true)] .enter .testStride [] rfl
    (by decide) (by decide) R.store (7 * k) (by simp [Registers.store, hw])
  have hDStore : deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.store .width []) = R₁.store := by
    have hMul : (7 * k) / 7 = k := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (by decide)]
    rw [hMul]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, R₁, hst, unary]
  change Run (cfg .enter R.store) (cfg .testStride
    (deposit (List.replicate ((7 * k) / 7) [(.stride, true)]).flatten
      (Function.update R.store .width []))) ((7 * k) / 7 + 1) at hDivide
  rw [hDStore] at hDivide
  have hTest : Run (cfg .testStride R₁.store) (cfg .copyStride R₁.store) 1 := by
    apply oneStep
    change some (stepAux (program .testStride) none R₁.store) = _
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [program, stepAux, R₁, Registers.store, unary, List.replicate_succ, jump, cfg]
  have hCopy := sweepExecution program .stride (fun _ => [(.width, true), (.scratch, true)])
    .copyStride (onPop .scratch (fun _ => jump .makeShift) (jump .makeShift)) rfl (by decide) R₁.store
  have hCStore : deposit ((R₁.store .stride).flatMap (fun _ => [(.width, true), (.scratch, true)]))
      (Function.update R₁.store .stride []) = R₂.store := by
    simp only [R₁, Registers.store, unary, List.flatMap_replicate]
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, R₂, R₁, hsc, unary]
  rw [hCStore, stepAux_onPop] at hCopy
  have hScratch : R₂.store .scratch = true :: unary (k - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [Registers.store, R₂, unary, List.replicate_succ]
  have hSStore : Function.update R₂.store .scratch (unary (k - 1)) = R₃.store := by
    funext s
    cases s <;> rfl
  simp only [hScratch, stepAux_jump] at hCopy
  rw [hSStore] at hCopy
  have hShift := fixedDivide .scratch 3 [(.shift, true)] .makeShift (.emitGate 0) [] rfl
    (by decide) (by decide) R₃.store (k - 1) rfl
  have hShStore : deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.store .scratch []) = (prepNode R k).store := by
    funext s
    rw [deposit_replicate_apply]
    cases s <;> simp [Registers.store, prepNode, R₃, R₂, R₁, hsh, unary]
  change Run (cfg .makeShift R₃.store) (cfg (.emitGate 0)
    (deposit (List.replicate ((k - 1) / 3) [(.shift, true)]).flatten
      (Function.update R₃.store .scratch []))) ((k - 1) / 3 + 1) at hShift
  rw [hShStore] at hShift
  have h := thenRun (thenRun (thenRun hDivide hTest) hCopy) hShift
  simp only [R₁, Registers.store, unary, List.length_replicate] at h
  exact weaken h (by omega)

private def treeBudget (v T : ℕ) : ℕ := 1000 * (2 * 7 ^ v - 1) * (T + 1)

private def treeResult (R : Registers) (v : ℕ) : Registers :=
  { R with
    width := 0
    offset := R.offset + 7 ^ v
    circCode := (padEnc (compileBody v R.offset)).reverse ++ R.circCode }

private def childSeriesBody (v : ℕ) : ℕ → ℕ → Str
  | 0, _ => []
  | r + 1, o => compileBody v o ++ childSeriesBody v r (o + 7 ^ v)

private lemma childSeriesBody_ofFn (v r o : ℕ) :
    childSeriesBody v r o = (List.ofFn fun i : Fin r => compileBody v (o + i.val * 7 ^ v)).flatten := by
  induction r generalizing o with
  | zero => rfl
  | succ r ih =>
    simp only [childSeriesBody, List.ofFn_succ, List.flatten_cons, ih, Fin.val_zero, zero_mul, add_zero,
      Fin.val_succ, Nat.succ_mul]
    congr 2
    apply congrArg (fun f : Fin r → Str => List.ofFn f)
    funext i
    congr 1
    omega

private def seriesResult (R : Registers) (v r : ℕ) (tail : Str) : Registers :=
  { R with
    width := 0
    offset := R.offset + r * 7 ^ v
    frames := tail
    circCode := (padEnc (childSeriesBody v r R.offset)).reverse ++ R.circCode }

private def childSeriesRun (v T : ℕ)
    (runChild : ∀ (R : Registers), R.width = 7 ^ v → R.stride = 0 → R.scratch = 0 → R.shift = 0 →
      R.offset + 7 ^ v ≤ T → Run (cfg .enter R.store)
        (cfg (.returnCount 0) (treeResult R v).store) (treeBudget v T))
    (remaining : ℕ) (R : Registers) (tail : Str) (hRem : remaining < 7)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hf : R.frames = frame remaining (7 ^ v) tail) (hCap : R.offset + (remaining + 1) * 7 ^ v ≤ T) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (seriesResult R v (remaining + 1) tail).store)
      ((remaining + 1) * (treeBudget v T + 7 + 2 * (7 ^ v + 1))) := by
  have hDest : R.offset + 7 ^ v ≤ T := by
    rw [Nat.succ_mul] at hCap
    omega
  have hRun := runChild R hw hst hsc hsh hDest
  have hNext := resumeFrameRun (treeResult R v) remaining (7 ^ v) hRem tail hf rfl hsc
  cases remaining with
  | zero =>
    change Run (cfg (.returnCount 0) (treeResult R v).store)
      (cfg (.returnCount 0) (resumedNode (treeResult R v) 0 (7 ^ v) tail).store) _ at hNext
    have hResult : resumedNode (treeResult R v) 0 (7 ^ v) tail = seriesResult R v 1 tail := by
      simp [resumedNode, treeResult, seriesResult, childSeriesBody]
    rw [hResult] at hNext
    exact weaken (thenRun hRun hNext) (by omega)
  | succ remaining =>
    let next := resumedNode (treeResult R v) (remaining + 1) (7 ^ v) tail
    have hnWidth : next.width = 7 ^ v := by simp [next, resumedNode]
    have hnFrame : next.frames = frame remaining (7 ^ v) tail := by simp [next, resumedNode]
    have hnCap : next.offset + (remaining + 1) * 7 ^ v ≤ T := by
      simp only [next, resumedNode, treeResult]
      rw [Nat.succ_mul (remaining + 1)] at hCap
      omega
    change Run (cfg (.returnCount 0) (treeResult R v).store) (cfg .enter next.store) _ at hNext
    have hTail := childSeriesRun v T runChild remaining next tail (by omega) hnWidth hst hsc hsh hnFrame hnCap
    have hResult : seriesResult next v (remaining + 1) tail = seriesResult R v (remaining + 1 + 1) tail := by
      simp [next, resumedNode, treeResult, seriesResult, childSeriesBody, Nat.succ_mul, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm, List.reverse_append, padEnc_append, List.append_assoc]
    rw [hResult] at hTail
    have h := thenRun (thenRun hRun hNext) hTail
    refine weaken h ?_
    rw [Nat.succ_mul (remaining + 1)]
    omega

private lemma treeBudget_succ (v T : ℕ) :
    treeBudget (v + 1) T = 7 * treeBudget v T + 6000 * (T + 1) := by
  unfold treeBudget
  rw [pow_succ' 7 v]
  have hv : 0 < (7 : ℕ) ^ v := by positivity
  have he : 2 * (7 * 7 ^ v) - 1 = 7 * (2 * 7 ^ v - 1) + 6 := by omega
  rw [he]
  ring

private def treeRun (v T : ℕ) (R : Registers)
    (hw : R.width = 7 ^ v) (hst : R.stride = 0) (hsc : R.scratch = 0) (hsh : R.shift = 0)
    (hCap : R.offset + 7 ^ v ≤ T) :
    Run (cfg .enter R.store) (cfg (.returnCount 0) (treeResult R v).store) (treeBudget v T) := by
  induction v generalizing R with
  | zero =>
    have h := leafRun R hw hst
    have he : visitedLeaf R = treeResult R 0 := by simp [visitedLeaf, treeResult, compileBody, padEnc]
    rw [he] at h
    exact weaken h (by simp [treeBudget]; omega)
  | succ v ih =>
    let k := (7 : ℕ) ^ v
    let R₁ := prepNode R k
    let R₂ : Registers := { R₁ with circCode := (padEnc (gatesFrom R.offset k ((k - 1) / 3) 0)).reverse ++ R.circCode }
    let R₃ := pushedNode R₂
    have hk : 0 < k := by dsimp [k]; positivity
    have hw' : R.width = 7 * k := by rw [hw, pow_succ']
    have hEnter := prepareNodeRun R k hk hw' hst hsc hsh
    have hGates := gateRoundsRun 0 R₁.store R.offset k ((k - 1) / 3) rfl rfl rfl rfl
    rw [appendCircuit_store] at hGates
    change Run (cfg (.emitGate 0) R₁.store) (cfg .clearShift R₂.store)
      (18 * (4 * (R.offset + k + (k - 1) / 3) + 13)) at hGates
    have hFirst := closeNodeRun R₂ rfl
    have hCap' : R₃.offset + (6 + 1) * 7 ^ v ≤ T := by
      change R.offset + 7 * k ≤ T
      rwa [pow_succ'] at hCap
    have hSeries := childSeriesRun v T (fun S hw hst hsc hsh hcap => ih S hw hst hsc hsh hcap)
      6 R₃ R.frames (by decide) rfl rfl rfl rfl rfl hCap'
    have hEq : seriesResult R₃ v (6 + 1) R.frames = treeResult R (v + 1) := by
      simp [seriesResult, R₃, pushedNode, R₂, R₁, prepNode, treeResult, compileBody_cons,
        childSeriesBody_ofFn, padEnc_append, List.reverse_append, List.append_assoc,
        k, pow_succ' 7 v, hst, hsc, hsh]
    rw [hEq] at hSeries
    have hCombined := thenRun (thenRun (thenRun hEnter hGates) hFirst) hSeries
    refine weaken hCombined ?_
    rw [treeBudget_succ]
    change 4 * (k + 1) + 18 * (4 * (R.offset + k + (k - 1) / 3) + 13) +
      (((k - 1) / 3 + 1) + 2 * (k + 1)) +
      (7 * (treeBudget v T + 7 + 2 * (k + 1))) ≤ 7 * treeBudget v T + 6000 * (T + 1)
    change R.offset + 7 * k ≤ T at hCap'
    omega

private def traversedRoot (v : ℕ) : Registers :=
  { rootRec (7 ^ v) with
    width := 0
    offset := 7 ^ v
    circCode := (padEnc (compileBody v 0)).reverse ++ (rootRec (7 ^ v)).circCode }

private lemma traversedRoot_output (v : ℕ) :
    (closedFields (traversedRoot v).store).stk .output = compileEncoder (unary (7 ^ v)) := by
  rw [closedFields_output _ rfl]
  simp only [traversedRoot, rootRec, Registers.store, List.reverse_append, List.reverse_reverse]
  unfold compileEncoder
  rw [show (unary (7 ^ v)).length = 7 ^ v by simp [unary],
    Nat.log_pow (by decide : 1 < (7 : ℕ))]
  change selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (padEnc (encNat (3 * (7 ^ v - 1))) ++ padEnc (compileBody v 0)) ++ [false] =
    selfDelim (unary ((7 ^ v - 1) / 3)) ++
      (selfDelim (encNat (3 * (7 ^ v - 1)) ++ compileBody v 0) ++ [])
  simp [selfDelim, padEnc, List.append_assoc]

private theorem encoder_polytime_of_traversal
    (hInit : ∀ n : ℕ, 0 < n →
      Run (initial (unary n)) (cfg .enter (rootRec n).store) (4 * (n + 1)))
    (hTree : ∀ v : ℕ, 1 ≤ v →
      Run (cfg .enter (rootRec (7 ^ v)).store)
        (cfg (.returnCount 0) (traversedRoot v).store) (10000 * (7 ^ v + 1) ^ 2)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  let inp (v : {v : ℕ // 1 ≤ v}) := unary (7 ^ v.val)
  let out (v : {v : ℕ // 1 ≤ v}) := compileEncoder (inp v)
  have hClock : ∀ v : {v : ℕ // 1 ≤ v}, ∃ t ≤ ((inp v).length + 20000) ^ 3,
      ∃ cf : Config, (flip bind (TM2.step program))^[t + 1] (some (initial (inp v))) = some cf ∧
        cf.l = none ∧ cf.stk .output = out v := by
    intro v
    let n := 7 ^ v.val
    let S := (traversedRoot v.val).store
    have hn : 0 < n := by dsimp [n]; positivity
    have hStart := hInit n hn
    have hTraverse := hTree v.val v.property
    have hEnd := finishRootRun S rfl rfl
    have hRun := thenRun (thenRun hStart hTraverse) hEnd
    have hValue : (closedFields S).stk .output = out v := traversedRoot_output v.val
    have hSize : (out v).length ≤ 100 * (n + 1) ^ 2 := by
      simpa [out, inp, unary, n] using compileEncoder_length (inp v)
    have hSquare : n + 1 ≤ (n + 1) ^ 2 := by
      rw [pow_two]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n + 1) (Nat.le_add_left 1 n)
    have hBound : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + ((closedFields S).stk .output).length + 4 ≤
        11000 * (n + 1) ^ 2 := by
      rw [hValue]
      omega
    have hCompare : 11000 * (n + 1) ^ 2 ≤ (n + 20000) ^ 3 := by
      rw [pow_succ' (n + 20000) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hClockTime : 4 * (n + 1) + 10000 * (n + 1) ^ 2 + (((closedFields S).stk .output).length + 4) ≤
        ((inp v).length + 20000) ^ 3 := by
      change _ ≤ ((unary n).length + 20000) ^ 3
      rw [show (unary n).length = n by simp [unary]]
      exact (by simpa only [Nat.add_assoc] using hBound : _ ≤ 11000 * (n + 1) ^ 2).trans hCompare
    obtain ⟨t, hTime, hEval⟩ := runClockWitness (weaken hRun hClockTime) rfl rfl
    exact ⟨t, hTime, closedFields S, hEval, rfl, hValue⟩
  obtain ⟨f, hPoly, hEncode⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := Stack) (Γ := fun _ => Bool) .input .output program .start 20000 3 none
    (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro v
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, initial, cfg] using hClock v)
  exact ⟨f, hPoly, fun v hv => (hEncode ⟨v, hv⟩).trans (compileEncoder_correct v)⟩


/-- The explicit concatenated Steane encoder has a polynomial-time classical generator. -/
theorem _root_.QSampVerif.Steane.encoder_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
      f (unary (7 ^ v)) = tup [unary (encoderInput v).val, encCirc (encoder v)] := by
  apply encoder_polytime_of_traversal
  · intro n hn
    cases n with
    | zero => omega
    | succ m => exact weaken (initialRun m) (by omega)
  · intro v _
    let n := 7 ^ v
    let R := rootRec n
    have h := treeRun v n R rfl rfl rfl rfl (by simp [R, rootRec, n])
    have hResult : treeResult R v = traversedRoot v := by
      simp [R, n, treeResult, traversedRoot, rootRec]
    rw [hResult] at h
    apply weaken h
    change 1000 * (2 * n - 1) * (n + 1) ≤ 10000 * (n + 1) ^ 2
    calc
      _ ≤ 2000 * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [Nat.mul_assoc, ← pow_two]; omega

end QSampVerif.Steane.CompilerMachine

open QSampVerif QAlgorithms QAlgorithms.Complexity QAlgorithms.Stabilizer

/-- Exact proof of the published concatenated Steane code milestone. -/
theorem solution :
    ∃ (Sx Sz : (v : ℕ) → Submodule (ZMod 2) (Fin (7 ^ v) → ZMod 2))
      (enc : (v : ℕ) → Layered (7 ^ v)) (inWire : (v : ℕ) → Fin (7 ^ v)),
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v →
        f (unary (7 ^ v)) = tup [unary (inWire v).val, encCirc (enc v)]) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v → ∀ c : Fin (7 ^ v) → ZMod 2,
        f (tup [unary v, wordStr c]) = encOptBool (strictDecZ (Sz v) c)) ∧
      (∃ f : Str → Str, PolyTimeComputable f ∧ ∀ v : ℕ, 1 ≤ v → ∀ c : Fin (7 ^ v) → ZMod 2,
        f (tup [unary v, wordStr c]) = encOptBool (strictDecX (Sx v) c)) ∧
      ∀ v : ℕ, 1 ≤ v →
        IsStabilizerGroup (cssGroup (Sx v) (Sz v)) ∧
        Module.finrank ℂ (stabilizedSpace (cssGroup (Sx v) (Sz v))) = 2 ^ 1 ∧
        IsLeast (codeDistanceSet (cssGroup (Sx v) (Sz v))) (3 ^ v) ∧
        (∀ b : Bool,
          encodedState (enc v) (inWire v) b ∈ stabilizedSpace (cssGroup (Sx v) (Sz v)) ∧
          ‖encodedState (enc v) (inWire v) b‖ = 1) ∧
        inner ℂ (encodedState (enc v) (inWire v) false) (encodedState (enc v) (inWire v) true) = 0 ∧
        (∀ b : Bool, act (allPauli (7 ^ v) Pauli.X) (encodedState (enc v) (inWire v) b) =
          encodedState (enc v) (inWire v) (!b)) ∧
        (∀ b : Bool, act (allPauli (7 ^ v) Pauli.Z) (encodedState (enc v) (inWire v) b) =
          (if b then (-1 : ℂ) else 1) • encodedState (enc v) (inWire v) b) ∧
        (∀ a b : Bool, act (transversalCNOT (7 ^ v))
            (tensorVec (encodedState (enc v) (inWire v) a) (encodedState (enc v) (inWire v) b)) =
          tensorVec (encodedState (enc v) (inWire v) a)
            (encodedState (enc v) (inWire v) (xor a b))) := by
  have hEncoder := Steane.encoder_polytime
  obtain ⟨f, hPoly, hf⟩ := Steane.strictDecoder_polytime
  refine ⟨Steane.checks, Steane.checks, Steane.encoder, Steane.encoderInput, hEncoder,
    ⟨f, hPoly, fun v _ c => (hf v c).1⟩,
    ⟨f, hPoly, fun v _ c => (hf v c).2⟩, ?_⟩
  intro v hv
  refine ⟨CSS.steane_isStabilizerGroup v, CSS.steane_codespace_dimension v, CSS.steane_distance v,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [Steane.encoder_correct v hv]
    exact ⟨CSS.logicalState_mem v b, CSS.logicalState_norm v b⟩
  · simpa only [Steane.encoder_correct v hv] using CSS.logicalState_orthogonal v
  · intro b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_X v b
  · intro b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_Z v b
  · intro a b
    simpa only [Steane.encoder_correct v hv] using CSS.logicalState_CNOT v a b
