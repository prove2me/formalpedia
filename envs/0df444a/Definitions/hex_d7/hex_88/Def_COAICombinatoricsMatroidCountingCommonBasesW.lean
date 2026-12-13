-- Prove2me | Definitions.hex_d7.hex_88.Def_COAICombinatoricsMatroidCountingCommonBasesW
-- name    : COAICombinatoricsMatroidCountingCommonBasesW
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T02:41:39.193193+00:00
-- url     : https://prove2.me/theorems/d788e6a3-5215-5919-984a-34a98fc28210
-- title:
--   Contingency COAICombinatoricsMatroidCountingCommonBasesW
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap). CommonBases chunk W (tactic macros expanded).

import Mathlib

namespace OAI

namespace CommonBasesFPRAS

namespace OAI

namespace CommonBasesFPRAS

section

abbrev IndependenceOracle (n : ℕ) := Bool → (Fin n → Bool) → Bool

def ExactOracles {n : ℕ} (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) : Prop :=
  ∀ (which : Bool) (A : Fin n → Bool),
    O which A = true ↔ (if which then M₂ else M₁).Indep {i | A i = true}

noncomputable def commonBaseCount {n : ℕ} (M₁ M₂ : Matroid (Fin n)) : ℕ :=
  Nat.card {A : Finset (Fin n) // M₁.IsBase (A : Set (Fin n)) ∧
    M₂.IsBase (A : Set (Fin n))}

inductive Instruction (k s : ℕ) where
  | push (register : Fin (k + 8)) (bit : Bool) (next : Fin (s + 1))
  | pop (register : Fin (k + 8)) (empty zero one : Fin (s + 1))
  | coin (zero one : Fin (s + 1))
  | query (which : Bool) (register : Fin (k + 8)) (no yes : Fin (s + 1))
  | halt

def Program (k s : ℕ) := Fin (s + 1) → Instruction k s

def binaryValue : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * binaryValue l

structure MachineConfig (k s : ℕ) where
  registers : Fin (k + 8) → List Bool
  control : Fin (s + 1)
  output : Option ℚ := none
  oracleCalls : ℕ := 0
  bitOperations : ℕ := 0

def inputLength (n r : ℕ) (ε δ : ℚ) : ℕ :=
  6 + n.bits.length + r.bits.length + ε.num.natAbs.bits.length + ε.den.bits.length +
    δ.num.natAbs.bits.length + δ.den.bits.length

def initialConfig (k s n r : ℕ) (ε δ : ℚ) : MachineConfig k s where
  registers := fun i => match i.val with
    | 0 => n.bits
    | 1 => r.bits
    | 2 => ε.num.natAbs.bits
    | 3 => ε.den.bits
    | 4 => δ.num.natAbs.bits
    | 5 => δ.den.bits
    | _ => []
  control := 0

def machineStep {k s n : ℕ} (P : Program k s) (O : IndependenceOracle n)
    (randomBit : Bool) (c : MachineConfig k s) : MachineConfig k s :=
  if c.output.isSome then c else
  match P c.control with
  | .push i b next =>
    { c with
      registers := Function.update c.registers i (b :: c.registers i)
      control := next
      bitOperations := c.bitOperations + 1 }
  | .pop i empty zero one =>
    match c.registers i with
    | [] => { c with
      control := empty
      bitOperations := c.bitOperations + 1 }
    | b :: l =>
      { c with
      registers := Function.update c.registers i l
      control := if b then one else zero
      bitOperations := c.bitOperations + 1 }
  | .coin zero one =>
    { c with
      control := if randomBit then one else zero
      bitOperations := c.bitOperations + 1 }
  | .query which i no yes =>
    if (c.registers i).length = n then
      { c with
      control := if O which (fun j => (c.registers i)[j.val]?.getD false)
          then yes else no
      oracleCalls := c.oracleCalls + 1
      bitOperations := c.bitOperations + (c.registers i).length + n + 1 }
    else
      { c with
      output := some 0
      bitOperations := c.bitOperations + (c.registers i).length + n + 1 }
  | .halt =>
    { c with
      output := some ((binaryValue (c.registers ⟨6, by omega⟩) : ℚ) /
        (binaryValue (c.registers ⟨7, by omega⟩) : ℚ))
      bitOperations := c.bitOperations + (c.registers ⟨6, by omega⟩).length +
        (c.registers ⟨7, by omega⟩).length + 1 }

def execution {k s n : ℕ} (P : Program k s) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) : ℕ → MachineConfig k s
  | 0 => c
  | t + 1 => machineStep P O (bits t) (execution P O c bits t)

def finiteBits {B : ℕ} (bits : Fin B → Bool) (t : ℕ) : Bool :=
  if h : t < B then bits ⟨t, h⟩ else false

def relativeAccuracy (ε : ℚ) (Z : ℕ) (z : ℚ) : Prop :=
  (1-ε)*(Z:ℚ)≤z ∧ z≤(1+ε)*(Z:ℚ)

def resourceBound (C d n r : ℕ) (ε δ : ℚ) : ℕ :=
  C * (1 + n + inputLength n r ε δ + ⌈ε⁻¹⌉₊ + Nat.clog 2 ⌈δ⁻¹⌉₊) ^ d

def MainTheorem : Prop :=
  ∃ (k s : ℕ) (P : Program k s) (C d : ℕ), 0 < C ∧
    ∀ (n r : ℕ) (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
      (ε δ : ℚ),
      M₁.E = Set.univ → M₂.E = Set.univ →
      M₁.eRank = (r : ℕ∞) → M₂.eRank = (r : ℕ∞) →
      ExactOracles M₁ M₂ O → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      let B := resourceBound C d n r ε δ
      let Z := commonBaseCount M₁ M₂
      (∀ bits : ℕ → Bool,
        let out := execution P O (initialConfig k s n r ε δ) bits B
        out.output.isSome ∧ out.oracleCalls ≤ B ∧ out.bitOperations ≤ B ∧
        ∀ z, out.output = some z → 0 ≤ z ∧ (Z = 0 → z = 0)) ∧
      (1 - δ) * (2 : ℚ) ^ B ≤
        (Nat.card {bits : Fin B → Bool //
          ∃ z, (execution P O (initialConfig k s n r ε δ) (finiteBits bits) B).output
            = some z ∧ relativeAccuracy ε Z z} : ℚ)

section
open scoped RealInnerProductSpace BigOperators Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def OnePositive (B : LinearMap.BilinForm ℝ V) : Prop :=
  ∀ e, 0 < B e e → ∀ v, B v e = 0 → B v v ≤ 0

theorem onePositive_of_nonpositive_kernel (B : LinearMap.BilinForm ℝ V)
    (hsymm : B.IsSymm) (L : V →ₗ[ℝ] ℝ)
    (hker : ∀ v, L v = 0 → B v v ≤ 0) : OnePositive B := by
  intro e he v hve
  by_contra hv
  have hvpos : 0 < B v v := lt_of_not_ge hv
  have hLe : L e ≠ 0 := by
    intro h
    exact (not_le_of_gt he) (hker e h)
  have hev : B e v = 0 := by rw [hsymm.eq e v, hve]
  have hz : L ((L e) • v - (L v) • e) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring
  have hq := hker ((L e) • v - (L v) • e) hz
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hve, hev, mul_zero, sub_zero] at hq
  have hLe2 : 0 < (L e)^2 := sq_pos_of_ne_zero hLe
  have hn : 0 ≤ (L v)^2 * B e e := mul_nonneg (sq_nonneg _) (le_of_lt he)
  have hp : 0 < (L e)^2 * B v v := mul_pos hLe2 hvpos
  nlinarith

section Spectral
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem spectral_kernel_nonpositive (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (w : E)
    (hlocal : ∀ v, ⟪v, T v⟫ ≤ ⟪T v, T v⟫)
    (hcon : ∀ v, ⟪v, T v⟫ ≤ ⟪v, v⟫)
    (heq : ∀ v, ⟪v, T v⟫ = ⟪v, v⟫ → ∃ a : ℝ, v = a • w)
    (v : E) (hv : ⟪w,v⟫ = 0) : ⟪v, T v⟫ ≤ 0 := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  have heigen : ∀ i, T (b i) = ev i • b i := hT.apply_eigenvectorBasis rfl
  have hunit : ∀ i, ⟪b i, b i⟫ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    norm_num
  have hpos : ∀ i, 0 < ev i → b.repr v i = 0 := by
    intro i hi
    have hl := hlocal (b i)
    have hc := hcon (b i)
    rw [heigen i] at hl hc
    simp only [inner_smul_left, inner_smul_right, hunit, conj_trivial, mul_one] at hl hc
    have he : ev i = 1 := by nlinarith
    have he' : ⟪b i, T (b i)⟫ = ⟪b i, b i⟫ := by rw [heigen i, he, one_smul]
    obtain ⟨a, ha⟩ := heq (b i) he'
    rw [b.repr_apply_apply, ha, inner_smul_left, hv]
    simp
  rw [← b.repr.inner_map_map v (T v)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_nonpos
  intro i _
  have ht : b.repr (T v) i = ev i * b.repr v i :=
    hT.eigenvectorBasis_apply_self_apply rfl v i
  rw [ht]
  by_cases h : 0 < ev i
  · simp [hpos i h]
  · have hn : ev i ≤ 0 := le_of_not_gt h
    nlinarith [sq_nonneg (b.repr v i)]

end Spectral
section PositiveMatrix
variable {ι : Type*} [Fintype ι] [sectionInstance7 : DecidableEq ι]

theorem matrix_bilin_symm (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i) :
    A.toBilin'.IsSymm := by
  constructor
  intro x y
  simp only [Matrix.toBilin'_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hA j i]
  ring

def weightedSumLinear (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, a i * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

omit sectionInstance7 in
lemma dirichlet_identity [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i)
    (r : ι → ℝ) :
    (∑ i, ∑ j, A i j * (r i-r j)^2) =
      2*(∑ i, (∑ j, A i j)*(r i)^2) - 2*(∑ i, ∑ j, r i*A i j*r j) := by
  have hfirst : (∑ i, ∑ j, A i j*(r i)^2) = ∑ i, (∑ j, A i j)*(r i)^2 := by
    simp only [Finset.sum_mul]
  have hsecond : (∑ i, ∑ j, A i j*(r j)^2) = ∑ i, (∑ j, A i j)*(r i)^2 := by
    rw [Finset.sum_comm]
    simp_rw [hA]
    exact hfirst
  calc
    _ = ∑ i, ∑ j, (A i j*(r i)^2 + A i j*(r j)^2 - 2*(r i*A i j*r j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hfirst, hsecond]
      ring

lemma eigen_dirichlet (A : Matrix ι ι ℝ) (hA : ∀ i j, A i j = A j i)
    (w v : ι → ℝ) (hw : ∀ i, 0 < w i) (he : A *ᵥ w = w) :
    (∑ i, ∑ j, A i j*w i*w j*(v i/w i-v j/w j)^2) =
      2 * ((∑ i, (v i)^2) - A.toBilin' v v) := by
  have hs : ∀ i j, A i j*w i*w j = A j i*w j*w i := by
    intro i j; rw [hA i j]; ring
  rw [dirichlet_identity (fun i j => A i j*w i*w j) hs (fun i => v i/w i)]
  have hrows : ∀ i, (∑ j, A i j*w i*w j)*(v i/w i)^2 = (v i)^2 := by
    intro i
    have he' : (∑ j, A i j*w j) = w i := congr_fun he i
    have hsum : (∑ j, A i j*w i*w j) = w i*(∑ j, A i j*w j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum, he']
    field_simp [ne_of_gt (hw i)]
  have hquad : (∑ i, ∑ j, (v i/w i)*(A i j*w i*w j)*(v j/w j)) = A.toBilin' v v := by
    rw [Matrix.toBilin'_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt (hw i), ne_of_gt (hw j)]
  simp_rw [hrows]
  rw [hquad]
  ring

lemma positive_eigen_contraction (A : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hpos : ∀ i j, 0 ≤ A i j)
    (w v : ι → ℝ) (hw : ∀ i, 0 < w i) (he : A *ᵥ w = w) :
    A.toBilin' v v ≤ ∑ i, (v i)^2 := by
  have hd := eigen_dirichlet A hA w v hw he
  have hn : 0 ≤ ∑ i, ∑ j, A i j*w i*w j*(v i/w i-v j/w j)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hpos i j) (hw i).le) (hw j).le) (sq_nonneg _)
  linarith

lemma positive_eigen_equality [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hnonneg : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ i j, i ≠ j → 0 < A i j)
    (w v : ι → ℝ) (hw : ∀ i, 0 < w i) (he : A *ᵥ w = w)
    (heq : A.toBilin' v v = ∑ i, (v i)^2) : ∃ a : ℝ, v = a • w := by
  classical
  let k : ι := Classical.choice ‹Nonempty ι›
  have hd := eigen_dirichlet A hA w v hw he
  rw [heq, sub_self, mul_zero] at hd
  have hn : ∀ i j, 0 ≤ A i j*w i*w j*(v i/w i-v j/w j)^2 := by
    intro i j
    exact mul_nonneg (mul_nonneg (mul_nonneg (hnonneg i j) (hw i).le) (hw j).le) (sq_nonneg _)
  have h0 : ∀ i j, A i j*w i*w j*(v i/w i-v j/w j)^2 = 0 := by
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ => hn i j)).mp hd
    intro i j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn i j)).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  refine ⟨v k/w k, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst i
    field_simp [ne_of_gt (hw k)]
  · have hm : A i k*w i*w k ≠ 0 := ne_of_gt (mul_pos (mul_pos (hpos i k hik) (hw i)) (hw k))
    have hz : (v i/w i-v k/w k)^2 = 0 := (mul_eq_zero.mp (h0 i k)).resolve_left hm
    have hh : v i/w i = v k/w k := sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact (div_eq_iff (ne_of_gt (hw i))).mp hh

lemma euclidean_inner_matrix (A : Matrix ι ι ℝ) (v w : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin w⟫ = A.toBilin' (WithLp.ofLp v) (WithLp.ofLp w) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.toBilin'_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit sectionInstance7 in
lemma euclidean_normsq [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    ⟪v,v⟫ = ∑ i, (WithLp.ofLp v i)^2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pow_two]

theorem matrix_signature_of_squared [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hnonneg : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ i j, i ≠ j → 0 < A i j)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (he : A *ᵥ w = w)
    (hlocal : ∀ v, A.toBilin' v v ≤ ∑ i, ((A *ᵥ v) i)^2) :
    OnePositive A.toBilin' := by
  have hsym : A.toEuclideanLin.IsSymmetric := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
    ext i j
    simpa using hA j i
  refine onePositive_of_nonpositive_kernel _ (matrix_bilin_symm A hA)
    (weightedSumLinear w) ?_
  intro v hv
  change (∑ i, w i * v i) = 0 at hv
  have hn := spectral_kernel_nonpositive A.toEuclideanLin hsym (WithLp.toLp 2 w)
    (fun v => ?_) (fun v => ?_) (fun v hv => ?_) (WithLp.toLp 2 v) ?_
  · simpa only [euclidean_inner_matrix, WithLp.ofLp_toLp] using hn
  · rw [euclidean_inner_matrix, euclidean_normsq]
    exact hlocal _
  · rw [euclidean_inner_matrix, euclidean_normsq]
    exact positive_eigen_contraction A hA hnonneg w _ hw he
  · rw [euclidean_inner_matrix, euclidean_normsq] at hv
    obtain ⟨a, ha⟩ := positive_eigen_equality A hA hnonneg hpos w _ hw he hv
    refine ⟨a, ?_⟩
    exact WithLp.ofLp_injective 2 ha
  · simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hv

def diagonalScale (A : Matrix ι ι ℝ) (s : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => s i * A i j * s j

lemma diagonalScale_bilin (A : Matrix ι ι ℝ) (s u v : ι → ℝ) :
    (diagonalScale A s).toBilin' u v =
      A.toBilin' (fun i => s i*u i) (fun i => s i*v i) := by
  simp only [Matrix.toBilin'_apply, diagonalScale]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit sectionInstance7 in
lemma diagonalScale_mulVec [DecidableEq ι] (A : Matrix ι ι ℝ) (s v : ι → ℝ) (i : ι) :
    (diagonalScale A s *ᵥ v) i = s i * (A *ᵥ (fun j => s j*v j)) i := by
  simp only [Matrix.mulVec, dotProduct, diagonalScale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma onePositive_unscale (A : Matrix ι ι ℝ) (s : ι → ℝ) (hs : ∀ i, s i ≠ 0)
    (h : OnePositive (diagonalScale A s).toBilin') : OnePositive A.toBilin' := by
  have hf : ∀ v : ι → ℝ, (fun i => s i * (v i / s i)) = v := by
    intro v; ext i; field_simp [hs i]
  intro e he v hv
  have hep : 0 < (diagonalScale A s).toBilin' (fun i => e i/s i) (fun i => e i/s i) := by
    simpa [diagonalScale_bilin, hf] using he
  have hvp : (diagonalScale A s).toBilin' (fun i => v i/s i) (fun i => e i/s i) = 0 := by
    simpa [diagonalScale_bilin, hf] using hv
  simpa [diagonalScale_bilin, hf] using h _ hep _ hvp

theorem signature_of_local_bound [Nonempty ι] (A : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hnonneg : ∀ i j, 0 ≤ A i j)
    (hpos : ∀ i j, i ≠ j → 0 < A i j)
    (x s : ι → ℝ) (hx : ∀ i, 0 < x i) (hs : ∀ i, 0 < s i)
    (hsx : ∀ i, (s i)^2*(A*ᵥx) i = x i)
    (hlocal : ∀ v, A.toBilin' v v ≤ ∑ i, (s i)^2*((A *ᵥ v) i)^2) :
    OnePositive A.toBilin' := by
  let B := diagonalScale A s
  have hB : ∀ i j, B i j = B j i := by
    intro i j; dsimp [B, diagonalScale]; rw [hA i j]; ring
  have hBn : ∀ i j, 0 ≤ B i j := by
    intro i j; exact mul_nonneg (mul_nonneg (hs i).le (hnonneg i j)) (hs j).le
  have hBp : ∀ i j, i ≠ j → 0 < B i j := by
    intro i j hij; exact mul_pos (mul_pos (hs i) (hpos i j hij)) (hs j)
  let w : ι → ℝ := fun i => x i/s i
  have hw : ∀ i, 0 < w i := fun i => div_pos (hx i) (hs i)
  have hsw : (fun j => s j * w j) = x := by
    ext j; dsimp [w]; field_simp [ne_of_gt (hs j)]
  have he : B *ᵥ w = w := by
    ext i
    rw [diagonalScale_mulVec, hsw]
    dsimp [w]
    apply (eq_div_iff (ne_of_gt (hs i))).mpr
    nlinarith [hsx i]
  have hl : ∀ v, B.toBilin' v v ≤ ∑ i, ((B *ᵥ v) i)^2 := by
    intro v
    change (diagonalScale A s).toBilin' v v ≤ _
    dsimp only [B]
    rw [diagonalScale_bilin]
    simp_rw [diagonalScale_mulVec, mul_pow]
    exact hlocal _
  exact onePositive_unscale A s (fun i => ne_of_gt (hs i))
    (matrix_signature_of_squared B hB hBn hBp w hw he hl)

lemma onePositive_quadratic_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : OnePositive B) (hS : B.IsSymm)
    (e v : V) (he : 0 < B e e) : B v v ≤ (B v e)^2 / B e e := by
  have hz : B ((B e e) • v - (B v e) • e) e = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hn := hB e he ((B e e) • v - (B v e) • e) hz
  have hev : B e v = B v e := hS.eq e v
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hev] at hn
  apply (le_div_iff₀ he).mpr
  have hf : B e e * (B v v * B e e - (B v e)^2) ≤ 0 := by nlinarith [hn]
  have hle : B v v * B e e - (B v e)^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hf he
  linarith

def cubicContraction (C : ι → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  fun j k => ∑ i, x i*C i j k

omit sectionInstance7 in
lemma cubicContraction_symm [DecidableEq ι] (C : ι → Matrix ι ι ℝ)
    (hC : ∀ i j k, C i j k = C i k j) (x : ι → ℝ) :
    ∀ j k, cubicContraction C x j k = cubicContraction C x k j := by
  intro j k
  simp only [cubicContraction, hC]

lemma cubicContraction_bilin (C : ι → Matrix ι ι ℝ) (x v : ι → ℝ) :
    (cubicContraction C x).toBilin' v v = ∑ i, x i*(C i).toBilin' v v := by
  calc
    _ = ∑ j, ∑ k, ∑ i, v j * x i * C i j k * v k := by
      simp only [Matrix.toBilin'_apply, cubicContraction, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∑ j, ∑ i, ∑ k, v j * x i * C i j k * v k :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, v j * x i * C i j k * v k := Finset.sum_comm
    _ = _ := by
      simp only [Matrix.toBilin'_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring

lemma cubicContraction_row (C : ι → Matrix ι ι ℝ)
    (hC : ∀ i j k, C i j k = C j i k) (x v : ι → ℝ) (i : ι) :
    (C i).toBilin' x v = (cubicContraction C x *ᵥ v) i := by
  simp only [Matrix.toBilin'_apply, Matrix.mulVec, dotProduct, cubicContraction,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hC i k j]

theorem cubic_local_estimate (C : ι → Matrix ι ι ℝ)
    (hCs : ∀ i j k, C i j k = C i k j)
    (hCt : ∀ i j k, C i j k = C j i k)
    (hC : ∀ i, OnePositive (C i).toBilin')
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hCx : ∀ i, 0 < (C i).toBilin' x x) (v : ι → ℝ) :
    (cubicContraction C x).toBilin' v v ≤
      ∑ i, x i * ((cubicContraction C x *ᵥv) i)^2 / (cubicContraction C x *ᵥx) i := by
  rw [cubicContraction_bilin]
  apply Finset.sum_le_sum
  intro i _
  have hS := matrix_bilin_symm (C i) (hCs i)
  have hl := mul_le_mul_of_nonneg_left
    (onePositive_quadratic_bound (C i).toBilin' (hC i) hS x v (hCx i)) (hx i)
  rw [hS.eq v x, cubicContraction_row C hCt x v i,
    cubicContraction_row C hCt x x i, ← mul_div_assoc] at hl
  exact hl

theorem cubic_signature [Nonempty ι] (C : ι → Matrix ι ι ℝ)
    (hCs : ∀ i j k, C i j k = C i k j)
    (hCt : ∀ i j k, C i j k = C j i k)
    (hC : ∀ i, OnePositive (C i).toBilin')
    (x : ι → ℝ) (hx : ∀ i, 0 < x i)
    (hCx : ∀ i, 0 < (C i).toBilin' x x)
    (hCn : ∀ j k, 0 ≤ cubicContraction C x j k)
    (hCp : ∀ j k, j ≠ k → 0 < cubicContraction C x j k) :
    OnePositive (cubicContraction C x).toBilin' := by
  let A := cubicContraction C x
  have hy : ∀ i, 0 < (A*ᵥx) i := by
    intro i
    rw [← cubicContraction_row C hCt x x i]
    exact hCx i
  let s : ι → ℝ := fun i => Real.sqrt (x i/(A*ᵥx) i)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (div_pos (hx i) (hy i))
  have hs2 : ∀ i, (s i)^2 = x i/(A*ᵥx) i := fun i =>
    Real.sq_sqrt (le_of_lt (div_pos (hx i) (hy i)))
  apply signature_of_local_bound A (cubicContraction_symm C hCs x) hCn hCp x s hx hs
  · intro i
    rw [hs2]
    field_simp [ne_of_gt (hy i)]
  intro v
  have hl := cubic_local_estimate C hCs hCt hC x (fun i => (hx i).le) hCx v
  refine hl.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [hs2]
  ring

end PositiveMatrix

section RawSignature
open scoped BigOperators Classical
variable {ι : Type*} [sectionInstance8 : Fintype ι] [sectionInstance9 : DecidableEq ι]

noncomputable def rankWeight (M : Matroid ι) (q : ℝ) (A : Set ι) : ℝ :=
  (q⁻¹) ^ (M.eRk A).toNat

noncomputable def rawHessian (M : Matroid ι) (q : ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else rankWeight M q {i,j}

omit sectionInstance8 sectionInstance9 in
lemma eRk_insert_of_mem_closure' [Fintype ι] [DecidableEq ι] (M : Matroid ι) (i : ι) (X : Set ι)
    (hi : i ∈ M.closure X) : M.eRk (insert i X) = M.eRk X := by
  rw [← M.eRk_insert_closure_eq, Set.insert_eq_of_mem hi, M.eRk_closure_eq]

lemma pair_rank_of_loop (M : Matroid ι) (i j : ι) (hi : M.IsLoop i) :
    M.eRk {i,j} = M.eRk {j} :=
  eRk_insert_of_mem_closure' M i {j} (hi.mem_closure _)

lemma pair_rank_parallel (M : Matroid ι) (i j : ι) (hi : M.IsNonloop i) (hj : M.IsNonloop j)
    (hc : M.closure {i} = M.closure {j}) : M.eRk {i,j} = 1 := by
  rw [eRk_insert_of_mem_closure' M i {j}, hj.eRk_eq]
  rw [← hc]
  exact M.mem_closure_self i hi.mem_ground

omit sectionInstance8 sectionInstance9 in
lemma pair_rank_nonparallel [Fintype ι] [DecidableEq ι] (M : Matroid ι) (i j : ι) (hi : M.IsNonloop i)
    (hj : M.IsNonloop j) (hc : M.closure {i} ≠ M.closure {j}) :
    M.eRk {i,j} = 2 := by
  have hn : i ∉ M.closure {j} := fun h => hc (hi.closure_eq_of_mem_closure h)
  rw [M.eRk_insert_eq_add_one ⟨hi.mem_ground, hn⟩, hj.eRk_eq]
  norm_num

noncomputable def rawPositive (M : Matroid ι) (q : ℝ) (i : ι) : ℝ :=
  if M.IsNonloop i then q⁻¹ else 1

noncomputable def parallelIndicator (M : Matroid ι) (C : Set ι) (i : ι) : ℝ :=
  if M.IsNonloop i ∧ M.closure {i} = C then 1 else 0

omit sectionInstance9 in
lemma parallel_gram [DecidableEq ι] (M : Matroid ι) (i j : ι) :
    (∑ C : Set ι, parallelIndicator M C i * parallelIndicator M C j) =
    if M.IsNonloop i ∧ M.IsNonloop j ∧ M.closure {i} = M.closure {j}
      then 1 else 0 := by
  classical
  by_cases hi : M.IsNonloop i <;> by_cases hj : M.IsNonloop j
  · simp [parallelIndicator, hi, hj, Finset.sum_ite_eq', eq_comm]
  · simp [parallelIndicator, hi, hj]
  · simp [parallelIndicator, hi, hj]
  · simp [parallelIndicator, hi, hj]

lemma rawHessian_decomposition (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (i j : ι) :
    rawHessian M q i j = rawPositive M q i * rawPositive M q j -
      (if i = j then rawPositive M q i else 0) -
      (q⁻¹^2-q⁻¹) * ∑ C : Set ι, parallelIndicator M C i * parallelIndicator M C j := by
  classical
  have hground : ∀ i, i ∈ M.E := by simp [hE]
  rw [parallel_gram]
  by_cases hij : i = j
  · subst j
    by_cases hi : M.IsNonloop i <;> simp [rawHessian, rawPositive, hi] ; ring
  · have hij' : j ≠ i := Ne.symm hij
    simp only [rawHessian, if_neg hij]
    by_cases hi : M.IsNonloop i <;> by_cases hj : M.IsNonloop j
    · by_cases hc : M.closure {i} = M.closure {j}
      · rw [rankWeight, pair_rank_parallel M i j hi hj hc]
        simp [rawPositive, hi, hj, hc]
        ring
      · rw [rankWeight, pair_rank_nonparallel M i j hi hj hc]
        simp [rawPositive, hi, hj, hc]
        ring
    · have hloop : M.IsLoop j := (M.not_isNonloop_iff (hground j)).mp hj
      rw [rankWeight, Set.pair_comm i j, pair_rank_of_loop M j i hloop, hi.eRk_eq]
      simp [rawPositive, hi, hj]
    · have hloop : M.IsLoop i := (M.not_isNonloop_iff (hground i)).mp hi
      rw [rankWeight, pair_rank_of_loop M i j hloop, hj.eRk_eq]
      simp [rawPositive, hi, hj]
    · have hli : M.IsLoop i := (M.not_isNonloop_iff (hground i)).mp hi
      have hlj : M.IsLoop j := (M.not_isNonloop_iff (hground j)).mp hj
      rw [rankWeight, pair_rank_of_loop M i j hli, hlj.eRk_eq]
      simp [rawPositive, hi, hj]

omit sectionInstance9 in
lemma sum_rankone [DecidableEq ι] (a v : ι → ℝ) :
    (∑ i, ∑ j, v i * (a i * a j) * v j) = (∑ i, a i * v i)^2 := by
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_diagonal (a v : ι → ℝ) :
    (∑ i, ∑ j, v i * (if i = j then a i else 0) * v j) =
      ∑ i, a i * (v i)^2 := by
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sum_gram {κ : Type*} [Fintype κ] (p : κ → ι → ℝ) (v : ι → ℝ) :
    (∑ i, ∑ j, v i * (∑ c, p c i * p c j) * v j) =
      ∑ c, (∑ i, p c i * v i)^2 := by
  calc
    _ = ∑ i, ∑ j, ∑ c, v i * (p c i * p c j) * v j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i, ∑ c, ∑ j, v i * (p c i * p c j) * v j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ i, ∑ j, v i * (p c i * p c j) * v j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => sum_rankone (p c) v

lemma rawHessian_eval (M : Matroid ι) (hE : M.E = Set.univ) (q : ℝ) (v : ι → ℝ) :
    (rawHessian M q).toBilin' v v =
      (∑ i, rawPositive M q i * v i)^2 -
      (∑ i, rawPositive M q i * (v i)^2) -
      (q⁻¹^2-q⁻¹) * ∑ C : Set ι, (∑ i, parallelIndicator M C i * v i)^2 := by
  simp only [Matrix.toBilin'_apply, rawHessian_decomposition M hE]
  generalize hc : q⁻¹^2-q⁻¹ = c
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [sum_rankone, sum_diagonal]
  congr 1
  rw [← sum_gram]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  ring

theorem raw_matroid_signature (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) : OnePositive (rawHessian M q).toBilin' := by
  refine onePositive_of_nonpositive_kernel _ ?_ (weightedSumLinear (rawPositive M q)) ?_
  · apply matrix_bilin_symm
    intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [rawHessian, hij, Ne.symm hij, Set.pair_comm i j]
  intro v hv
  change (∑ i, rawPositive M q i * v i) = 0 at hv
  rw [rawHessian_eval M hE q v, hv, zero_pow (by decide), zero_sub]
  have hp : ∀ i, 0 ≤ rawPositive M q i := by
    intro i
    simp only [rawPositive]
    split_ifs <;> positivity
  have hd : 0 ≤ ∑ i, rawPositive M q i * (v i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hi : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr hq1
  have hc : 0 ≤ q⁻¹^2-q⁻¹ := by nlinarith
  have hg : 0 ≤ (q⁻¹^2-q⁻¹) * ∑ C : Set ι, (∑ i, parallelIndicator M C i * v i)^2 :=
    mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

end RawSignature
section MatroidFaces
open scoped Matroid BigOperators Classical
variable {ι : Type*} [sectionInstance10 : Fintype ι] [sectionInstance11 : DecidableEq ι]

omit sectionInstance10 sectionInstance11 in
lemma contract_eRk_add [Fintype ι] [DecidableEq ι] (M : Matroid ι) (A X : Set ι)
    (hA : A ⊆ M.E) (hX : X ⊆ (M ／ A).E) :
    (M ／ A).eRk X + M.eRk A = M.eRk (X ∪ A) := by
  obtain ⟨I, hI⟩ := M.exists_isBasis A hA
  obtain ⟨J, hJ⟩ := (M ／ A).exists_isBasis X hX
  have hJ' : (M ／ I).IsBasis J X := by
    rw [hI.contract_eq_contract_delete] at hJ
    exact (Matroid.delete_isBasis_iff.mp hJ).1
  have hU := hI.indep.union_isBasis_union_of_contract_isBasis hJ'
  have hd : Disjoint J I := (hI.indep.contract_indep_iff.mp hJ'.indep).1
  calc
    _ = J.encard + I.encard := by rw [hJ.eRk_eq_encard, hI.eRk_eq_encard]
    _ = (J ∪ I).encard := (Set.encard_union_eq hd).symm
    _ = M.eRk (X ∪ I) := hU.encard_eq_eRk
    _ = M.eRk (X ∪ A) := by
      simpa [Set.union_comm] using hI.eRk_eq_eRk_union X

noncomputable def faceHessian (f : Set ι → ℝ) (A : Set ι) :
    Matrix {i // i ∉ A} {i // i ∉ A} ℝ :=
  fun i j => if i = j then 0 else f (A ∪ {i.val,j.val})

noncomputable def faceMatroid (M : Matroid ι) (A : Set ι) : Matroid {i // i ∉ A} :=
  (M ／ A).comap Subtype.val

omit sectionInstance10 sectionInstance11 in
lemma faceMatroid_ground [Fintype ι] [DecidableEq ι] (M : Matroid ι) (hE : M.E = Set.univ) (A : Set ι) :
    (faceMatroid M A).E = Set.univ := by
  ext i
  simp [faceMatroid, hE, i.property]

lemma faceMatroid_rank (M : Matroid ι) (hE : M.E = Set.univ)
    (A : Set ι) (i j : {i // i ∉ A}) :
    (faceMatroid M A).eRk {i,j} + M.eRk A = M.eRk (A ∪ {i.val,j.val}) := by
  have hA : A ⊆ M.E := by simp [hE]
  have hX : ({i.val,j.val} : Set ι) ⊆ (M ／ A).E := by
    simp only [Matroid.contract_ground, hE]
    intro k hk
    rcases hk with rfl | rfl
    · exact ⟨Set.mem_univ _, i.property⟩
    · exact ⟨Set.mem_univ _, j.property⟩
  simpa [faceMatroid, Matroid.eRk_comap, Set.image_pair, Set.union_comm] using
    contract_eRk_add M A {i.val,j.val} hA hX

lemma faceHessian_rankWeight (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (A : Set ι) :
    faceHessian (rankWeight M q) A = rankWeight M q A • rawHessian (faceMatroid M A) q := by
  ext i j
  by_cases hij : i = j
  · simp [faceHessian, rawHessian, hij]
  simp only [faceHessian, rawHessian, if_neg hij, Matrix.smul_apply, smul_eq_mul,
    rankWeight]
  have hr := faceMatroid_rank M hE A i j
  rw [← hr, ENat.toNat_add (by simp) (by simp), pow_add, mul_comm]

lemma onePositive_pos_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : OnePositive B) (c : ℝ) (hc : 0 < c) :
    OnePositive (c • B) := by
  intro e he v hv
  simp only [LinearMap.smul_apply, smul_eq_mul] at he hv ⊢
  have he' : 0 < B e e := pos_of_mul_pos_right he hc.le
  have hv' : B v e = 0 := (mul_eq_zero.mp hv).resolve_left (ne_of_gt hc)
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (hB e he' v hv')

theorem rankWeight_face_signature (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (A : Set ι) :
    OnePositive (faceHessian (rankWeight M q) A).toBilin' := by
  rw [faceHessian_rankWeight M hE q A, map_smul]
  exact onePositive_pos_smul _
    (raw_matroid_signature (faceMatroid M A) (faceMatroid_ground M hE A) q hq hq1)
    _ (by dsimp [rankWeight]; positivity)

end MatroidFaces

section DerivativeClosure
open scoped BigOperators Classical Matrix
variable {ι : Type*} [sectionInstance12 : Fintype ι] [sectionInstance13 : DecidableEq ι]
noncomputable def coeffDeriv (a : ι → ℝ) (f : Set ι → ℝ) (A : Set ι) : ℝ :=
  ∑ i, if i ∈ A then 0 else a i * f (insert i A)

noncomputable def coeffDerivs : List (ι → ℝ) → (Set ι → ℝ) → Set ι → ℝ
  | [], f => f
  | a :: as, f => coeffDeriv a (coeffDerivs as f)

omit sectionInstance13 in
lemma card_outside [DecidableEq ι] (A : Set ι) : Fintype.card {i // i ∉ A} + A.ncard = Fintype.card ι := by
  change Fintype.card (Aᶜ : Set ι) + A.ncard = Fintype.card ι
  rw [Set.fintypeCard_eq_ncard]
  simpa [Nat.card_eq_fintype_card, add_comm] using A.ncard_add_ncard_compl

omit sectionInstance13 in
lemma ncard_insert_eq [DecidableEq ι] (A : Set ι) (i : ι) (hi : i ∉ A) :
    (insert i A).ncard = A.ncard + 1 := Set.ncard_insert_of_notMem hi

omit sectionInstance13 in
lemma exists_outside_of_ncard_lt [DecidableEq ι] (A : Set ι) (h : A.ncard < Fintype.card ι) :
    ∃ i, i ∉ A := by
  by_contra hn
  have hA : A = Set.univ := by ext i; simp only [Set.mem_univ, iff_true]; exact of_not_not (not_exists.mp hn i)
  simp [hA] at h

def FullPositive (f : Set ι → ℝ) (k : ℕ) : Prop :=
  (∀ A, A.ncard + k ≤ Fintype.card ι → 0 < f A) ∧
  (∀ A, Fintype.card ι < A.ncard + k → f A = 0)

omit sectionInstance13 in
lemma FullPositive.nonneg [DecidableEq ι] {f : Set ι → ℝ} {k : ℕ} (h : FullPositive f k)
    (A : Set ι) : 0 ≤ f A := by
  by_cases ha : A.ncard + k ≤ Fintype.card ι
  · exact (h.1 A ha).le
  · rw [h.2 A (lt_of_not_ge ha)]

lemma FullPositive.deriv {f : Set ι → ℝ} {k : ℕ} (h : FullPositive f k)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) : FullPositive (coeffDeriv a f) (k+1) := by
  constructor
  · intro A hA
    obtain ⟨i, hi⟩ := exists_outside_of_ncard_lt A (by omega)
    apply Finset.sum_pos'
    · intro j _
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (ha j).le (h.nonneg _)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [if_neg hi]
      apply mul_pos (ha i)
      apply h.1
      rw [ncard_insert_eq A i hi]
      omega
  · intro A hA
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rfl
    · rw [h.2 (insert i A) (by rw [ncard_insert_eq A i hi]; omega), mul_zero]

lemma onePositive_comap {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ V)
    (hB : OnePositive B) (L : W →ₗ[ℝ] V) : OnePositive (B.compl₁₂ L L) := by
  intro e he v hv
  exact hB (L e) he (L v) hv

noncomputable def padMatrix (p : ι → Prop) [DecidablePred p]
    (B : Matrix {i // p i} {i // p i} ℝ) : Matrix ι ι ℝ :=
  fun i j => if hi : p i then if hj : p j then B ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

lemma padMatrix_bilin (p : ι → Prop) [DecidablePred p]
    (B : Matrix {i // p i} {i // p i} ℝ) (v w : ι → ℝ) :
    (padMatrix p B).toBilin' v w = B.toBilin' (fun i => v i.val) (fun i => w i.val) := by
  simp only [Matrix.toBilin'_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p
    (fun i => ∑ j, v i * padMatrix p B i j * w j)]
  have hn : (∑ i : {i // ¬p i}, ∑ j, v i.val * padMatrix p B i.val j * w j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp [padMatrix, i.property]
  rw [hn, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.sum_subtype_add_sum_subtype p
    (fun j => v i.val * padMatrix p B i.val j * w j)]
  have hn' : (∑ j : {j // ¬p j}, v i.val * padMatrix p B i.val j.val * w j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [padMatrix, i.property, j.property]
  rw [hn', add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp [padMatrix, i.property, j.property]

lemma onePositive_padMatrix (p : ι → Prop) [DecidablePred p]
    (B : Matrix {i // p i} {i // p i} ℝ) (hB : OnePositive B.toBilin') :
    OnePositive (padMatrix p B).toBilin' := by
  intro e he v hv
  rw [padMatrix_bilin] at he hv ⊢
  exact hB _ he _ hv

lemma matrix_reindex_bilin {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (B : Matrix κ κ ℝ) (v w : ι → ℝ) :
    (B.submatrix e e).toBilin' v w =
      B.toBilin' (fun j => v (e.symm j)) (fun j => w (e.symm j)) := by
  simp only [Matrix.toBilin'_apply, Matrix.submatrix_apply]
  apply Fintype.sum_equiv e
  intro i
  apply Fintype.sum_equiv e
  intro j
  simp

lemma onePositive_reindex {κ : Type*} [Fintype κ] (e : ι ≃ κ)
    (B : Matrix κ κ ℝ) (hB : OnePositive B.toBilin') :
    OnePositive (B.submatrix e e).toBilin' := by
  intro x hx v hv
  rw [matrix_reindex_bilin] at hx hv ⊢
  exact hB _ hx _ hv

noncomputable def faceEraseEquiv (A : Set ι) (i : {i // i ∉ A}) :
    {j : {j // j ∉ A} // j ≠ i} ≃ {j // j ∉ insert i.val A} where
  toFun j := ⟨j.val.val, by
    simp only [Set.mem_insert_iff, not_or]
    exact ⟨fun h => j.property (Subtype.ext h), j.val.property⟩⟩
  invFun j := ⟨⟨j.val, fun h => j.property (Set.mem_insert_of_mem _ h)⟩,
    fun h => j.property (Or.inl (congrArg Subtype.val h))⟩
  left_inv j := rfl
  right_inv j := rfl

noncomputable def faceCubic (f : Set ι → ℝ) (A : Set ι) :
    {i // i ∉ A} → Matrix {i // i ∉ A} {i // i ∉ A} ℝ :=
  fun i j k => if i = j ∨ i = k ∨ j = k then 0 else f (insert i.val (A ∪ {j.val,k.val}))

omit sectionInstance12 in
lemma faceCubic_symm [Fintype ι] (f : Set ι → ℝ) (A : Set ι) (i j k : {i // i ∉ A}) :
    faceCubic f A i j k = faceCubic f A i k j := by
  unfold faceCubic
  have hc : (i = j ∨ i = k ∨ j = k) ↔ (i = k ∨ i = j ∨ k = j) := by aesop
  simp only [← hc]
  have hs : ({j.val,k.val} : Set ι) = {k.val,j.val} := Set.pair_comm _ _
  rw [hs]

omit sectionInstance12 in
lemma faceCubic_transpose [Fintype ι] (f : Set ι → ℝ) (A : Set ι) (i j k : {i // i ∉ A}) :
    faceCubic f A i j k = faceCubic f A j i k := by
  unfold faceCubic
  have hc : (i = j ∨ i = k ∨ j = k) ↔ (j = i ∨ j = k ∨ i = k) := by aesop
  simp only [← hc]
  have hs : insert i.val (A ∪ {j.val,k.val}) = insert j.val (A ∪ {i.val,k.val}) := by
    ext x; simp; tauto
  rw [hs]

omit sectionInstance12 in
lemma faceCubic_pad [Fintype ι] (f : Set ι → ℝ) (A : Set ι) (i : {i // i ∉ A}) :
    faceCubic f A i = padMatrix (fun j => j ≠ i)
      ((faceHessian f (insert i.val A)).submatrix (faceEraseEquiv A i) (faceEraseEquiv A i)) := by
  ext j k
  simp only [faceCubic, padMatrix]
  by_cases hji : j = i
  · subst j; simp
  by_cases hki : k = i
  · subst k; simp
  rw [dif_pos hji, dif_pos hki]
  simp only [Matrix.submatrix_apply, faceHessian]
  by_cases hjk : j = k
  · subst k; simp
  have hi : i ≠ j := Ne.symm hji
  have hk : i ≠ k := Ne.symm hki
  have hne : faceEraseEquiv A i ⟨j,hji⟩ ≠ faceEraseEquiv A i ⟨k,hki⟩ := by
    intro h
    exact hjk (congrArg Subtype.val ((faceEraseEquiv A i).injective h))
  simp only [hi, hk, hjk, false_or, ite_false, hne]
  congr 1
  ext x
  simp [faceEraseEquiv]
  tauto

lemma faceCubic_onePositive (f : Set ι → ℝ)
    (hf : ∀ A, OnePositive (faceHessian f A).toBilin')
    (A : Set ι) (i : {i // i ∉ A}) : OnePositive (faceCubic f A i).toBilin' := by
  classical
  rw [faceCubic_pad]
  apply onePositive_padMatrix
  apply onePositive_reindex
  convert hf (insert i.val A) using 1
  congr 2 <;> exact Subsingleton.elim _ _

omit sectionInstance13 in
lemma ncard_union_pair [DecidableEq ι] (A : Set ι) (i j : {i // i ∉ A}) (hij : i ≠ j) :
    (A ∪ {i.val,j.val}).ncard = A.ncard + 2 := by
  have he : A ∪ {i.val,j.val} = insert i.val (insert j.val A) := by ext x; simp
  have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
  rw [he, Set.ncard_insert_of_notMem (by simpa using And.intro hne i.property),
    Set.ncard_insert_of_notMem j.property]

lemma ncard_insert_union_pair (A : Set ι) (i j k : {i // i ∉ A})
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (insert i.val (A ∪ {j.val,k.val})).ncard = A.ncard + 3 := by
  have hi : i.val ∉ A ∪ {j.val,k.val} := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨i.property, fun h => hij (Subtype.ext h), fun h => hik (Subtype.ext h)⟩
  rw [Set.ncard_insert_of_notMem hi, ncard_union_pair A j k hjk]

lemma faceCubic_contraction (f : Set ι → ℝ) (a : ι → ℝ) (A : Set ι)
    (j k : {i // i ∉ A}) :
    faceHessian (coeffDeriv a f) A j k =
      ∑ i : {i // i ∉ A}, a i.val * faceCubic f A i j k := by
  classical
  by_cases hjk : j = k
  · subst k; simp [faceHessian, faceCubic]
  change (if j = k then 0 else coeffDeriv a f (A ∪ {j.val,k.val})) = _
  rw [if_neg hjk]
  unfold coeffDeriv
  let g : ι → ℝ := fun i => @ite ℝ (i ∈ A ∪ {j.val,k.val})
    (Classical.propDecidable _) 0 (a i * f (insert i (A ∪ {j.val,k.val})))
  change (∑ i, g i) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∉ A) g]
  have hz : (∑ i : {i // ¬i ∉ A}, g i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    dsimp [g]
    rw [if_pos (Set.mem_union_left _ (not_not.mp i.property))]
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [g]
  by_cases hij : i = j
  · subst j; simp [faceCubic]
  by_cases hik : i = k
  · subst k; simp [faceCubic]
  have hni : i.val ∉ A ∪ {j.val,k.val} := by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨i.property, fun h => hij (Subtype.ext h), fun h => hik (Subtype.ext h)⟩
  simp only [if_neg hni, faceCubic, hij, hik, hjk, false_or, ite_false]

omit sectionInstance12 in
lemma faceCubic_nonneg [Fintype ι] (f : Set ι → ℝ) (hf : ∀ A, 0 ≤ f A) (A : Set ι)
    (i j k : {i // i ∉ A}) : 0 ≤ faceCubic f A i j k := by
  unfold faceCubic
  split_ifs
  · exact le_rfl
  · exact hf _

lemma FullPositive.faceCubic_pos {f : Set ι → ℝ} {m : ℕ} (hf : FullPositive f m)
    (A : Set ι) (hA : A.ncard + m + 3 ≤ Fintype.card ι)
    (i j k : {i // i ∉ A}) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < faceCubic f A i j k := by
  simp only [faceCubic, hij, hik, hjk, false_or, ite_false]
  apply hf.1
  rw [ncard_insert_union_pair A i j k hij hik hjk]
  omega

lemma FullPositive.faceCubic_zero {f : Set ι → ℝ} {m : ℕ} (hf : FullPositive f m)
    (A : Set ι) (hA : Fintype.card ι < A.ncard + m + 3)
    (i j k : {i // i ∉ A}) : faceCubic f A i j k = 0 := by
  unfold faceCubic
  split_ifs with hc
  · rfl
  · obtain ⟨hij,hik,hjk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by tauto
    apply hf.2
    rw [ncard_insert_union_pair A i j k hij hik hjk]
    omega

theorem derivative_face_signature {f : Set ι → ℝ} {m : ℕ}
    (hf : FullPositive f m) (hfs : ∀ A, OnePositive (faceHessian f A).toBilin')
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (A : Set ι) :
    OnePositive (faceHessian (coeffDeriv a f) A).toBilin' := by
  classical
  have heq : faceHessian (coeffDeriv a f) A =
      cubicContraction (faceCubic f A) (fun i => a i.val) := by
    ext j k
    exact faceCubic_contraction f a A j k
  rw [heq]
  by_cases hA : A.ncard + m + 3 ≤ Fintype.card ι
  · obtain ⟨i, hi⟩ := exists_outside_of_ncard_lt A (by omega)
    let : Nonempty {i // i ∉ A} := ⟨⟨i,hi⟩⟩
    have hn : ∀ j k, 0 ≤ cubicContraction (faceCubic f A) (fun i => a i.val) j k := by
      intro j k
      apply Finset.sum_nonneg
      intro i _
      exact mul_nonneg (ha _).le (faceCubic_nonneg f hf.nonneg A i j k)
    have hp : ∀ j k, j ≠ k →
        0 < cubicContraction (faceCubic f A) (fun i => a i.val) j k := by
      intro j k hjk
      obtain ⟨l,hl⟩ := exists_outside_of_ncard_lt (A ∪ {j.val,k.val})
        (by rw [ncard_union_pair A j k hjk]; omega)
      have hlA : l ∉ A := fun h => hl (Or.inl h)
      let l' : {i // i ∉ A} := ⟨l,hlA⟩
      have hlj : l' ≠ j := by intro h; exact hl (Or.inr (Or.inl (congrArg Subtype.val h)))
      have hlk : l' ≠ k := by intro h; exact hl (Or.inr (Or.inr (congrArg Subtype.val h)))
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (ha _).le (faceCubic_nonneg f hf.nonneg A i j k)
      · exact ⟨l', Finset.mem_univ _, mul_pos (ha l) (hf.faceCubic_pos A hA l' j k hlj hlk hjk)⟩
    apply cubic_signature (faceCubic f A) (faceCubic_symm f A) (faceCubic_transpose f A)
      (faceCubic_onePositive f hfs A) (fun i => a i.val) (fun i => ha i.val) _ hn hp
    intro j
    rw [cubicContraction_row _ (faceCubic_transpose f A)]
    change 0 < ∑ k, cubicContraction (faceCubic f A) (fun i => a i.val) j k * a k.val
    obtain ⟨k,hk⟩ := exists_outside_of_ncard_lt (insert j.val A)
      (by rw [ncard_insert_eq A j.val j.property]; omega)
    have hkA : k ∉ A := fun h => hk (Or.inr h)
    let k' : {i // i ∉ A} := ⟨k,hkA⟩
    have hjk : j ≠ k' := by intro h; exact hk (Or.inl (congrArg Subtype.val h).symm)
    apply Finset.sum_pos'
    · intro k _; exact mul_nonneg (hn j k) (ha _).le
    · exact ⟨k', Finset.mem_univ _, mul_pos (hp j k' hjk) (ha k)⟩
  · have hz : cubicContraction (faceCubic f A) (fun i => a i.val) = 0 := by
      ext j k
      simp [cubicContraction, hf.faceCubic_zero A (lt_of_not_ge hA)]
    rw [hz]
    intro e he
    simp

omit sectionInstance13 in
lemma rankWeight_fullPositive [DecidableEq ι] (M : Matroid ι) (q : ℝ) (hq : 0 < q) :
    FullPositive (rankWeight M q) 0 := by
  constructor
  · intro A _; unfold rankWeight; positivity
  · intro A hA
    have hbound : A.ncard ≤ Fintype.card ι := by simpa using Set.ncard_le_card A
    omega

theorem rankWeight_positive_directions (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (ds : List (ι → ℝ))
    (hds : ∀ a ∈ ds, ∀ i, 0 < a i) :
    FullPositive (coeffDerivs ds (rankWeight M q)) ds.length ∧
      ∀ A, OnePositive (faceHessian (coeffDerivs ds (rankWeight M q)) A).toBilin' := by
  induction ds with
  | nil =>
    exact ⟨rankWeight_fullPositive M q hq, rankWeight_face_signature M hE q hq hq1⟩
  | cons a ds ih =>
    have ha := hds a (List.mem_cons_self ..)
    obtain ⟨hpos,hsig⟩ := ih (fun b hb => hds b (List.mem_cons_of_mem _ hb))
    exact ⟨hpos.deriv a ha, derivative_face_signature hpos hsig a ha⟩

lemma matrix_bilin_tendsto {κ : Type*} {l : Filter κ}
    (F : κ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ)
    (hF : ∀ i j, Filter.Tendsto (fun t => F t i j) l (nhds (B i j)))
    (v w : ι → ℝ) :
    Filter.Tendsto (fun t => (F t).toBilin' v w) l (nhds (B.toBilin' v w)) := by
  simp only [Matrix.toBilin'_apply]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact ((tendsto_const_nhds.mul (hF i j)).mul tendsto_const_nhds)

lemma onePositive_of_tendsto {κ : Type*} {l : Filter κ} [l.NeBot]
    (F : κ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ)
    (hF : ∀ i j, Filter.Tendsto (fun t => F t i j) l (nhds (B i j)))
    (hS : ∀ t i j, F t i j = F t j i)
    (hP : ∀ᶠ t in l, OnePositive (F t).toBilin') : OnePositive B.toBilin' := by
  intro e he v hv
  have hee := matrix_bilin_tendsto F B hF e e
  have hvv := matrix_bilin_tendsto F B hF v v
  have hve := matrix_bilin_tendsto F B hF v e
  have hp : ∀ᶠ t in l, (F t).toBilin' v v * (F t).toBilin' e e ≤
      ((F t).toBilin' v e)^2 := by
    filter_upwards [hP, hee.eventually (eventually_gt_nhds he)] with t ht hte
    exact (le_div_iff₀ hte).mp
      (onePositive_quadratic_bound _ ht (matrix_bilin_symm _ (hS t)) e v hte)
  have hh := le_of_tendsto_of_tendsto (hvv.mul hee) (hve.pow 2) hp
  rw [hv, zero_pow (by decide : 2 ≠ 0)] at hh
  exact nonpos_of_mul_nonpos_right (by simpa [mul_comm] using hh) he

omit sectionInstance12 in
lemma faceHessian_symm [Fintype ι] (f : Set ι → ℝ) (A : Set ι) :
    ∀ i j, faceHessian f A i j = faceHessian f A j i := by
  intro i j
  simp only [faceHessian]
  by_cases hij : i = j
  · subst j; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij), Set.pair_comm]

omit sectionInstance13 in
lemma continuous_coeffDerivs_perturb [DecidableEq ι] (ds : List (ι → ℝ)) (f : Set ι → ℝ) (A : Set ι) :
    Continuous (fun t : ℝ => coeffDerivs (ds.map (fun a i => a i + t)) f A) := by
  induction ds generalizing A with
  | nil => exact continuous_const
  | cons a ds ih =>
    simp only [List.map_cons, coeffDerivs, coeffDeriv]
    apply continuous_finsetSum
    intro i _
    by_cases hi : i ∈ A
    · simp only [if_pos hi]; exact continuous_const
    · simp only [if_neg hi]
      exact (continuous_const.add continuous_id).mul (ih _)

theorem rankWeight_nonnegative_directions (M : Matroid ι) (hE : M.E = Set.univ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) (ds : List (ι → ℝ))
    (hds : ∀ a ∈ ds, ∀ i, 0 ≤ a i) (A : Set ι) :
    OnePositive (faceHessian (coeffDerivs ds (rankWeight M q)) A).toBilin' := by
  classical
  let F : ℝ → Matrix {i // i ∉ A} {i // i ∉ A} ℝ := fun t =>
    faceHessian (coeffDerivs (ds.map (fun a i => a i + t)) (rankWeight M q)) A
  have hzero : F 0 = faceHessian (coeffDerivs ds (rankWeight M q)) A := by
    simp [F]
  rw [← hzero]
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have : l.NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  apply onePositive_of_tendsto (l := l) F (F 0)
  · intro i j
    have hc : Continuous (fun t => F t i j) := by
      dsimp [F, faceHessian]
      by_cases hij : i = j
      · simp only [if_pos hij]; exact continuous_const
      · simp only [if_neg hij]
        exact continuous_coeffDerivs_perturb ds (rankWeight M q) _
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · exact fun t => faceHessian_symm _ A
  · have hpos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    apply (rankWeight_positive_directions M hE q hq hq1 _ _).2 A
    intro b hb i
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact add_pos_of_nonneg_of_pos (hds a ha i) ht

lemma onePositive_matrix_substitution {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι ι ℝ) (hB : OnePositive B.toBilin') (L : Matrix ι κ ℝ) :
    OnePositive (L.transpose * B * L).toBilin' := by
  rw [← Matrix.toBilin'_comp]
  intro e he v hv
  exact hB (L.toLin' e) he (L.toLin' v) hv

noncomputable def slotDirection (E : Finset ι) (i : ι) : ℝ := if i ∈ E then 1 else 0

omit sectionInstance12 in
lemma slotDirection_nonneg [Fintype ι] (E : Finset ι) (i : ι) : 0 ≤ slotDirection E i := by
  unfold slotDirection
  split_ifs <;> norm_num

lemma coeffDeriv_slot (E : Finset ι) (f : Set ι → ℝ) (A : Set ι) :
    coeffDeriv (slotDirection E) f A =
      ∑ i ∈ E, if i ∈ A then 0 else f (insert i A) := by
  classical
  unfold coeffDeriv slotDirection
  rw [← Finset.sum_subset (Finset.subset_univ E)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  · intro i _ hi
    simp [hi]

lemma coeffDeriv_pair (a b : ι) (hab : a ≠ b) (f : Set ι → ℝ) (A : Set ι)
    (ha : a ∉ A) (hb : b ∉ A) :
    coeffDeriv (slotDirection {a,b}) f A = f (insert a A) + f (insert b A) := by
  rw [coeffDeriv_slot]
  simp [hab, ha, hb]

theorem matroid_slot_signature {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matroid ι) (hE : M.E = Set.univ) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (slots : List (Finset ι)) (A : Set ι)
    (L : Matrix {i // i ∉ A} κ ℝ) :
    OnePositive (L.transpose *
      faceHessian (coeffDerivs (slots.map slotDirection) (rankWeight M q)) A * L).toBilin' := by
  apply onePositive_matrix_substitution
  apply rankWeight_nonnegative_directions M hE q hq hq1
  intro a ha i
  obtain ⟨E,_,rfl⟩ := List.mem_map.mp ha
  exact slotDirection_nonneg E i

omit sectionInstance12 sectionInstance13 in
lemma onePositive_smul [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (hB : OnePositive B) (c : ℝ) (hc : 0 < c) : OnePositive (c • B) := by
  intro e he v hv
  change 0 < c * B e e at he
  change c * B v e = 0 at hv
  change c * B v v ≤ 0
  have he' : 0 < B e e := (mul_pos_iff_of_pos_left hc).mp he
  have hv' : B v e = 0 := (mul_eq_zero.mp hv).resolve_left (ne_of_gt hc)
  exact mul_nonpos_of_nonneg_of_nonpos hc.le (hB e he' v hv')

lemma onePositive_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix ι ι ℝ) (hB : OnePositive B.toBilin') (e : κ → ι) :
    OnePositive (B.submatrix e e).toBilin' := by
  classical
  let L : Matrix ι κ ℝ := fun i j => if i = e j then 1 else 0
  have heq : L.transpose * B * L = B.submatrix e e := by
    ext i j
    change (∑ k, (∑ l, (if l = e i then (1 : ℝ) else 0) * B l k) *
      (if k = e j then (1 : ℝ) else 0)) = B (e i) (e j)
    simp
  rw [← heq]
  exact onePositive_matrix_substitution B hB L

end DerivativeClosure

theorem quadratic_split_bound (B : LinearMap.BilinForm ℝ V)
    (hB : OnePositive B) (hsymm : B.IsSymm)
    (e h d : V) (u X : ℝ) (hu : 0 < u)
    (hee : 0 < B e e) (hhe : B h e = 0) (hde : B d e = 0)
    (hhd : B h d = -2 * X) (hdd : B d d = -2 * u) :
    2 * X ^ 2 / u ≤ -B h h := by
  have hor : B (h - (X / u) • d) e = 0 := by
    simp [map_sub, map_smul, hhe, hde]
  have hn := hB e hee (h - (X / u) • d) hor
  have hdh : B d h = -2 * X := by rw [hsymm.eq d h, hhd]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hhd, hdh, hdd] at hn
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp at hn ⊢
  nlinarith

section MatrixSplit

open scoped BigOperators
variable {ι : Type*} [Fintype ι] [sectionInstance15 : DecidableEq ι]

def splitMatrix (V : Matrix ι ι ℝ) (sa sb : ι → ℝ) (u : ℝ) :
    Matrix (ι ⊕ Bool) (ι ⊕ Bool) ℝ
  | .inl i, .inl j => V i j
  | .inl i, .inr false => sb i
  | .inl i, .inr true => sa i
  | .inr false, .inl i => sb i
  | .inr true, .inl i => sa i
  | .inr a, .inr b => if a = b then 0 else u

def oldVector (h : ι → ℝ) : (ι ⊕ Bool) → ℝ
  | .inl i => h i
  | .inr _ => 0

def splitPositive : (ι ⊕ Bool) → ℝ
  | .inl _ => 0
  | .inr _ => 1

def splitDifference : (ι ⊕ Bool) → ℝ
  | .inl _ => 0
  | .inr false => 1
  | .inr true => -1

theorem splitMatrix_symm (V : Matrix ι ι ℝ) (sa sb : ι → ℝ) (u : ℝ)
    (hV : ∀ i j, V i j = V j i) : (splitMatrix V sa sb u).toBilin'.IsSymm := by
  apply matrix_bilin_symm
  intro i j
  cases i with
  | inl i => cases j with
    | inl j => exact hV i j
    | inr b => cases b <;> rfl
  | inr a => cases a <;> cases j with
    | inl j => rfl
    | inr b => cases b <;> rfl

theorem split_bound (V : Matrix ι ι ℝ) (sa sb h : ι → ℝ) (u : ℝ)
    (hu : 0 < u) (hV : ∀ i j, V i j = V j i)
    (hA : OnePositive (splitMatrix V sa sb u).toBilin')
    (hbal : ∑ i, (sa i + sb i) * h i = 0) :
    2 * (∑ i, h i * sa i)^2 / u ≤ - V.toBilin' h h := by
  have bal : (∑ i, h i * sb i) = -(∑ i, h i * sa i) := by
    simp_rw [add_mul, Finset.sum_add_distrib] at hbal
    have hs : ∀ f : ι → ℝ, (∑ i, f i * h i) = ∑ i, h i * f i := by
      intro f
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs sa, hs sb] at hbal
    linarith
  have hh : (splitMatrix V sa sb u).toBilin' (oldVector h) (oldVector h) =
      V.toBilin' h h := by
    simp [Matrix.toBilin'_apply, Fintype.sum_sum_type, 
      splitMatrix, oldVector]
  rw [← hh]
  apply quadratic_split_bound (splitMatrix V sa sb u).toBilin' hA
    (splitMatrix_symm V sa sb u hV) splitPositive (oldVector h) splitDifference
    u (∑ i, h i * sa i) hu
  · simpa [Matrix.toBilin'_apply, Fintype.sum_sum_type, Fintype.sum_bool,
      splitMatrix, splitPositive] using (show 0 < u + u by linarith)
  · simp [Matrix.toBilin'_apply, Fintype.sum_sum_type, 
      splitMatrix, splitPositive, oldVector, Finset.sum_add_distrib, bal]
  · simp [Matrix.toBilin'_apply, Fintype.sum_sum_type, 
      splitMatrix, splitPositive, splitDifference]
  · simp [Matrix.toBilin'_apply, Fintype.sum_sum_type, 
      splitMatrix, splitDifference, oldVector, Finset.sum_add_distrib,
      bal]
    ring
  · simp [Matrix.toBilin'_apply, Fintype.sum_sum_type, 
      splitMatrix, splitDifference]
    ring

def futureChild (V : Matrix ι ι ℝ) (c : ι → ℝ) : Matrix (Option ι) (Option ι) ℝ
  | some i, some j => V i j
  | some i, none => c i
  | none, some j => c j
  | none, none => 0

def extendVector (h : ι → ℝ) (a : ℝ) : Option ι → ℝ
  | some i => h i
  | none => a

theorem future_conservation (Va Vb : Matrix ι ι ℝ) (c h : ι → ℝ) (a : ℝ) :
    (futureChild Va c).toBilin' (extendVector h a) (extendVector h a) +
      (futureChild Vb c).toBilin' (extendVector h (-a)) (extendVector h (-a)) =
      (Va + Vb).toBilin' h h := by
  simp only [Matrix.toBilin'_apply, Fintype.sum_option, futureChild, extendVector,
    mul_zero, zero_mul, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib, mul_neg, neg_mul, Finset.sum_neg_distrib]
  ring

omit sectionInstance15 in
theorem child_balance [DecidableEq ι] (s h : ι → ℝ) (u : ℝ) (hu : u ≠ 0) :
    ∑ i : Option ι, extendVector s u i *
      extendVector h (-(∑ j, h j * s j) / u) i = 0 := by
  simp only [Fintype.sum_option, extendVector]
  have hcomm : (∑ j, s j * h j) = ∑ j, h j * s j := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcomm]
  field_simp
  ring

omit sectionInstance15 in
theorem demand_conservation [DecidableEq ι] (ga gb h : ι → ℝ) (g a : ℝ) :
    (∑ i : Option ι, extendVector h a i * extendVector ga g i) +
      (∑ i : Option ι, extendVector h (-a) i * extendVector gb g i) =
      ∑ i, h i * (ga i + gb i) := by
  simp only [Fintype.sum_option, extendVector, mul_add, neg_mul, Finset.sum_add_distrib]
  ring

omit sectionInstance15 in
theorem potential_increment [DecidableEq ι] (sa sb h W : ι → ℝ) (u wt X : ℝ)
    (hu : u ≠ 0) (hw : wt ≠ 0) :
    (∑ i : Option ι, extendVector sa u i *
      (extendVector h (-X/u) i)^2 / extendVector W wt i) +
    (∑ i : Option ι, extendVector sb u i *
      (extendVector h (X/u) i)^2 / extendVector W wt i) =
    (∑ i, (sa i + sb i) * (h i)^2 / W i) + 2*X^2/(u*wt) := by
  simp only [Fintype.sum_option, extendVector, add_mul, add_div, Finset.sum_add_distrib]
  field_simp
  ring

omit sectionInstance15 in
theorem leaf_clique_bound [DecidableEq ι] (s W h H : ι → ℝ) (hub : ι)
    (hs : ∀ i, 0 < s i) (hW : ∀ i, 0 < W i)
    (hbal : ∑ i, s i * h i = 0) :
    2 * (∑ i, s i * h i * H i) ≤
      (∑ i, s i * (h i)^2 / W i) +
      ∑ i, W i * s i * (H i - H hub)^2 := by
  have hterm : ∀ i, 2*(s i*h i*(H i-H hub)) ≤
      s i*(h i)^2/W i + W i*s i*(H i-H hub)^2 := by
    intro i
    have hsq := mul_nonneg (div_nonneg (le_of_lt (hs i)) (le_of_lt (hW i)))
      (sq_nonneg (h i-W i*(H i-H hub)))
    have heq : s i*(h i)^2/W i + W i*s i*(H i-H hub)^2 -
        2*(s i*h i*(H i-H hub)) =
        (s i/W i)*(h i-W i*(H i-H hub))^2 := by
      field_simp [ne_of_gt (hW i)]
      ; ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hz : (∑ i, s i * h i * H hub) = 0 := by
    rw [← Finset.sum_mul, hbal, zero_mul]
  simpa only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hz, mul_zero, sub_zero] using hsum

end MatrixSplit

section RecursiveTransport
open scoped BigOperators Classical Matrix
variable {Γ : Type*} [sectionInstance16 : Fintype Γ] [sectionInstance17 : DecidableEq Γ]

noncomputable def pairDirection (p : Γ × Γ) : Γ → ℝ := slotDirection {p.1,p.2}

noncomputable def slotTotal (ps : List (Γ × Γ)) (f : Set Γ → ℝ) : Set Γ → ℝ :=
  coeffDerivs (ps.map pairDirection) f

lemma slotTotal_nil (f : Set Γ → ℝ) (A : Set Γ) : slotTotal [] f A = f A := rfl

lemma slotTotal_cons (p : Γ × Γ) (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (hp : p.1 ≠ p.2) (ha : p.1 ∉ A) (hb : p.2 ∉ A) :
    slotTotal (p::ps) f A = slotTotal ps f (insert p.1 A) +
      slotTotal ps f (insert p.2 A) := by
  exact coeffDeriv_pair p.1 p.2 hp (slotTotal ps f) A ha hb

def SlotsFresh : List (Γ × Γ) → Set Γ → Prop
  | [], _ => True
  | p::ps, B => p.1 ≠ p.2 ∧ p.1 ∉ B ∧ p.2 ∉ B ∧
      SlotsFresh ps (insert p.1 (insert p.2 B))

omit sectionInstance16 sectionInstance17 in
lemma SlotsFresh.mono [Fintype Γ] [DecidableEq Γ] {ps : List (Γ × Γ)} {A B : Set Γ}
    (h : SlotsFresh ps B) (hAB : A ⊆ B) : SlotsFresh ps A := by
  induction ps generalizing A B with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hp,ha,hb,ht⟩ := h
    exact ⟨hp, fun hx => ha (hAB hx), fun hx => hb (hAB hx),
      ih ht (Set.insert_subset_insert (Set.insert_subset_insert hAB))⟩

lemma slotTotal_pos (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (hf : ∀ A, 0 < f A) (A : Set Γ) (hps : SlotsFresh ps A) :
    0 < slotTotal ps f A := by
  induction ps generalizing A with
  | nil => exact hf A
  | cons p ps ih =>
    obtain ⟨hp,ha,hb,ht⟩ := hps
    rw [slotTotal_cons p ps f A hp ha hb]
    apply add_pos
    · apply ih _ (ht.mono _)
      intro x hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
    · apply ih _ (ht.mono _)
      intro x hx
      exact Set.mem_insert_of_mem _ hx

def appendPoint {ι : Type*} (e : ι → Γ) (a : Γ) : Option ι → Γ
  | none => a
  | some i => e i

omit sectionInstance16 sectionInstance17 in
lemma range_appendPoint [Fintype Γ] [DecidableEq Γ] {ι : Type*} (e : ι → Γ) (a : Γ) :
    Set.range (appendPoint e a) = insert a (Set.range e) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i,rfl⟩
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some i,rfl⟩

omit sectionInstance16 sectionInstance17 in
lemma appendPoint_injective [Fintype Γ] [DecidableEq Γ] {ι : Type*} (e : ι → Γ) (a : Γ)
    (he : Function.Injective e) (ha : a ∉ Set.range e) :
    Function.Injective (appendPoint e a) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · exact False.elim (ha ⟨_,h.symm⟩)
  · exact False.elim (ha ⟨_,h⟩)
  · exact congrArg some (he h)

lemma slotsFresh_child {ι : Type*} (e : ι → Γ) (A : Set Γ) (p : Γ × Γ)
    (ps : List (Γ × Γ)) (h : SlotsFresh (p::ps) (A ∪ Set.range e)) :
    SlotsFresh ps (insert p.2 A ∪ Set.range (appendPoint e p.1)) ∧
      SlotsFresh ps (insert p.1 A ∪ Set.range (appendPoint e p.2)) := by
  obtain ⟨_,_,_,ht⟩ := h
  rw [range_appendPoint, range_appendPoint]
  constructor
  · convert ht using 1 ; ext x ; simp ; tauto
  · convert ht using 1 ; ext x ; simp ; tauto

omit sectionInstance16 sectionInstance17 in
lemma appendPoint_fresh [Fintype Γ] [DecidableEq Γ] {ι : Type*} (e : ι → Γ) (A : Set Γ) (a b : Γ)
    (he : ∀ i, e i ∉ A) (hab : a ≠ b) (ha : a ∉ A)
    (hb : b ∉ Set.range e) : ∀ i, appendPoint e a i ∉ insert b A := by
  intro i
  cases i with
  | none => exact fun h => h.elim hab ha
  | some i =>
    intro h
    rcases h with h | h
    · exact hb ⟨i,h⟩
    · exact he i h

noncomputable def pairMatrix {ι : Type*} [DecidableEq ι]
    (f : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) : Matrix ι ι ℝ :=
  fun i j => if i = j then 0 else f (insert (e i) (insert (e j) A))

omit sectionInstance16 sectionInstance17 in
lemma pairMatrix_symm [Fintype Γ] [DecidableEq Γ] {ι : Type*} [DecidableEq ι]
    (f : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) :
    ∀ i j, pairMatrix f A e i j = pairMatrix f A e j i := by
  intro i j
  by_cases hij : i = j
  · subst j; rfl
  · simp only [pairMatrix, hij, Ne.symm hij, ite_false, Set.insert_comm]

def HasSlotSignature (f : Set Γ → ℝ) : Prop :=
  ∀ (ps : List (Γ × Γ)) (A : Set Γ),
    OnePositive (faceHessian (slotTotal ps f) A).toBilin'

lemma rankWeight_hasSlotSignature (M : Matroid Γ) (hE : M.E = Set.univ)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) : HasSlotSignature (rankWeight M q) := by
  intro ps A
  apply rankWeight_nonnegative_directions M hE q hq hq1
  intro a ha i
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp ha
  exact slotDirection_nonneg _ i

lemma pairMatrix_signature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Set Γ → ℝ) (hSig : HasSlotSignature f)
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A) :
    OnePositive (pairMatrix (slotTotal ps f) A e).toBilin' := by
  let e' : ι → {i // i ∉ A} := fun i => ⟨e i,heA i⟩
  have hEq : pairMatrix (slotTotal ps f) A e =
      (faceHessian (slotTotal ps f) A).submatrix e' e' := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [pairMatrix,faceHessian]
    · have hne : e' i ≠ e' j := fun h => hij (he (congrArg Subtype.val h))
      simp only [pairMatrix, hij, ite_false, Matrix.submatrix_apply, faceHessian, hne]
      congr 1
      ext x
      simp [e']
  rw [hEq]
  exact onePositive_submatrix _ (hSig ps A) e'

section Clique
variable {ι : Type*} [Fintype ι] [sectionInstance19 : DecidableEq ι]

lemma star_le_half_clique (E : ι → ι → ℝ)
    (hE : ∀ i j, 0 ≤ E i j) (hS : ∀ i j, E i j = E j i)
    (hD : ∀ i, E i i = 0) (hub : ι) :
    (∑ i, E i hub) ≤ (∑ i, ∑ j, E i j) / 2 := by
  have hrest : (∑ i ∈ Finset.univ.erase hub, E i hub) ≤
      ∑ i ∈ Finset.univ.erase hub, ∑ j, E i j := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (fun j _ => hE i j) (Finset.mem_univ hub)
  rw [Finset.sum_erase (f := fun i => E i hub) _ (hD hub)] at hrest
  have ht := Finset.sum_erase_add Finset.univ (fun i => ∑ j, E i j)
    (Finset.mem_univ hub)
  have hrow : (∑ j, E hub j) = ∑ j, E j hub := by simp_rw [hS hub]
  rw [hrow] at ht
  linarith

noncomputable def cliqueEnergy (s W H : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, min (W i*s i) (W j*s j) * (H i-H j)^2) / 2

omit sectionInstance19 in
lemma cliqueEnergy_nonneg [DecidableEq ι] (s W H : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hW : ∀ i, 0 ≤ W i) : 0 ≤ cliqueEnergy s W H := by
  unfold cliqueEnergy
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg (le_min (mul_nonneg (hW i) (hs i)) (mul_nonneg (hW j) (hs j)))
    (sq_nonneg _)

lemma clique_linear_bound [Nonempty ι] (s W h H : ι → ℝ)
    (hs : ∀ i, 0 < s i) (hW : ∀ i, 0 < W i)
    (hbal : ∑ i, s i*h i = 0) :
    2*(∑ i, s i*h i*H i) ≤ (∑ i, s i*(h i)^2/W i) + cliqueEnergy s W H := by
  obtain ⟨hub,_,hhub⟩ := Finset.exists_max_image Finset.univ (fun i => W i*s i)
    Finset.univ_nonempty
  have hl := leaf_clique_bound s W h H hub hs hW hbal
  have he := star_le_half_clique (fun i j => min (W i*s i) (W j*s j)*(H i-H j)^2)
    (fun i j => mul_nonneg (le_min (mul_pos (hW i) (hs i)).le
      (mul_pos (hW j) (hs j)).le) (sq_nonneg _))
    (by intro i j; rw [min_comm]; ring) (by intro i; simp) hub
  simp_rw [min_eq_left (hhub _ (Finset.mem_univ _))] at he
  unfold cliqueEnergy
  linarith

end Clique

variable {ι : Type*} [sectionInstance20 : Fintype ι] [sectionInstance21 : DecidableEq ι]

def splitEmbedding (e : ι → Γ) (a b : Γ) : (ι ⊕ Bool) → Γ
  | .inl i => e i
  | .inr false => a
  | .inr true => b

omit sectionInstance16 sectionInstance17 sectionInstance20 sectionInstance21 in
lemma splitEmbedding_injective [Fintype Γ] [DecidableEq Γ] [Fintype ι] [DecidableEq ι] (e : ι → Γ) (a b : Γ)
    (he : Function.Injective e) (hab : a ≠ b)
    (ha : a ∉ Set.range e) (hb : b ∉ Set.range e) :
    Function.Injective (splitEmbedding e a b) := by
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (he hij)
    | inr x =>
      cases x with
      | false => exact False.elim (ha ⟨i,hij⟩)
      | true => exact False.elim (hb ⟨i,hij⟩)
  | inr x =>
    cases j with
    | inl j =>
      cases x with
      | false => exact False.elim (ha ⟨j,hij.symm⟩)
      | true => exact False.elim (hb ⟨j,hij.symm⟩)
    | inr y =>
      cases x <;> cases y
      · rfl
      · exact False.elim (hab hij)
      · exact False.elim (hab hij.symm)
      · rfl

omit sectionInstance16 sectionInstance17 sectionInstance20 in
lemma pairMatrix_split [Fintype Γ] [DecidableEq Γ] [Fintype ι] (f : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (a b : Γ) :
    pairMatrix f A (splitEmbedding e a b) =
      splitMatrix (pairMatrix f A e)
        (fun i => f (insert (e i) (insert b A)))
        (fun i => f (insert (e i) (insert a A)))
        (f (insert a (insert b A))) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [pairMatrix, splitMatrix, splitEmbedding]
    | inr x => cases x <;> simp [pairMatrix, splitMatrix, splitEmbedding]
  | inr x =>
    cases j with
    | inl j => cases x <;> simp [pairMatrix, splitMatrix, splitEmbedding, Set.insert_comm]
    | inr y => cases x <;> cases y <;>
      simp [pairMatrix, splitMatrix, splitEmbedding, Set.insert_comm]

lemma slot_split_signature (f : Set Γ → ℝ) (hSig : HasSlotSignature f)
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ) (a b : Γ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A) (hab : a ≠ b)
    (ha : a ∉ A ∪ Set.range e) (hb : b ∉ A ∪ Set.range e) :
    OnePositive (splitMatrix (pairMatrix (slotTotal ps f) A e)
      (fun i => slotTotal ps f (insert (e i) (insert b A)))
      (fun i => slotTotal ps f (insert (e i) (insert a A)))
      (slotTotal ps f (insert a (insert b A)))).toBilin' := by
  rw [← pairMatrix_split]
  apply pairMatrix_signature f hSig ps A _
    (splitEmbedding_injective e a b he hab (fun h => ha (Or.inr h)) (fun h => hb (Or.inr h)))
  intro i
  cases i with
  | inl i => exact heA i
  | inr x =>
    cases x with
    | false => exact fun h => ha (Or.inl h)
    | true => exact fun h => hb (Or.inl h)

omit sectionInstance16 sectionInstance17 sectionInstance20 in
lemma pairMatrix_append [Fintype Γ] [DecidableEq Γ] [Fintype ι] (f : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (a b : Γ) :
    pairMatrix f (insert b A) (appendPoint e a) =
      futureChild (pairMatrix f (insert b A) e)
        (fun i => f (insert (e i) (insert a (insert b A)))) := by
  ext i j
  cases i <;> cases j <;> simp [pairMatrix, appendPoint, futureChild, Set.insert_comm]

omit sectionInstance20 sectionInstance21 in
lemma slotTotal_parent [Fintype ι] [DecidableEq ι] (ps : List (Γ × Γ)) (f : Set Γ → ℝ) (A : Set Γ)
    (e : ι → Γ) (p : Γ × Γ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e) :
    ∀ i, slotTotal (p::ps) f (insert (e i) A) =
      slotTotal ps f (insert (e i) (insert p.2 A)) +
      slotTotal ps f (insert (e i) (insert p.1 A)) := by
  intro i
  rw [slotTotal_cons p ps f _ hp]
  · rw [Set.insert_comm p.1, Set.insert_comm p.2, add_comm]
  · intro h
    exact h.elim (fun h => ha (Or.inr ⟨i,h.symm⟩)) (fun h => ha (Or.inl h))
  · intro h
    exact h.elim (fun h => hb (Or.inr ⟨i,h.symm⟩)) (fun h => hb (Or.inl h))

omit sectionInstance20 in
lemma pairMatrix_parent [Fintype ι] (ps : List (Γ × Γ)) (f : Set Γ → ℝ) (A : Set Γ)
    (e : ι → Γ) (p : Γ × Γ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e) :
    pairMatrix (slotTotal (p::ps) f) A e =
      pairMatrix (slotTotal ps f) (insert p.2 A) e +
      pairMatrix (slotTotal ps f) (insert p.1 A) e := by
  ext i j
  by_cases hij : i = j
  · subst j; simp [pairMatrix]
  simp only [pairMatrix, hij, ite_false, Matrix.add_apply]
  rw [slotTotal_cons p ps f _ hp]
  · rw [Set.insert_comm p.1 (e i), Set.insert_comm p.1 (e j),
      Set.insert_comm p.2 (e i), Set.insert_comm p.2 (e j), add_comm]
  · intro h
    rcases h with h | h | h
    · exact ha (Or.inr ⟨i,h.symm⟩)
    · exact ha (Or.inr ⟨j,h.symm⟩)
    · exact ha (Or.inl h)
  · intro h
    rcases h with h | h | h
    · exact hb (Or.inr ⟨i,h.symm⟩)
    · exact hb (Or.inr ⟨j,h.symm⟩)
    · exact hb (Or.inl h)

lemma slot_future_conservation (ps : List (Γ × Γ)) (f : Set Γ → ℝ) (A : Set Γ)
    (e : ι → Γ) (p : Γ × Γ) (h : ι → ℝ) (c : ℝ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e) :
    (pairMatrix (slotTotal ps f) (insert p.2 A) (appendPoint e p.1)).toBilin'
      (extendVector h c) (extendVector h c) +
    (pairMatrix (slotTotal ps f) (insert p.1 A) (appendPoint e p.2)).toBilin'
      (extendVector h (-c)) (extendVector h (-c)) =
    (pairMatrix (slotTotal (p::ps) f) A e).toBilin' h h := by
  rw [pairMatrix_append, pairMatrix_append, pairMatrix_parent ps f A e p hp ha hb]
  have heq : (fun i => slotTotal ps f (insert (e i) (insert p.2 (insert p.1 A)))) =
      (fun i => slotTotal ps f (insert (e i) (insert p.1 (insert p.2 A)))) := by
    simp only [Set.insert_comm p.2 p.1]
  rw [heq]
  exact future_conservation _ _ _ h c

noncomputable def transportDemand (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) : ℝ :=
  ∑ i, h i * slotTotal ps (fun S => f S*H S) (insert (e i) A)

noncomputable def transportPotential (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (W : Γ → ℝ) : ℝ :=
  ∑ i, slotTotal ps f (insert (e i) A) * (h i)^2 / W (e i)

def slotPunctures : List (Γ × Γ) → List ((Γ × Γ) × List (Γ × Γ))
  | [] => []
  | p::ps => (p,ps) :: (slotPunctures ps).map (fun x => (x.1,p::x.2))

noncomputable def transportCorrection (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (W : Γ → ℝ) : ℝ :=
  ((slotPunctures ps).map (fun x =>
    (pairMatrix (slotTotal x.2 f) A e).toBilin' h h / W x.1.1)).sum

noncomputable def transportEnergy {ι : Type*} [Fintype ι] (ps : List (Γ × Γ))
    (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ) : ℝ :=
  match ps with
  | [] => cliqueEnergy (fun i => f (insert (e i) A)) (fun i => W (e i))
      (fun i => H (insert (e i) A))
  | p::ps => transportEnergy ps f H (insert p.2 A) (appendPoint e p.1) W +
      transportEnergy ps f H (insert p.1 A) (appendPoint e p.2) W
termination_by ps.length

omit sectionInstance16 sectionInstance17 in
lemma transportEnergy_nil [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
    (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ) :
    transportEnergy [] f H A e W =
      cliqueEnergy (fun i => f (insert (e i) A)) (fun i => W (e i))
      (fun i => H (insert (e i) A)) := by rw [transportEnergy]

omit sectionInstance16 sectionInstance17 in
lemma transportEnergy_cons [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
    (p : Γ × Γ) (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ) :
    transportEnergy (p::ps) f H A e W =
      transportEnergy ps f H (insert p.2 A) (appendPoint e p.1) W +
      transportEnergy ps f H (insert p.1 A) (appendPoint e p.2) W := by rw [transportEnergy]

lemma transportDemand_split (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (p : Γ × Γ) (h : ι → ℝ) (c : ℝ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e) :
    transportDemand ps f H (insert p.2 A) (appendPoint e p.1) (extendVector h c) +
    transportDemand ps f H (insert p.1 A) (appendPoint e p.2) (extendVector h (-c)) =
    transportDemand (p::ps) f H A e h := by
  unfold transportDemand
  simp only [Fintype.sum_option, extendVector, appendPoint]
  rw [Set.insert_comm p.2 p.1]
  simp_rw [slotTotal_parent ps (fun S => f S*H S) A e p hp ha hb]
  simp only [mul_add, Finset.sum_add_distrib, neg_mul]
  ring

lemma transportCorrection_split (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (p : Γ × Γ) (h : ι → ℝ) (c : ℝ) (W : Γ → ℝ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e) :
    transportCorrection (p::ps) f A e h W =
      (pairMatrix (slotTotal ps f) A e).toBilin' h h / W p.1 +
      (transportCorrection ps f (insert p.2 A) (appendPoint e p.1) (extendVector h c) W +
       transportCorrection ps f (insert p.1 A) (appendPoint e p.2) (extendVector h (-c)) W) := by
  simp only [transportCorrection, slotPunctures, List.map_cons, List.map_map, List.sum_cons]
  rw [← List.sum_map_add]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp
  rw [← add_div, slot_future_conservation x.2 f A e p h c hp ha hb]

lemma transportPotential_split (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (p : Γ × Γ) (h : ι → ℝ) (X u : ℝ) (W : Γ → ℝ)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A ∪ Set.range e) (hb : p.2 ∉ A ∪ Set.range e)
    (hu : u = slotTotal ps f (insert p.1 (insert p.2 A))) (hu0 : u ≠ 0)
    (hw : W p.1 = W p.2) (hw0 : W p.1 ≠ 0) :
    transportPotential ps f (insert p.2 A) (appendPoint e p.1) (extendVector h (-X/u)) W +
    transportPotential ps f (insert p.1 A) (appendPoint e p.2) (extendVector h (X/u)) W =
      transportPotential (p::ps) f A e h W + 2*X^2/(u*W p.1) := by
  unfold transportPotential
  simp only [Fintype.sum_option, extendVector, appendPoint]
  rw [Set.insert_comm p.2 p.1, ← hu, ← hw]
  simp_rw [slotTotal_parent ps f A e p hp ha hb]
  simp only [add_mul, add_div, Finset.sum_add_distrib]
  field_simp
  ring

theorem transport_linear_bound (ps : List (Γ × Γ)) :
    ∀ {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      (f H : Set Γ → ℝ) (A : Set Γ) (e : κ → Γ) (h : κ → ℝ) (W : Γ → ℝ),
      (∀ S, 0 < f S) → HasSlotSignature f → Function.Injective e →
      (∀ i, e i ∉ A) → SlotsFresh ps (A ∪ Set.range e) →
      (∀ i, 0 < W i) → (∀ p ∈ ps, W p.1 = W p.2) →
      (∑ i, slotTotal ps f (insert (e i) A)*h i = 0) →
      2*transportDemand ps f H A e h ≤
        transportPotential ps f A e h W - transportCorrection ps f A e h W +
          transportEnergy ps f H A e W := by
  induction ps with
  | nil =>
    intro κ _ _ _ f H A e h W hf _ _ _ _ hW _ hbal
    have hb : ∑ i, f (insert (e i) A)*h i = 0 := hbal
    have hl := clique_linear_bound (fun i => f (insert (e i) A)) (fun i => W (e i)) h
      (fun i => H (insert (e i) A)) (fun i => hf _) (fun i => hW _) hb
    simpa [transportDemand, transportPotential, transportCorrection, slotPunctures,
      slotTotal, coeffDerivs, transportEnergy_nil, mul_comm, mul_left_comm, mul_assoc] using hl
  | cons p ps ih =>
    intro κ _ _ _ f H A e h W hf hSig he heA hFresh hW hw hbal
    obtain ⟨hab,ha,hb,ht⟩ := hFresh
    have hFresh' : SlotsFresh (p::ps) (A ∪ Set.range e) := ⟨hab,ha,hb,ht⟩
    obtain ⟨hfa,hfb⟩ := slotsFresh_child e A p ps hFresh'
    let sa : κ → ℝ := fun i => slotTotal ps f (insert (e i) (insert p.2 A))
    let sb : κ → ℝ := fun i => slotTotal ps f (insert (e i) (insert p.1 A))
    let u : ℝ := slotTotal ps f (insert p.1 (insert p.2 A))
    let X : ℝ := ∑ i, h i*sa i
    let c : ℝ := -X/u
    have hu : 0 < u := slotTotal_pos ps f hf _
      (ht.mono (Set.insert_subset_insert (Set.insert_subset_insert Set.subset_union_left)))
    have hb0 : (∑ i, (sa i+sb i)*h i) = 0 := by
      simpa only [slotTotal_parent ps f A e p hab ha hb] using hbal
    have hXb : (∑ i, h i*sb i) = -X := by
      simp only [add_mul, Finset.sum_add_distrib] at hb0
      have ha' : (∑ i, sa i*h i) = X := by dsimp [X]; apply Finset.sum_congr rfl; intro i _; ring
      have hb' : (∑ i, sb i*h i) = ∑ i, h i*sb i := by apply Finset.sum_congr rfl; intro i _; ring
      rw [ha',hb'] at hb0
      linarith
    have hcB : -c = -(∑ i, h i*sb i)/u := by rw [hXb]; dsimp [c]; ring
    have hba : ∑ i, slotTotal ps f (insert (appendPoint e p.1 i) (insert p.2 A)) *
        extendVector h c i = 0 := by
      have hc := child_balance sa h u (ne_of_gt hu)
      simp only [Fintype.sum_option, extendVector] at hc
      simpa only [Fintype.sum_option, extendVector, appendPoint, sa, u, c, X] using hc
    have hbb : ∑ i, slotTotal ps f (insert (appendPoint e p.2 i) (insert p.1 A)) *
        extendVector h (-c) i = 0 := by
      rw [hcB]
      have hc := child_balance sb h u (ne_of_gt hu)
      simp only [Fintype.sum_option, extendVector] at hc
      simpa only [Fintype.sum_option, extendVector, appendPoint, u, sb, Set.insert_comm p.2 p.1] using hc
    have hwa := hw p (List.mem_cons_self ..)
    have hwt : ∀ p ∈ ps, W p.1 = W p.2 := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    have hla := ih f H (insert p.2 A) (appendPoint e p.1) (extendVector h c) W
      hf hSig (appendPoint_injective e p.1 he (fun h => ha (Or.inr h)))
      (appendPoint_fresh e A p.1 p.2 heA hab (fun h => ha (Or.inl h))
        (fun h => hb (Or.inr h))) hfa hW hwt hba
    have hlb := ih f H (insert p.1 A) (appendPoint e p.2) (extendVector h (-c)) W
      hf hSig (appendPoint_injective e p.2 he (fun h => hb (Or.inr h)))
      (appendPoint_fresh e A p.2 p.1 heA hab.symm (fun h => hb (Or.inl h))
        (fun h => ha (Or.inr h))) hfb hW hwt hbb
    have hsplit := split_bound (pairMatrix (slotTotal ps f) A e) sa sb h u hu
      (pairMatrix_symm _ A e) (slot_split_signature f hSig ps A e p.1 p.2 he heA hab ha hb) hb0
    have hcost : 2*X^2/(u*W p.1) ≤
        -(pairMatrix (slotTotal ps f) A e).toBilin' h h / W p.1 := by
      simpa only [X, div_div] using div_le_div_of_nonneg_right hsplit (hW p.1).le
    have hpot := transportPotential_split ps f A e p h X u W hab ha hb rfl
      (ne_of_gt hu) hwa (ne_of_gt (hW p.1))
    have hcN : X/u = -c := by dsimp [c]; ring
    rw [hcN] at hpot
    change transportPotential ps f (insert p.2 A) (appendPoint e p.1) (extendVector h c) W +
      transportPotential ps f (insert p.1 A) (appendPoint e p.2) (extendVector h (-c)) W = _ at hpot
    rw [← transportDemand_split ps f H A e p h c hab ha hb,
      transportEnergy_cons, transportCorrection_split ps f A e p h c W hab ha hb]
    rw [neg_div] at hcost
    linarith

end RecursiveTransport

section TransportRoot
open scoped BigOperators Classical Matrix
variable {Γ ι : Type*} [sectionInstance22 : Fintype Γ] [sectionInstance23 : DecidableEq Γ]
  [Fintype ι] [sectionInstance25 : DecidableEq ι]

omit sectionInstance25 in
lemma transportDemand_smul [DecidableEq ι] (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (c : ℝ) :
    transportDemand ps f H A e (c • h) = c * transportDemand ps f H A e h := by
  simp [transportDemand, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

omit sectionInstance25 in
lemma transportPotential_smul [DecidableEq ι] (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (W : Γ → ℝ) (c : ℝ) :
    transportPotential ps f A e (c • h) W = c^2 * transportPotential ps f A e h W := by
  unfold transportPotential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma transportCorrection_smul (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (W : Γ → ℝ) (c : ℝ) :
    transportCorrection ps f A e (c • h) W = c^2 * transportCorrection ps f A e h W := by
  unfold transportCorrection
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

lemma squared_le_of_linear_scalings (D C E : ℝ) (hC : 0 < C)
    (h : ∀ t : ℝ, 2*t*D ≤ t^2*C + E) : D^2 ≤ C*E := by
  have ht := h (D/C)
  have ht' := (mul_le_mul_of_nonneg_right ht hC.le)
  field_simp at ht'
  nlinarith

theorem transport_squared_bound [Nonempty ι] (ps : List (Γ × Γ))
    (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (h : ι → ℝ) (W : Γ → ℝ)
    (hf : ∀ S, 0 < f S) (hSig : HasSlotSignature f) (he : Function.Injective e)
    (heA : ∀ i, e i ∉ A) (hps : SlotsFresh ps (A ∪ Set.range e))
    (hW : ∀ i, 0 < W i) (hw : ∀ p ∈ ps, W p.1 = W p.2)
    (hbal : ∑ i, slotTotal ps f (insert (e i) A)*h i = 0)
    (hC : 0 < transportPotential ps f A e h W - transportCorrection ps f A e h W) :
    (transportDemand ps f H A e h)^2 ≤
      (transportPotential ps f A e h W - transportCorrection ps f A e h W) *
        transportEnergy ps f H A e W := by
  apply squared_le_of_linear_scalings _ _ _ hC
  intro t
  have hbal' : ∑ i, slotTotal ps f (insert (e i) A)*(t • h) i = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm _ t, ← Finset.mul_sum, hbal, mul_zero]
  have ht := transport_linear_bound ps f H A e (t • h) W hf hSig he heA hps hW hw hbal'
  rw [transportDemand_smul,transportPotential_smul,transportCorrection_smul] at ht
  nlinarith

lemma slotTotal_nonneg (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (hf : ∀ S, 0 ≤ f S) (A : Set Γ) : 0 ≤ slotTotal ps f A := by
  induction ps generalizing A with
  | nil => exact hf A
  | cons p ps ih =>
    change 0 ≤ coeffDeriv (pairDirection p) (slotTotal ps f) A
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (slotDirection_nonneg _ i) (ih _)

def rootEmbedding (p d : Γ) : Bool → Γ := fun b => if b then d else p

omit sectionInstance22 sectionInstance23 in
lemma rootEmbedding_injective [Fintype Γ] [DecidableEq Γ] (p d : Γ) (hpd : p ≠ d) :
    Function.Injective (rootEmbedding p d) := by
  intro i j h
  cases i <;> cases j <;> simp_all [rootEmbedding]

noncomputable def rootDemand (sp sd : ℝ) : Bool → ℝ :=
  fun b => if b then -(1/sd) else 1/sp

noncomputable def rootCoefficient (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (p d : Γ) (W : Γ → ℝ) : ℝ :=
  let sp := slotTotal ps f (insert p A)
  let sd := slotTotal ps f (insert d A)
  1/(sp*W p) + 1/(sd*W d) + 2/(sp*sd)*
    ((slotPunctures ps).map (fun x => slotTotal x.2 f (insert p (insert d A))/W x.1.1)).sum

lemma rootPotential (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (p d : Γ) (W : Γ → ℝ)
    (hsp : slotTotal ps f (insert p A) ≠ 0) (hsd : slotTotal ps f (insert d A) ≠ 0) :
    transportPotential ps f A (rootEmbedding p d)
      (rootDemand (slotTotal ps f (insert p A)) (slotTotal ps f (insert d A))) W =
    1/(slotTotal ps f (insert p A)*W p) + 1/(slotTotal ps f (insert d A)*W d) := by
  simp only [transportPotential, Fintype.sum_bool, rootEmbedding, rootDemand,
    Bool.false_eq_true, ite_false, ite_true]
  field_simp
  ; ring

lemma rootCorrection (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (A : Set Γ) (p d : Γ) (W : Γ → ℝ) (sp sd : ℝ) :
    transportCorrection ps f A (rootEmbedding p d) (rootDemand sp sd) W =
      -(2/(sp*sd)*((slotPunctures ps).map
        (fun x => slotTotal x.2 f (insert p (insert d A))/W x.1.1)).sum) := by
  unfold transportCorrection
  rw [← neg_mul, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Matrix.toBilin'_apply, Fintype.sum_bool, pairMatrix, rootEmbedding,
    rootDemand, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
    Set.insert_comm d p]
  ring

lemma rootCoefficient_pos (ps : List (Γ × Γ)) (f : Set Γ → ℝ)
    (hf : ∀ S, 0 < f S) (A : Set Γ) (p d : Γ) (W : Γ → ℝ)
    (hps : SlotsFresh ps (A ∪ Set.range (rootEmbedding p d))) (hW : ∀ i, 0 < W i) :
    0 < rootCoefficient ps f A p d W := by
  have hfp : SlotsFresh ps (insert p A) := hps.mono (by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨false,rfl⟩
    · exact Or.inl hx)
  have hfd : SlotsFresh ps (insert d A) := hps.mono (by
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨true,rfl⟩
    · exact Or.inl hx)
  have hp := slotTotal_pos ps f hf _ hfp
  have hd := slotTotal_pos ps f hf _ hfd
  unfold rootCoefficient
  apply add_pos_of_pos_of_nonneg
  · exact add_pos (one_div_pos.mpr (mul_pos hp (hW p)))
      (one_div_pos.mpr (mul_pos hd (hW d)))
  · apply mul_nonneg (div_nonneg (by norm_num) (mul_pos hp hd).le)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact div_nonneg (slotTotal_nonneg _ f (fun S => (hf S).le) _) (hW _).le

theorem transport_root_bound (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (p d : Γ) (W : Γ → ℝ)
    (hf : ∀ S, 0 < f S) (hSig : HasSlotSignature f)
    (hpd : p ≠ d) (hpA : p ∉ A) (hdA : d ∉ A)
    (hps : SlotsFresh ps (A ∪ Set.range (rootEmbedding p d)))
    (hW : ∀ i, 0 < W i) (hw : ∀ p ∈ ps, W p.1 = W p.2) :
    (slotTotal ps (fun S => f S*H S) (insert p A) / slotTotal ps f (insert p A) -
      slotTotal ps (fun S => f S*H S) (insert d A) / slotTotal ps f (insert d A))^2 ≤
    rootCoefficient ps f A p d W * transportEnergy ps f H A (rootEmbedding p d) W := by
  have heA : ∀ i, rootEmbedding p d i ∉ A := by
    intro i; cases i <;> assumption
  have hfresh : ∀ i, SlotsFresh ps (insert (rootEmbedding p d i) A) := by
    intro i
    apply hps.mono
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨i,rfl⟩
    · exact Or.inl hx
  have hsp := slotTotal_pos ps f hf _ (hfresh false)
  have hsd := slotTotal_pos ps f hf _ (hfresh true)
  change 0 < slotTotal ps f (insert p A) at hsp
  change 0 < slotTotal ps f (insert d A) at hsd
  let h := rootDemand (slotTotal ps f (insert p A)) (slotTotal ps f (insert d A))
  have hbal : ∑ i, slotTotal ps f (insert (rootEmbedding p d i) A)*h i = 0 := by
    simp [h,rootDemand,rootEmbedding, ne_of_gt hsp, ne_of_gt hsd]
  have hcoef : transportPotential ps f A (rootEmbedding p d) h W -
      transportCorrection ps f A (rootEmbedding p d) h W = rootCoefficient ps f A p d W := by
    dsimp [h]
    rw [rootPotential ps f A p d W (ne_of_gt hsp) (ne_of_gt hsd), rootCorrection]
    simp only [rootCoefficient, sub_neg_eq_add]
  have ht := transport_squared_bound ps f H A (rootEmbedding p d) h W hf hSig
    (rootEmbedding_injective p d hpd) heA hps hW hw hbal
    (by rw [hcoef]; exact rootCoefficient_pos ps f hf A p d W hps hW)
  rw [hcoef] at ht
  simpa [transportDemand,h,rootDemand,rootEmbedding,Fintype.sum_bool,div_eq_mul_inv,
    mul_comm,sub_eq_add_neg,add_comm] using ht

end TransportRoot

section TransportGraph
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance26 : Fintype Γ] [sectionInstance27 : DecidableEq Γ]

def ExchangeAdjacent (S T : Set Γ) : Prop :=
  ∃ (A : Set Γ) (a b : Γ), a ≠ b ∧ a ∉ A ∧ b ∉ A ∧
    S = insert a A ∧ T = insert b A

noncomputable def slotVertices {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ) : Finset (Set Γ) :=
  match ps with
  | [] => Finset.univ.image (fun i => insert (e i) A)
  | p::ps => slotVertices ps (insert p.2 A) (appendPoint e p.1) ∪
      slotVertices ps (insert p.1 A) (appendPoint e p.2)
termination_by ps.length

noncomputable def transportEdges {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ) : Finset (Set Γ × Set Γ) :=
  match ps with
  | [] => (Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2)).image
      (fun ij => (insert (e ij.1) A, insert (e ij.2) A))
  | p::ps => transportEdges ps (insert p.2 A) (appendPoint e p.1) ∪
      transportEdges ps (insert p.1 A) (appendPoint e p.2)
termination_by ps.length

noncomputable def missingMultiplier {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (e : ι → Γ) (W : Γ → ℝ) (S : Set Γ) : ℝ :=
  (∑ i, if e i ∈ S then W (e i) else 0) +
    (ps.map (fun p => if p.1 ∈ S ∧ p.2 ∈ S then W p.1 else 0)).sum

omit sectionInstance26 sectionInstance27 in
lemma transportEdges_fixed [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set Γ) (e : ι → Γ)
      (ST : Set Γ × Set Γ), ST ∈ transportEdges ps A e →
      A ⊆ ST.1 ∩ ST.2 := by
  induction ps with
  | nil =>
    intro ι _ _ A e ST h
    rw [transportEdges] at h
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp h
    exact Set.subset_inter (Set.subset_insert _ _) (Set.subset_insert _ _)
  | cons p ps ih =>
    intro ι _ _ A e ST h
    rw [transportEdges] at h
    rcases Finset.mem_union.mp h with h | h
    · exact (Set.subset_insert p.2 A).trans (ih _ _ _ h)
    · exact (Set.subset_insert p.1 A).trans (ih _ _ _ h)

lemma transportEdges_not_holes (ps : List (Γ × Γ)) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set Γ) (e : ι → Γ),
      Function.Injective e → (∀ i, e i ∉ A) → SlotsFresh ps (A ∪ Set.range e) →
      ∀ ST ∈ transportEdges ps A e, ∀ i, e i ∉ ST.1 ∩ ST.2 := by
  induction ps with
  | nil =>
    intro ι _ _ A e he heA _ ST h i
    rw [transportEdges] at h
    obtain ⟨ij,hij,rfl⟩ := Finset.mem_image.mp h
    have hij' := (Finset.mem_filter.mp hij).2
    intro ⟨hi,hj⟩
    have hi' : e i = e ij.1 := hi.resolve_right (heA i)
    have hj' : e i = e ij.2 := hj.resolve_right (heA i)
    exact hij' ((he hi').symm.trans (he hj'))
  | cons p ps ih =>
    intro ι _ _ A e he heA hps ST h i
    obtain ⟨hab,ha,hb,ht⟩ := hps
    have hps' : SlotsFresh (p::ps) (A ∪ Set.range e) := ⟨hab,ha,hb,ht⟩
    obtain ⟨hfa,hfb⟩ := slotsFresh_child e A p ps hps'
    rw [transportEdges] at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih (insert p.2 A) (appendPoint e p.1)
        (appendPoint_injective e p.1 he (fun h => ha (Or.inr h)))
        (appendPoint_fresh e A p.1 p.2 heA hab (fun h => ha (Or.inl h))
          (fun h => hb (Or.inr h))) hfa ST h (some i)
    · exact ih (insert p.1 A) (appendPoint e p.2)
        (appendPoint_injective e p.2 he (fun h => hb (Or.inr h)))
        (appendPoint_fresh e A p.2 p.1 heA hab.symm (fun h => hb (Or.inl h))
          (fun h => ha (Or.inr h))) hfb ST h (some i)

lemma transportEdges_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ) (p : Γ × Γ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A)
    (hps : SlotsFresh (p::ps) (A ∪ Set.range e)) :
    Disjoint (transportEdges ps (insert p.2 A) (appendPoint e p.1))
      (transportEdges ps (insert p.1 A) (appendPoint e p.2)) := by
  apply Finset.disjoint_left.mpr
  intro ST ha hb
  have hfix := transportEdges_fixed ps (insert p.2 A) (appendPoint e p.1) ST ha
  obtain ⟨hab,hpa,hpb,ht⟩ := hps
  have hps' : SlotsFresh (p::ps) (A ∪ Set.range e) := ⟨hab,hpa,hpb,ht⟩
  have hn := transportEdges_not_holes ps (insert p.1 A) (appendPoint e p.2)
    (appendPoint_injective e p.2 he (fun h => hpb (Or.inr h)))
    (appendPoint_fresh e A p.2 p.1 heA hab.symm (fun h => hpb (Or.inl h))
      (fun h => hpa (Or.inr h))) (slotsFresh_child e A p ps hps').2 ST hb none
  exact hn (hfix (Set.mem_insert _ _))

omit sectionInstance26 sectionInstance27 in
lemma missingMultiplier_child_left [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (p : Γ × Γ) (e : ι → Γ) (W : Γ → ℝ)
    (S : Set Γ) (hb : p.2 ∈ S) :
    missingMultiplier (p::ps) e W S = missingMultiplier ps (appendPoint e p.1) W S := by
  simp only [missingMultiplier, List.map_cons, List.sum_cons, Fintype.sum_option, appendPoint]
  simp only [hb, and_true]
  ac_rfl

omit sectionInstance26 sectionInstance27 in
lemma missingMultiplier_child_right [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (p : Γ × Γ) (e : ι → Γ) (W : Γ → ℝ)
    (S : Set Γ) (ha : p.1 ∈ S) (hw : W p.1 = W p.2) :
    missingMultiplier (p::ps) e W S = missingMultiplier ps (appendPoint e p.2) W S := by
  simp only [missingMultiplier, List.map_cons, List.sum_cons, Fintype.sum_option, appendPoint]
  simp only [ha, true_and, hw]
  ac_rfl

omit sectionInstance26 in
lemma missingMultiplier_leaf [Fintype Γ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ) (he : Function.Injective e)
    (heA : ∀ i, e i ∉ A) (i : ι) :
    missingMultiplier [] e W (insert (e i) A) = W (e i) := by
  simp [missingMultiplier, Set.mem_insert_iff, he.eq_iff, heA]

omit sectionInstance26 sectionInstance27 in
lemma insert_embedding_injective [Fintype Γ] [DecidableEq Γ] {ι : Type*} (A : Set Γ) (e : ι → Γ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A) :
    Function.Injective (fun i => insert (e i) A) := by
  intro i j hij
  apply he
  have hi : e i ∈ insert (e j) A := (Set.ext_iff.mp hij (e i)).mp (Set.mem_insert _ _)
  exact hi.resolve_right (heA i)

noncomputable def slotEdgeEnergy {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (e : ι → Γ) (W : Γ → ℝ)
    (f H : Set Γ → ℝ) (ST : Set Γ × Set Γ) : ℝ :=
  min (missingMultiplier ps e W ST.1 * f ST.1)
      (missingMultiplier ps e W ST.2 * f ST.2) * (H ST.1-H ST.2)^2

lemma offdiag_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → ℝ) (hE : ∀ i, E i i = 0) :
    ∑ ij ∈ Finset.univ.filter (fun ij : ι × ι => ij.1 ≠ ij.2), E ij.1 ij.2 =
      ∑ i, ∑ j, E i j := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j; simp [hE]
  · simp [hij]

lemma transportEnergy_leaf_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A) :
    transportEnergy [] f H A e W =
      (∑ ST ∈ transportEdges [] A e, slotEdgeEnergy [] e W f H ST)/2 := by
  have hi := insert_embedding_injective A e he heA
  have hp : Function.Injective (fun ij : ι × ι => (insert (e ij.1) A, insert (e ij.2) A)) := by
    intro ij kl h
    exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  rw [transportEnergy_nil, transportEdges, Finset.sum_image (fun _ _ _ _ h => hp h)]
  simp only [slotEdgeEnergy, missingMultiplier_leaf A e W he heA]
  rw [offdiag_sum (fun i j => min (W (e i)*f (insert (e i) A))
    (W (e j)*f (insert (e j) A)) * (H (insert (e i) A)-H (insert (e j) A))^2)
    (fun i => by simp)]
  rfl

lemma transportEnergy_eq_sum (ps : List (Γ × Γ)) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f H : Set Γ → ℝ)
      (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ),
    Function.Injective e → (∀ i, e i ∉ A) → SlotsFresh ps (A ∪ Set.range e) →
    (∀ p ∈ ps, W p.1 = W p.2) →
    transportEnergy ps f H A e W =
      (∑ ST ∈ transportEdges ps A e, slotEdgeEnergy ps e W f H ST)/2 := by
  induction ps with
  | nil =>
    intro ι _ _ f H A e W he heA _ _
    exact transportEnergy_leaf_eq_sum f H A e W he heA
  | cons p ps ih =>
    intro ι _ _ f H A e W he heA hps hw
    obtain ⟨hab,ha,hb,ht⟩ := hps
    have hps' : SlotsFresh (p::ps) (A ∪ Set.range e) := ⟨hab,ha,hb,ht⟩
    obtain ⟨hfa,hfb⟩ := slotsFresh_child e A p ps hps'
    have hwt : ∀ p ∈ ps, W p.1 = W p.2 := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [transportEnergy_cons,
      ih f H (insert p.2 A) (appendPoint e p.1) W
        (appendPoint_injective e p.1 he (fun h => ha (Or.inr h)))
        (appendPoint_fresh e A p.1 p.2 heA hab (fun h => ha (Or.inl h))
          (fun h => hb (Or.inr h))) hfa hwt,
      ih f H (insert p.1 A) (appendPoint e p.2) W
        (appendPoint_injective e p.2 he (fun h => hb (Or.inr h)))
        (appendPoint_fresh e A p.2 p.1 heA hab.symm (fun h => hb (Or.inl h))
          (fun h => ha (Or.inr h))) hfb hwt,
      transportEdges, Finset.sum_union (transportEdges_disjoint ps A e p he heA hps'), ← add_div]
    congr 1
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro ST hST
      have hfix := transportEdges_fixed ps (insert p.2 A) (appendPoint e p.1) ST hST
      have hm := hfix (Set.mem_insert _ _)
      simp only [slotEdgeEnergy, missingMultiplier_child_left ps p e W ST.1 hm.1,
        missingMultiplier_child_left ps p e W ST.2 hm.2]
    · apply Finset.sum_congr rfl
      intro ST hST
      have hfix := transportEdges_fixed ps (insert p.1 A) (appendPoint e p.2) ST hST
      have hm := hfix (Set.mem_insert _ _)
      simp only [slotEdgeEnergy, missingMultiplier_child_right ps p e W ST.1 hm.1
          (hw p (List.mem_cons_self ..)),
        missingMultiplier_child_right ps p e W ST.2 hm.2 (hw p (List.mem_cons_self ..))]

omit sectionInstance26 sectionInstance27 in
lemma transportEdges_states [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set Γ) (e : ι → Γ)
      (ST : Set Γ × Set Γ), ST ∈ transportEdges ps A e →
      ST.1 ∈ slotVertices ps A e ∧ ST.2 ∈ slotVertices ps A e := by
  induction ps with
  | nil =>
    intro ι _ _ A e ST h
    rw [transportEdges] at h
    obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp h
    rw [slotVertices]
    exact ⟨Finset.mem_image.mpr ⟨ij.1,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨ij.2,Finset.mem_univ _,rfl⟩⟩
  | cons p ps ih =>
    intro ι _ _ A e ST h
    rw [transportEdges] at h
    rw [slotVertices]
    rcases Finset.mem_union.mp h with h | h
    · have hh := ih _ _ _ h
      exact ⟨Finset.mem_union_left _ hh.1,Finset.mem_union_left _ hh.2⟩
    · have hh := ih _ _ _ h
      exact ⟨Finset.mem_union_right _ hh.1,Finset.mem_union_right _ hh.2⟩

lemma transportEdges_adjacent (ps : List (Γ × Γ)) :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set Γ) (e : ι → Γ),
    Function.Injective e → (∀ i, e i ∉ A) → SlotsFresh ps (A ∪ Set.range e) →
    ∀ ST ∈ transportEdges ps A e, ExchangeAdjacent ST.1 ST.2 := by
  induction ps with
  | nil =>
    intro ι _ _ A e he heA _ ST h
    rw [transportEdges] at h
    obtain ⟨ij,hij,rfl⟩ := Finset.mem_image.mp h
    exact ⟨A,e ij.1,e ij.2,fun h => (Finset.mem_filter.mp hij).2 (he h),
      heA _,heA _,rfl,rfl⟩
  | cons p ps ih =>
    intro ι _ _ A e he heA hps ST h
    obtain ⟨hab,ha,hb,ht⟩ := hps
    have hps' : SlotsFresh (p::ps) (A ∪ Set.range e) := ⟨hab,ha,hb,ht⟩
    obtain ⟨hfa,hfb⟩ := slotsFresh_child e A p ps hps'
    rw [transportEdges] at h
    rcases Finset.mem_union.mp h with h | h
    · exact ih (insert p.2 A) (appendPoint e p.1)
        (appendPoint_injective e p.1 he (fun h => ha (Or.inr h)))
        (appendPoint_fresh e A p.1 p.2 heA hab (fun h => ha (Or.inl h))
          (fun h => hb (Or.inr h))) hfa ST h
    · exact ih (insert p.1 A) (appendPoint e p.2)
        (appendPoint_injective e p.2 he (fun h => hb (Or.inr h)))
        (appendPoint_fresh e A p.2 p.1 heA hab.symm (fun h => hb (Or.inl h))
          (fun h => ha (Or.inr h))) hfb ST h

noncomputable def slotGraphEdges {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (A : Set Γ) (e : ι → Γ) : Finset (Set Γ × Set Γ) :=
  ((slotVertices ps A e).product (slotVertices ps A e)).filter
    (fun ST => ExchangeAdjacent ST.1 ST.2)

noncomputable def slotGraphEnergy {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ) : ℝ :=
  (∑ ST ∈ slotGraphEdges ps A e, slotEdgeEnergy ps e W f H ST)/2

omit sectionInstance26 sectionInstance27 in
lemma missingMultiplier_nonneg [Fintype Γ] [DecidableEq Γ] {ι : Type*} [Fintype ι]
    (ps : List (Γ × Γ)) (e : ι → Γ) (W : Γ → ℝ) (hW : ∀ i, 0 ≤ W i) (S : Set Γ) :
    0 ≤ missingMultiplier ps e W S := by
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp_all)
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> simp_all

lemma transportEnergy_le_graphEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ps : List (Γ × Γ)) (f H : Set Γ → ℝ) (A : Set Γ) (e : ι → Γ) (W : Γ → ℝ)
    (he : Function.Injective e) (heA : ∀ i, e i ∉ A)
    (hps : SlotsFresh ps (A ∪ Set.range e)) (hw : ∀ p ∈ ps, W p.1 = W p.2)
    (hf : ∀ S, 0 ≤ f S) (hW : ∀ i, 0 ≤ W i) :
    transportEnergy ps f H A e W ≤ slotGraphEnergy ps f H A e W := by
  rw [transportEnergy_eq_sum ps f H A e W he heA hps hw]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ST hST
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr (transportEdges_states ps A e ST hST),
      transportEdges_adjacent ps A e he heA hps ST hST⟩
  · intro ST _ _
    apply mul_nonneg _ (sq_nonneg _)
    exact le_min (mul_nonneg (missingMultiplier_nonneg ps e W hW ST.1) (hf _))
      (mul_nonneg (missingMultiplier_nonneg ps e W hW ST.2) (hf _))

theorem transport_graph_bound (ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (A : Set Γ) (p d : Γ) (W : Γ → ℝ)
    (hf : ∀ S, 0 < f S) (hSig : HasSlotSignature f)
    (hpd : p ≠ d) (hpA : p ∉ A) (hdA : d ∉ A)
    (hps : SlotsFresh ps (A ∪ Set.range (rootEmbedding p d)))
    (hW : ∀ i, 0 < W i) (hw : ∀ p ∈ ps, W p.1 = W p.2) :
    (slotTotal ps (fun S => f S*H S) (insert p A) / slotTotal ps f (insert p A) -
      slotTotal ps (fun S => f S*H S) (insert d A) / slotTotal ps f (insert d A))^2 ≤
    rootCoefficient ps f A p d W * slotGraphEnergy ps f H A (rootEmbedding p d) W := by
  apply (transport_root_bound ps f H A p d W hf hSig hpd hpA hdA hps hW hw).trans
  apply mul_le_mul_of_nonneg_left _ (rootCoefficient_pos ps f hf A p d W hps hW).le
  apply transportEnergy_le_graphEnergy ps f H A (rootEmbedding p d) W
    (rootEmbedding_injective p d hpd) _ hps hw (fun S => (hf S).le) (fun i => (hW i).le)
  intro i
  cases i <;> assumption

end TransportGraph

section CoefficientInequalities
open scoped BigOperators Classical Matrix
variable {ι : Type*} [sectionInstance28 : Fintype ι] [sectionInstance29 : DecidableEq ι]

omit sectionInstance29 in
lemma coeffDeriv_eq_sum_outside [DecidableEq ι] (a : ι → ℝ) (f : Set ι → ℝ) (A : Set ι) :
    coeffDeriv a f A = ∑ i : {i // i ∉ A}, a i.val * f (insert i.val A) := by
  classical
  unfold coeffDeriv
  let g : ι → ℝ := fun i => if i ∈ A then 0 else a i * f (insert i A)
  change (∑ i, g i) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∉ A) g]
  have hz : (∑ i : {i // ¬i ∉ A}, g i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [g, if_pos (not_not.mp i.property)]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [g, if_neg i.property]

lemma faceHessian_bilin_derivatives (f : Set ι → ℝ) (a b : ι → ℝ) (A : Set ι) :
    (faceHessian f A).toBilin' (fun i => a i.val) (fun i => b i.val) =
      coeffDeriv a (coeffDeriv b f) A := by
  classical
  rw [coeffDeriv_eq_sum_outside]
  simp only [Matrix.toBilin'_apply, faceHessian]
  apply Finset.sum_congr rfl
  intro i _
  unfold coeffDeriv
  let g : ι → ℝ := fun j => @ite ℝ (j ∈ insert i.val A)
      (Classical.propDecidable _) 0 (b j * f (insert j (insert i.val A)))
  change _ = a i.val * ∑ j, g j
  have heq : (∑ j, g j) = ∑ j : {j // j ∉ A}, g j.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∉ A) g]
    have hz : (∑ j : {j // ¬j ∉ A}, g j.val) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp only [g, if_pos (Set.mem_insert_of_mem _ (not_not.mp j.property))]
    rw [hz,add_zero]
  rw [heq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [g]
  by_cases hij : i = j
  · subst j; simp []
  · have hji : j.val ∉ insert i.val A := by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun h => hij (Subtype.ext h.symm),j.property⟩
    rw [if_neg hji]
    simp only [hij, ite_false]
    have hset : A ∪ {i.val,j.val} = insert j.val (insert i.val A) := by
      ext x; simp; tauto
    rw [hset]
    ring

lemma onePositive_pair_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : OnePositive B) (hS : B.IsSymm)
    (u v : V) (hu : 0 < B u u) : B u u * B v v ≤ (B u v)^2 := by
  have h := (le_div_iff₀ hu).mp (onePositive_quadratic_bound B hB hS u v hu)
  rw [hS.eq v u] at h
  nlinarith

lemma onePositive_triple_bound {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : OnePositive B) (hS : B.IsSymm)
    (u e v : V) (he : 0 < B e e) (hue : 0 < B u e) (hve : 0 < B v e)
    (hu : 0 ≤ B u u) (hv : 0 ≤ B v v) :
    B u v * B e e ≤ 2 * B u e * B v e := by
  have h := (le_div_iff₀ he).mp
    (onePositive_quadratic_bound B hB hS e ((B v e) • u + (B u e) • v) he)
  have hvu : B v u = B u v := hS.eq v u
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hvu] at h
  have hn₁ := mul_nonneg (mul_nonneg (sq_nonneg (B v e)) hu) he.le
  have hn₂ := mul_nonneg (mul_nonneg (sq_nonneg (B u e)) hv) he.le
  have hh : (2 * B u e * B v e) * (B u v * B e e) ≤
      (2 * B u e * B v e) * (2 * B u e * B v e) := by nlinarith [h,hn₁,hn₂]
  exact (mul_le_mul_iff_right₀ (mul_pos (mul_pos (by norm_num) hue) hve)).mp hh

lemma coeffDeriv_comm (a b : ι → ℝ) (f : Set ι → ℝ) (A : Set ι) :
    coeffDeriv a (coeffDeriv b f) A = coeffDeriv b (coeffDeriv a f) A := by
  rw [← faceHessian_bilin_derivatives, ← faceHessian_bilin_derivatives]
  exact (matrix_bilin_symm _ (faceHessian_symm f A)).eq _ _

lemma coeffDeriv_pair_twice (p : ι × ι) (f : Set ι → ℝ) (A : Set ι)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A) (hb : p.2 ∉ A) :
    coeffDeriv (pairDirection p) (coeffDeriv (pairDirection p) f) A =
      2 * f (insert p.1 (insert p.2 A)) := by
  unfold pairDirection
  rw [coeffDeriv_pair p.1 p.2 hp _ A ha hb]
  simp only [coeffDeriv_slot]
  simp [hp, hp.symm, ha, hb, Set.insert_comm, two_mul]

lemma faceHessian_nonnegative_vectors (f : Set ι → ℝ) (hf : ∀ S, 0 ≤ f S)
    (A : Set ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ (faceHessian f A).toBilin' (fun i => a i.val) (fun i => b i.val) := by
  simp only [Matrix.toBilin'_apply]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply mul_nonneg _ (hb _)
  apply mul_nonneg (ha _)
  unfold faceHessian
  split_ifs
  · exact le_rfl
  · exact hf _

theorem coefficient_pair (ps : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A : Set ι) (p r : ι × ι)
    (hpr : SlotsFresh (p::r::ps) A) :
    4 * slotTotal ps f (insert p.1 (insert p.2 A)) *
      slotTotal ps f (insert r.1 (insert r.2 A)) ≤
      (slotTotal (p::r::ps) f A)^2 := by
  obtain ⟨hp,hpa,hpb,hr,hra,hrb,hps⟩ := hpr
  have hra' : r.1 ∉ A := fun h => hra (Or.inr (Or.inr h))
  have hrb' : r.2 ∉ A := fun h => hrb (Or.inr (Or.inr h))
  let B := (faceHessian (slotTotal ps f) A).toBilin'
  let u : {i // i ∉ A} → ℝ := fun i => pairDirection p i.val
  let v : {i // i ∉ A} → ℝ := fun i => pairDirection r i.val
  have huu : B u u = 2 * slotTotal ps f (insert p.1 (insert p.2 A)) := by
    rw [faceHessian_bilin_derivatives]
    exact coeffDeriv_pair_twice p _ A hp hpa hpb
  have hvv : B v v = 2 * slotTotal ps f (insert r.1 (insert r.2 A)) := by
    rw [faceHessian_bilin_derivatives]
    exact coeffDeriv_pair_twice r _ A hr hra' hrb'
  have huv : B u v = slotTotal (p::r::ps) f A := by
    exact faceHessian_bilin_derivatives _ _ _ _
  have hpos : 0 < B u u := by
    rw [huu]
    apply mul_pos (by norm_num)
    apply slotTotal_pos ps f hf _ (hps.mono _)
    intro x hx
    simp only [Set.mem_insert_iff] at hx ⊢
    tauto
  have h := onePositive_pair_bound B (hsig ps A)
    (matrix_bilin_symm _ (faceHessian_symm _ _)) u v hpos
  rw [huu,hvv,huv] at h
  nlinarith

lemma SlotsFresh.tail {ps : List (ι × ι)} {p : ι × ι} {A : Set ι}
    (h : SlotsFresh (p::ps) A) : SlotsFresh ps A :=
  h.2.2.2.mono (by intro x hx; exact Or.inr (Or.inr hx))

omit sectionInstance28 sectionInstance29 in
lemma SlotsFresh.swap [Fintype ι] [DecidableEq ι] {ps : List (ι × ι)} {p r : ι × ι} {A : Set ι}
    (h : SlotsFresh (p::r::ps) A) : SlotsFresh (r::p::ps) A := by
  obtain ⟨hp,hpa,hpb,hr,hra,hrb,hps⟩ := h
  refine ⟨hr,?_,?_,hp,?_,?_,?_⟩
  · exact fun hx => hra (Or.inr (Or.inr hx))
  · exact fun hx => hrb (Or.inr (Or.inr hx))
  · simp only [Set.mem_insert_iff, not_or] at hra hrb ⊢
    exact ⟨Ne.symm hra.1,Ne.symm hrb.1,hpa⟩
  · simp only [Set.mem_insert_iff, not_or] at hra hrb ⊢
    exact ⟨Ne.symm hra.2.1,Ne.symm hrb.2.1,hpb⟩
  · convert hps using 1 ; ext x ; simp ; tauto

lemma coeffDeriv_pair_repeated (p r : ι × ι) (f : Set ι → ℝ) (A : Set ι)
    (hp : p.1 ≠ p.2) (ha : p.1 ∉ A) (hb : p.2 ∉ A) :
    coeffDeriv (pairDirection r) (coeffDeriv (pairDirection p)
      (coeffDeriv (pairDirection p) f)) A =
    2 * coeffDeriv (pairDirection r) f (insert p.1 (insert p.2 A)) := by
  rw [coeffDeriv_comm (pairDirection r) (pairDirection p)]
  have h : coeffDeriv (pairDirection r) (coeffDeriv (pairDirection p) f) =
      coeffDeriv (pairDirection p) (coeffDeriv (pairDirection r) f) := by
    funext S
    exact coeffDeriv_comm _ _ _ _
  rw [h, coeffDeriv_pair_twice p _ A hp ha hb]

theorem coefficient_triple (ps : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A : Set ι) (p r t : ι × ι)
    (hprt : SlotsFresh (p::r::t::ps) A) :
    slotTotal (t::ps) f (insert r.1 (insert r.2 A)) *
      slotTotal (p::ps) f (insert t.1 (insert t.2 A)) ≤
    slotTotal (p::r::t::ps) f A *
      slotTotal (r::ps) f (insert t.1 (insert t.2 A)) := by
  have hrt := hprt.tail
  have ht := hrt.tail
  have hr := hrt.1
  have hra := hrt.2.1
  have hrb := hrt.2.2.1
  have htr : SlotsFresh (r::ps) (insert t.1 (insert t.2 A)) := hrt.swap.2.2.2
  let g := slotTotal ps f
  let B := (faceHessian (coeffDeriv (pairDirection t) g) A).toBilin'
  let u : {i // i ∉ A} → ℝ := fun i => pairDirection p i.val
  let e : {i // i ∉ A} → ℝ := fun i => pairDirection r i.val
  let v : {i // i ∉ A} → ℝ := fun i => pairDirection t i.val
  have hee : B e e = 2 * slotTotal (t::ps) f (insert r.1 (insert r.2 A)) := by
    rw [faceHessian_bilin_derivatives]
    exact coeffDeriv_pair_twice r _ A hr hra hrb
  have hue : B u e = slotTotal (p::r::t::ps) f A :=
    faceHessian_bilin_derivatives _ _ _ _
  have hve : B v e = 2 * slotTotal (r::ps) f (insert t.1 (insert t.2 A)) := by
    rw [faceHessian_bilin_derivatives, coeffDeriv_comm (pairDirection t) (pairDirection r)]
    exact coeffDeriv_pair_repeated t r _ A ht.1 ht.2.1 ht.2.2.1
  have huv : B u v = 2 * slotTotal (p::ps) f (insert t.1 (insert t.2 A)) := by
    rw [faceHessian_bilin_derivatives]
    exact coeffDeriv_pair_repeated t p _ A ht.1 ht.2.1 ht.2.2.1
  have hepos : 0 < B e e := by
    rw [hee]
    exact mul_pos (by norm_num) (slotTotal_pos _ f hf _ hrt.2.2.2)
  have huepos : 0 < B u e := by
    rw [hue]
    exact slotTotal_pos _ f hf _ hprt
  have hvepos : 0 < B v e := by
    rw [hve]
    exact mul_pos (by norm_num) (slotTotal_pos _ f hf _ htr)
  have hn : ∀ S, 0 ≤ coeffDeriv (pairDirection t) g S :=
    slotTotal_nonneg (t::ps) f (fun S => (hf S).le)
  have h := onePositive_triple_bound B (hsig (t::ps) A)
    (matrix_bilin_symm _ (faceHessian_symm _ _)) u e v hepos huepos hvepos
    (faceHessian_nonnegative_vectors _ hn A _ _ (slotDirection_nonneg _) (slotDirection_nonneg _))
    (faceHessian_nonnegative_vectors _ hn A _ _ (slotDirection_nonneg _) (slotDirection_nonneg _))
  rw [huv,hee,hue,hve] at h
  nlinarith

theorem scores_have_sink [Nonempty ι] (a : ι → ι → ℝ)
    (hpair : ∀ i j, i ≠ j → a i j * a j i ≤ 1/16)
    (htriple : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a i j * a j k ≤ a i k) :
    ∃ k, ∀ t, k ≠ t → a k t ≤ 1 := by
  classical
  let out : ι → Finset ι := fun i => Finset.univ.filter (fun j => i ≠ j ∧ 1 < a i j)
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ (fun i => (out i).card)
    Finset.univ_nonempty
  refine ⟨k,?_⟩
  intro t hkt
  by_contra hkt'
  have hat : 1 < a k t := lt_of_not_ge hkt'
  have hnocycle : ∀ i j, i ≠ j → 1 < a i j → ¬ 1 < a j i := by
    intro i j hij ha hb
    have hm : 1 < a i j * a j i := by
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]
    have hp := hpair i j hij
    linarith
  have hsub : out t ⊆ out k := by
    intro j hj
    obtain ⟨htj,haj⟩ := (Finset.mem_filter.mp hj).2
    have hkj : k ≠ j := by
      intro heq
      subst j
      exact hnocycle k t hkt hat haj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hkj,?_⟩
    have hm : 1 < a k t * a t j := by
      nlinarith [mul_pos (sub_pos.mpr hat) (sub_pos.mpr haj)]
    exact hm.trans_le (htriple k t j hkt htj hkj)
  have ht : t ∈ out k := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkt,hat⟩
  have htt : t ∉ out t := by simp [out]
  have hss : out t ⊂ out k := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun heq => htt (heq ▸ ht)⟩
  exact (not_lt_of_ge (hk t (Finset.mem_univ _))) (Finset.card_lt_card hss)

end CoefficientInequalities

section MatroidWeights
open scoped BigOperators Classical Matrix
variable {ι : Type*} [sectionInstance30 : Fintype ι] [sectionInstance31 : DecidableEq ι]

omit sectionInstance31 in
lemma coeffDeriv_scale [DecidableEq ι] (a : ι → ℝ) (f : Set ι → ℝ) (c : ℝ) (A : Set ι) :
    coeffDeriv a (fun S => c * f S) A = c * coeffDeriv a f A := by
  simp only [coeffDeriv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

lemma coeffDerivs_scale (as : List (ι → ℝ)) (f : Set ι → ℝ) (c : ℝ) (A : Set ι) :
    coeffDerivs as (fun S => c * f S) A = c * coeffDerivs as f A := by
  induction as generalizing A with
  | nil => rfl
  | cons a as ih =>
    change coeffDeriv a (coeffDerivs as (fun S => c * f S)) A = _
    have h : coeffDerivs as (fun S => c * f S) = fun S => c * coeffDerivs as f S := by
      funext S; exact ih S
    rw [h,coeffDeriv_scale]
    rfl

lemma HasSlotSignature.scale {f : Set ι → ℝ} (hf : HasSlotSignature f)
    (c : ℝ) (hc : 0 < c) : HasSlotSignature (fun S => c * f S) := by
  intro ps A
  have heq : faceHessian (slotTotal ps (fun S => c * f S)) A =
      c • faceHessian (slotTotal ps f) A := by
    ext i j
    simp only [faceHessian, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · simp
    · exact coeffDerivs_scale _ _ _ _
  rw [heq,map_smul]
  exact onePositive_smul _ (hf ps A) c hc

noncomputable def matroidWeight (M : Matroid ι) (n : ℕ) (q : ℝ) (S : Set ι) : ℝ :=
  q ^ (n - (M.eRk S).toNat)

omit sectionInstance30 sectionInstance31 in
lemma matroidWeight_eq_scaled [Fintype ι] [DecidableEq ι] (M : Matroid ι) (n : ℕ) (hR : M.eRank = (n : ℕ∞))
    (q : ℝ) (hq : 0 < q) (S : Set ι) :
    matroidWeight M n q S = q^n * rankWeight M q S := by
  have hr : (M.eRk S).toNat ≤ n := by
    have h := M.eRk_le_eRank S
    rw [hR] at h
    exact ENat.toNat_le_of_le_natCast h
  unfold matroidWeight rankWeight
  rw [inv_pow, ← div_eq_mul_inv]
  exact (eq_div_iff (ne_of_gt (pow_pos hq _))).mpr (by
    rw [← pow_add, Nat.sub_add_cancel hr])

omit sectionInstance30 sectionInstance31 in
lemma matroidWeight_pos [Fintype ι] [DecidableEq ι] (M : Matroid ι) (n : ℕ) (q : ℝ) (hq : 0 < q) (S : Set ι) :
    0 < matroidWeight M n q S := pow_pos hq _

lemma matroidWeight_signature (M : Matroid ι) (hE : M.E = Set.univ)
    (n : ℕ) (hR : M.eRank = (n : ℕ∞)) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    HasSlotSignature (matroidWeight M n q) := by
  have heq : matroidWeight M n q = fun S => q^n * rankWeight M q S := by
    funext S; exact matroidWeight_eq_scaled M n hR q hq S
  rw [heq]
  exact (rankWeight_hasSlotSignature M hE q hq hq1).scale _ (pow_pos hq _)

omit sectionInstance31 in
lemma dual_rank_equal_complement [DecidableEq ι] (M : Matroid ι) (hE : M.E = Set.univ)
    (n : ℕ) (hR : M.eRank = (n : ℕ∞)) (S : Set ι) (hS : S.ncard = n) :
    M✶.eRk S = M.eRk Sᶜ := by
  have he := M.eRk_dual_add_eRank S (by simp [hE])
  have hencard : S.encard = (n : ℕ∞) := by
    rw [← Set.coe_ncard_eq_encard S, hS]
  rw [hE, ← Set.compl_eq_univ_sdiff, hR, hencard] at he
  exact ENat.add_left_injective_of_ne_top (by simp) he

omit sectionInstance31 in
lemma dual_eRank_half [DecidableEq ι] (M : Matroid ι) (hE : M.E = Set.univ)
    (n : ℕ) (hR : M.eRank = (n : ℕ∞)) (hcard : Fintype.card ι = 2*n) :
    M✶.eRank = (n : ℕ∞) := by
  have h := M.eRank_add_eRank_dual
  rw [hE, Set.encard_univ, hR, ENat.card_eq_coe_fintype_card, hcard] at h
  have h' : (n : ℕ∞) + M✶.eRank = (n : ℕ∞) + n := by
    simpa [Nat.cast_mul, two_mul] using h
  exact ENat.add_right_injective_of_ne_top (by simp) h'

lemma matroidWeight_dual_complement (M : Matroid ι) (hE : M.E = Set.univ)
    (n : ℕ) (hR : M.eRank = (n : ℕ∞)) (q : ℝ) (S : Set ι) (hS : S.ncard = n) :
    matroidWeight M✶ n q S = matroidWeight M n q Sᶜ := by
  unfold matroidWeight
  rw [dual_rank_equal_complement M hE n hR S hS]

theorem paired_matroid_weight_signatures (M : Matroid ι) (hE : M.E = Set.univ)
    (n : ℕ) (hR : M.eRank = (n : ℕ∞)) (hcard : Fintype.card ι = 2*n)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    HasSlotSignature (matroidWeight M n q) ∧ HasSlotSignature (matroidWeight M✶ n q) := by
  exact ⟨matroidWeight_signature M hE n hR q hq hq1,
    matroidWeight_signature M✶ (by simpa) n (dual_eRank_half M hE n hR hcard) q hq hq1⟩

end MatroidWeights

section IndexedSlotCoefficients
open scoped BigOperators Classical
variable {ι : Type*} [sectionInstance32 : Fintype ι] [DecidableEq ι]

lemma SlotsFresh.perm {ps qs : List (ι × ι)} (hperm : ps.Perm qs) (A : Set ι) :
    SlotsFresh ps A ↔ SlotsFresh qs A := by
  induction hperm generalizing A with
  | nil => rfl
  | cons p h ih =>
    change (_ ∧ _ ∧ _ ∧ SlotsFresh _ _) ↔ (_ ∧ _ ∧ _ ∧ SlotsFresh _ _)
    rw [ih]
  | swap p r ps => exact ⟨SlotsFresh.swap,SlotsFresh.swap⟩
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ A).trans (ih₂ A)

lemma slotTotal_perm {ps qs : List (ι × ι)} (hperm : ps.Perm qs)
    (f : Set ι → ℝ) : slotTotal ps f = slotTotal qs f := by
  induction hperm with
  | nil => rfl
  | cons p h ih =>
    change coeffDeriv _ (slotTotal _ f) = coeffDeriv _ (slotTotal _ f)
    rw [ih]
  | swap p r ps =>
    funext A
    exact coeffDeriv_comm _ _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def slotDefect (ps : List (ι × ι)) (f : Set ι → ℝ)
    (A : Set ι) (p r : ι × ι) : ℝ :=
  slotTotal ((ps.erase p).erase r) f (insert r.1 (insert r.2 A))

omit sectionInstance32 in
lemma slots_perm_two [Fintype ι] {ps : List (ι × ι)} {p r : ι × ι}
    (hp : p ∈ ps) (hr : r ∈ ps) (hpr : p ≠ r) :
    ps.Perm (p::r::(ps.erase p).erase r) := by
  exact (List.perm_cons_erase hp).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hpr.symm).mpr hr)).cons p)

lemma slotDefect_perm {ps qs : List (ι × ι)} (hperm : ps.Perm qs)
    (f : Set ι → ℝ) (A : Set ι) (p r : ι × ι) :
    slotDefect ps f A p r = slotDefect qs f A p r := by
  unfold slotDefect
  rw [slotTotal_perm ((hperm.erase p).erase r)]

lemma slotDefect_pos (ps : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (A : Set ι) (hps : SlotsFresh ps A)
    (p r : ι × ι) (hp : p ∈ ps) (hr : r ∈ ps) (hpr : p ≠ r) :
    0 < slotDefect ps f A p r := by
  have hh := (SlotsFresh.perm (slots_perm_two hp hr hpr) A).mp hps
  apply slotTotal_pos _ f hf _ (hh.2.2.2.2.2.2.mono _)
  intro x hx
  simp only [Set.mem_insert_iff] at hx ⊢
  tauto

lemma slotDefect_pair_bound (ps : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A : Set ι) (hps : SlotsFresh ps A) (p r : ι × ι)
    (hp : p ∈ ps) (hr : r ∈ ps) (hpr : p ≠ r) :
    4 * slotDefect ps f A p r * slotDefect ps f A r p ≤ (slotTotal ps f A)^2 := by
  have hperm := slots_perm_two hp hr hpr
  have h := coefficient_pair ((ps.erase p).erase r) f hf hsig A p r
    ((SlotsFresh.perm hperm A).mp hps)
  rw [← slotTotal_perm hperm f] at h
  unfold slotDefect
  rw [List.erase_comm r p]
  nlinarith

lemma slots_perm_three {ps : List (ι × ι)} {p r t : ι × ι}
    (hp : p ∈ ps) (hr : r ∈ ps) (ht : t ∈ ps)
    (hpr : p ≠ r) (hrt : r ≠ t) (hpt : p ≠ t) :
    ps.Perm (p::r::t::((ps.erase p).erase r).erase t) := by
  have ht' : t ∈ (ps.erase p).erase r :=
    (List.mem_erase_of_ne hrt.symm).mpr ((List.mem_erase_of_ne hpt.symm).mpr ht)
  exact (slots_perm_two hp hr hpr).trans ((List.perm_cons_erase ht').cons r |>.cons p)

lemma slotDefect_triple_bound (ps : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A : Set ι) (hps : SlotsFresh ps A) (p r t : ι × ι)
    (hp : p ∈ ps) (hr : r ∈ ps) (ht : t ∈ ps)
    (hpr : p ≠ r) (hrt : r ≠ t) (hpt : p ≠ t) :
    slotDefect ps f A p r * slotDefect ps f A r t ≤
      slotTotal ps f A * slotDefect ps f A p t := by
  have hperm := slots_perm_three hp hr ht hpr hrt hpt
  have h := coefficient_triple (((ps.erase p).erase r).erase t) f hf hsig A p r t
    ((SlotsFresh.perm hperm A).mp hps)
  rw [slotDefect_perm hperm, slotDefect_perm hperm, slotDefect_perm hperm,
    slotTotal_perm hperm]
  simpa [slotDefect, hpr, hpr.symm, hrt, hrt.symm, hpt, hpt.symm] using h

lemma coefficient_scores_sink {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (c d : J → J → ℝ) (z v : ℝ) (hz : 0 < z) (hv : 0 < v)
    (hc : ∀ i j, i ≠ j → 0 ≤ c i j) (hd : ∀ i j, i ≠ j → 0 ≤ d i j)
    (hcp : ∀ i j, i ≠ j → 4*c i j*c j i ≤ z^2)
    (hdp : ∀ i j, i ≠ j → 4*d i j*d j i ≤ v^2)
    (hct : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c i j*c j k ≤ z*c i k)
    (hdt : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d i j*d j k ≤ v*d i k) :
    ∃ i, ∀ j, i ≠ j → c i j*d j i ≤ z*v := by
  let a : J → J → ℝ := fun i j => (c i j * d j i)/(z*v)
  have hzv : 0 < z*v := mul_pos hz hv
  have hp : ∀ i j, i ≠ j → a i j*a j i ≤ 1/16 := by
    intro i j hij
    dsimp [a]
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos hzv hzv)).mpr
    have h := mul_le_mul (hcp i j hij) (hdp j i hij.symm)
      (mul_nonneg (mul_nonneg (by norm_num) (hd j i hij.symm)) (hd i j hij))
      (sq_nonneg z)
    nlinarith
  have ht : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → a i j*a j k ≤ a i k := by
    intro i j k hij hjk hik
    dsimp [a]
    rw [div_mul_div_comm]
    apply (div_le_iff₀ (mul_pos hzv hzv)).mpr
    have h := mul_le_mul (hct i j k hij hjk hik) (hdt k j i hjk.symm hij.symm hik.symm)
      (mul_nonneg (hd k j hjk.symm) (hd j i hij.symm))
      (mul_nonneg hz.le (hc i k hik))
    have heq : c i k*d k i/(z*v)*(z*v*(z*v)) = z*c i k*(v*d k i) := by
      field_simp

    rw [heq]
    nlinarith
  obtain ⟨i,hi⟩ := scores_have_sink a hp ht
  refine ⟨i,fun j hij => ?_⟩
  exact (div_le_iff₀ hzv).mp (hi j hij) |>.trans_eq (one_mul _)

theorem slot_scores_have_sink_forward (ps gs : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A B : Set ι) (hps : SlotsFresh ps A) (hgs : SlotsFresh gs B)
    (hsub : ∀ p ∈ ps, p ∈ gs) (hne : ps ≠ []) :
    ∃ p ∈ ps, ∀ r ∈ ps, p ≠ r →
      slotDefect ps f A p r * slotDefect gs f B r p ≤
        slotTotal ps f A * slotTotal gs f B := by
  classical
  let J := {p : ι × ι // p ∈ ps}
  have : Nonempty J := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps hne
    exact ⟨⟨p,hp⟩⟩
  have hne' : ∀ p r : J, p ≠ r → p.val ≠ r.val := fun p r h he => h (Subtype.ext he)
  obtain ⟨p,hp⟩ := coefficient_scores_sink
    (fun p r : J => slotDefect ps f A p.val r.val)
    (fun p r : J => slotDefect gs f B p.val r.val)
    (slotTotal ps f A) (slotTotal gs f B)
    (slotTotal_pos ps f hf A hps) (slotTotal_pos gs f hf B hgs)
    (fun p r h => (slotDefect_pos ps f hf A hps p r p.property r.property (hne' p r h)).le)
    (fun p r h => (slotDefect_pos gs f hf B hgs p r (hsub p p.property)
      (hsub r r.property) (hne' p r h)).le)
    (fun p r h => slotDefect_pair_bound ps f hf hsig A hps p r p.property r.property (hne' p r h))
    (fun p r h => slotDefect_pair_bound gs f hf hsig B hgs p r (hsub p p.property)
      (hsub r r.property) (hne' p r h))
    (fun p r t h₁ h₂ h₃ => slotDefect_triple_bound ps f hf hsig A hps p r t
      p.property r.property t.property (hne' p r h₁) (hne' r t h₂) (hne' p t h₃))
    (fun p r t h₁ h₂ h₃ => slotDefect_triple_bound gs f hf hsig B hgs p r t
      (hsub p p.property) (hsub r r.property) (hsub t t.property)
      (hne' p r h₁) (hne' r t h₂) (hne' p t h₃))
  refine ⟨p.val,p.property,?_⟩
  intro r hr hpr
  exact hp ⟨r,hr⟩ (fun h => hpr (congrArg Subtype.val h))

theorem slot_scores_have_sink (ps gs : List (ι × ι)) (f : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (A B : Set ι) (hps : SlotsFresh ps A) (hgs : SlotsFresh gs B)
    (hsub : ∀ p ∈ ps, p ∈ gs) (hne : ps ≠ []) :
    ∃ p ∈ ps, ∀ r ∈ ps, p ≠ r →
      slotDefect ps f A r p * slotDefect gs f B p r ≤
        slotTotal ps f A * slotTotal gs f B := by
  classical
  let J := {p : ι × ι // p ∈ ps}
  have : Nonempty J := by
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps hne
    exact ⟨⟨p,hp⟩⟩
  have hne' : ∀ p r : J, p ≠ r → p.val ≠ r.val := fun p r h he => h (Subtype.ext he)
  obtain ⟨p,hp⟩ := coefficient_scores_sink
    (fun p r : J => slotDefect ps f A r.val p.val)
    (fun p r : J => slotDefect gs f B r.val p.val)
    (slotTotal ps f A) (slotTotal gs f B)
    (slotTotal_pos ps f hf A hps) (slotTotal_pos gs f hf B hgs)
    (fun p r h => (slotDefect_pos ps f hf A hps r p r.property p.property (hne' r p h.symm)).le)
    (fun p r h => (slotDefect_pos gs f hf B hgs r p (hsub r r.property)
      (hsub p p.property) (hne' r p h.symm)).le)
    (fun p r h => slotDefect_pair_bound ps f hf hsig A hps r p r.property p.property (hne' r p h.symm))
    (fun p r h => slotDefect_pair_bound gs f hf hsig B hgs r p (hsub r r.property)
      (hsub p p.property) (hne' r p h.symm))
    (fun p r t h₁ h₂ h₃ => by
      simpa only [mul_comm] using slotDefect_triple_bound ps f hf hsig A hps t r p
        t.property r.property p.property (hne' t r h₂.symm) (hne' r p h₁.symm) (hne' t p h₃.symm))
    (fun p r t h₁ h₂ h₃ => by
      simpa only [mul_comm] using slotDefect_triple_bound gs f hf hsig B hgs t r p
        (hsub t t.property) (hsub r r.property) (hsub p p.property)
        (hne' t r h₂.symm) (hne' r p h₁.symm) (hne' t p h₃.symm))
  refine ⟨p.val,p.property,?_⟩
  intro r hr hpr
  exact hp ⟨r,hr⟩ (fun h => hpr (congrArg Subtype.val h))

end IndexedSlotCoefficients

section VarianceTree
open scoped BigOperators Classical
variable {ι : Type*} [sectionInstance34 : Fintype ι] [sectionInstance35 : DecidableEq ι]

noncomputable def slotVariance (ps : List (ι × ι)) (f H : Set ι → ℝ) (A : Set ι) : ℝ :=
  slotTotal ps (fun S => f S*(H S)^2) A -
    (slotTotal ps (fun S => f S*H S) A)^2 / slotTotal ps f A

lemma slotVariance_nil (f H : Set ι → ℝ) (A : Set ι) (_ : f A ≠ 0) :
    slotVariance [] f H A = 0 := by
  unfold slotVariance
  simp only [slotTotal_nil]
  field_simp
  ; ring

lemma slotVariance_perm {ps qs : List (ι × ι)} (h : ps.Perm qs)
    (f H : Set ι → ℝ) (A : Set ι) :
    slotVariance ps f H A = slotVariance qs f H A := by
  unfold slotVariance
  rw [slotTotal_perm h, slotTotal_perm h, slotTotal_perm h]

lemma variance_split_algebra (a b x y u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    x+y-(u+v)^2/(a+b) =
      (x-u^2/a) + (y-v^2/b) + a*b/(a+b)*(u/a-v/b)^2 := by
  have hab : a+b ≠ 0 := ne_of_gt (add_pos ha hb)
  field_simp
  ; ring

lemma slotVariance_split (ps : List (ι × ι)) (f H : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (A : Set ι) (p : ι × ι) (hps : SlotsFresh (p::ps) A) :
    slotVariance (p::ps) f H A =
      slotVariance ps f H (insert p.1 A) + slotVariance ps f H (insert p.2 A) +
      (slotTotal ps f (insert p.1 A)*slotTotal ps f (insert p.2 A) / slotTotal (p::ps) f A)*
        (slotTotal ps (fun S => f S*H S) (insert p.1 A)/slotTotal ps f (insert p.1 A) -
          slotTotal ps (fun S => f S*H S) (insert p.2 A)/slotTotal ps f (insert p.2 A))^2 := by
  unfold slotVariance
  simp only [slotTotal_cons p ps _ A hps.1 hps.2.1 hps.2.2.1]
  apply variance_split_algebra
  · exact slotTotal_pos ps f hf _ (hps.2.2.2.mono (by intro x hx; simp only [Set.mem_insert_iff] at hx ⊢; tauto))
  · exact slotTotal_pos ps f hf _ (hps.2.2.2.mono (Set.subset_insert _ _))

lemma slotVariance_nonneg (ps : List (ι × ι)) (f H : Set ι → ℝ)
    (hf : ∀ S, 0 < f S) (A : Set ι) (hps : SlotsFresh ps A) :
    0 ≤ slotVariance ps f H A := by
  induction ps generalizing A with
  | nil => rw [slotVariance_nil f H A (ne_of_gt (hf A))]
  | cons p ps ih =>
    have h₁ : SlotsFresh ps (insert p.1 A) := hps.2.2.2.mono (by
      intro x hx; simp only [Set.mem_insert_iff] at hx ⊢; tauto)
    have h₂ : SlotsFresh ps (insert p.2 A) := hps.2.2.2.mono (Set.subset_insert _ _)
    rw [slotVariance_split ps f H hf A p hps]
    exact add_nonneg (add_nonneg (ih _ h₁) (ih _ h₂))
      (mul_nonneg (div_nonneg (mul_nonneg (slotTotal_pos ps f hf _ h₁).le
        (slotTotal_pos ps f hf _ h₂).le) (slotTotal_pos _ f hf _ hps).le) (sq_nonneg _))

omit sectionInstance34 sectionInstance35 in
lemma slotPunctures_length [Fintype ι] [DecidableEq ι] (ps : List (ι × ι)) : (slotPunctures ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [slotPunctures, List.length_cons,List.length_map,ih]

lemma list_sum_map_le_const {β : Type*} (l : List β) (g : β → ℝ) (C : ℝ)
    (h : ∀ x ∈ l, g x ≤ C) : (l.map g).sum ≤ (l.length : ℝ)*C := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (List.mem_cons_self)
    linarith

theorem transport_node_variance (ps : List (ι × ι)) (f H : Set ι → ℝ)
    (A : Set ι) (p d : ι) (W : ι → ℝ)
    (hf : ∀ S, 0 < f S) (hSig : HasSlotSignature f)
    (hpd : p ≠ d) (hpA : p ∉ A) (hdA : d ∉ A)
    (hps : SlotsFresh ps (A ∪ Set.range (rootEmbedding p d)))
    (hW : ∀ i, 0 < W i) (hw : ∀ p ∈ ps, W p.1 = W p.2)
    (hWp : W p = 1) (hWd : W d = 1)
    (hsink : ∀ x ∈ slotPunctures ps,
      slotTotal x.2 f (insert p (insert d A))/W x.1.1 ≤
        4*(slotTotal ps f (insert p A)+slotTotal ps f (insert d A))) :
    let sp := slotTotal ps f (insert p A)
    let sd := slotTotal ps f (insert d A)
    sp*sd/(sp+sd) *
      (slotTotal ps (fun S => f S*H S) (insert p A)/sp -
        slotTotal ps (fun S => f S*H S) (insert d A)/sd)^2 ≤
      (1+8*(ps.length : ℝ))*slotGraphEnergy ps f H A (rootEmbedding p d) W := by
  let sp := slotTotal ps f (insert p A)
  let sd := slotTotal ps f (insert d A)
  have hp : 0 < sp := slotTotal_pos ps f hf _ (hps.mono (by
    intro x hx; rcases hx with rfl | hx
    · exact Or.inr ⟨false,rfl⟩
    · exact Or.inl hx))
  have hd : 0 < sd := slotTotal_pos ps f hf _ (hps.mono (by
    intro x hx; rcases hx with rfl | hx
    · exact Or.inr ⟨true,rfl⟩
    · exact Or.inl hx))
  have hpd' : 0 < sp*sd/(sp+sd) := div_pos (mul_pos hp hd) (add_pos hp hd)
  have hsum := list_sum_map_le_const (slotPunctures ps)
    (fun x => slotTotal x.2 f (insert p (insert d A))/W x.1.1) (4*(sp+sd)) hsink
  rw [slotPunctures_length] at hsum
  have hcoef : sp*sd/(sp+sd)*rootCoefficient ps f A p d W ≤ 1+8*(ps.length : ℝ) := by
    unfold rootCoefficient
    change sp*sd/(sp+sd)*(1/(sp*W p)+1/(sd*W d)+2/(sp*sd)*_) ≤ _
    rw [hWp,hWd,mul_one,mul_one]
    have heq (s : ℝ) : sp*sd/(sp+sd)*(1/sp+1/sd+2/(sp*sd)*s) = 1+2/(sp+sd)*s := by
      field_simp
      ; ring
    rw [heq]
    have hh := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2/(sp+sd) by positivity)
    have heq' : 2/(sp+sd)*((ps.length : ℝ)*(4*(sp+sd))) = 8*(ps.length : ℝ) := by
      field_simp
      ; ring
    rw [heq'] at hh
    linarith
  have hE : 0 ≤ slotGraphEnergy ps f H A (rootEmbedding p d) W := by
    unfold slotGraphEnergy
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro ST hST
    unfold slotEdgeEnergy
    apply mul_nonneg _ (sq_nonneg _)
    apply le_min
    · exact mul_nonneg (missingMultiplier_nonneg ps _ W (fun i => (hW i).le) _ ) (hf _).le
    · exact mul_nonneg (missingMultiplier_nonneg ps _ W (fun i => (hW i).le) _ ) (hf _).le
  have ht := mul_le_mul_of_nonneg_left
    (transport_graph_bound ps f H A p d W hf hSig hpd hpA hdA hps hW hw) hpd'.le
  dsimp only
  exact ht.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef hE)

end VarianceTree

section StateGeometry
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance36 : Fintype Γ] [sectionInstance37 : DecidableEq Γ]

def PairSingle (p : Γ × Γ) (S : Set Γ) : Prop :=
  (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.2 ∈ S ∧ p.1 ∉ S)
def PairFull (p : Γ × Γ) (S : Set Γ) : Prop := p.1 ∈ S ∧ p.2 ∈ S
def PairEmpty (p : Γ × Γ) (S : Set Γ) : Prop := p.1 ∉ S ∧ p.2 ∉ S

omit sectionInstance36 sectionInstance37 in
lemma PairSingle.not_full [Fintype Γ] [DecidableEq Γ] {p : Γ × Γ} {S : Set Γ} (h : PairSingle p S) : ¬ PairFull p S := by
  unfold PairSingle PairFull at *
  tauto
omit sectionInstance36 sectionInstance37 in
lemma PairSingle.not_empty [Fintype Γ] [DecidableEq Γ] {p : Γ × Γ} {S : Set Γ} (h : PairSingle p S) : ¬ PairEmpty p S := by
  unfold PairSingle PairEmpty at *
  tauto
omit sectionInstance36 sectionInstance37 in
lemma PairFull.not_empty [Fintype Γ] [DecidableEq Γ] {p : Γ × Γ} {S : Set Γ} (h : PairFull p S) : ¬ PairEmpty p S := by
  unfold PairFull PairEmpty at *
  tauto

def PlainState (gs : List (Γ × Γ)) (S : Set Γ) : Prop := ∀ p ∈ gs, PairSingle p S
def DefectState (gs : List (Γ × Γ)) (p r : Γ × Γ) (S : Set Γ) : Prop :=
  p ∈ gs ∧ r ∈ gs ∧ p ≠ r ∧ PairEmpty p S ∧ PairFull r S ∧
    ∀ t ∈ gs, t ≠ p → t ≠ r → PairSingle t S

lemma DefectState.not_plain {gs : List (Γ × Γ)} {p r : Γ × Γ} {S : Set Γ}
    (h : DefectState gs p r S) : ¬ PlainState gs S := by
  intro hs
  exact (hs p h.1).not_empty h.2.2.2.1

lemma DefectState.unique {gs : List (Γ × Γ)} {p r p' r' : Γ × Γ} {S : Set Γ}
    (h : DefectState gs p r S) (h' : DefectState gs p' r' S) : p = p' ∧ r = r' := by
  obtain ⟨hp,hr,hpr,hep,hfr,hs⟩ := h
  obtain ⟨hp',hr',hpr',hep',hfr',hs'⟩ := h'
  have hpp : p = p' := by
    by_contra hne
    by_cases hpr' : p = r'
    · subst r'; exact hfr'.not_empty hep
    · exact (hs' p hp hne hpr').not_empty hep
  subst p'
  refine ⟨rfl,?_⟩
  by_contra hne
  exact (hs' r hr hpr.symm hne).not_full hfr

omit sectionInstance36 sectionInstance37 in
lemma SlotsFresh.elements_fresh [Fintype Γ] [DecidableEq Γ] {ps : List (Γ × Γ)} {A : Set Γ}
    (h : SlotsFresh ps A) (p : Γ × Γ) (hp : p ∈ ps) : p.1 ∉ A ∧ p.2 ∉ A := by
  induction ps generalizing A with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨h.2.1,h.2.2.1⟩
    · have hh := ih h.2.2.2 hp
      exact ⟨fun hx => hh.1 (Or.inr (Or.inr hx)), fun hx => hh.2 (Or.inr (Or.inr hx))⟩

lemma SlotsFresh.pair_ne_of_mem {ps : List (Γ × Γ)} {A : Set Γ} {p : Γ × Γ}
    (h : SlotsFresh (p::ps) A) {r : Γ × Γ} (hr : r ∈ ps) : p ≠ r := by
  intro heq
  subst r
  exact (h.2.2.2.elements_fresh p hr).1 (Set.mem_insert _ _)

lemma SlotsFresh.nodup {ps : List (Γ × Γ)} {A : Set Γ} (h : SlotsFresh ps A) : ps.Nodup := by
  induction ps generalizing A with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    exact List.nodup_cons.mpr ⟨fun hp => (h.pair_ne_of_mem hp) rfl,ih h.2.2.2⟩

omit sectionInstance36 sectionInstance37 in
lemma slotVertices_fixed [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) :
    ∀ {J : Type*} [Fintype J] (A : Set Γ) (e : J → Γ) (S : Set Γ),
      S ∈ slotVertices ps A e → A ⊆ S := by
  induction ps with
  | nil =>
    intro J _ A e S h
    rw [slotVertices] at h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Set.subset_insert _ _
  | cons p ps ih =>
    intro J _ A e S h
    rw [slotVertices] at h
    rcases Finset.mem_union.mp h with h | h
    · exact (Set.subset_insert _ _).trans (ih _ _ _ h)
    · exact (Set.subset_insert _ _).trans (ih _ _ _ h)

lemma slotVertices_classify (ps : List (Γ × Γ)) :
    ∀ {J : Type*} [Fintype J] [DecidableEq J] (A : Set Γ) (e : J → Γ),
      Function.Injective e → (∀ j, e j ∉ A) → SlotsFresh ps (A ∪ Set.range e) →
      ∀ S ∈ slotVertices ps A e,
      (∃ j, (∀ i, e i ∈ S ↔ i = j) ∧ ∀ p ∈ ps, PairSingle p S) ∨
      (∃ p ∈ ps, (∀ i, e i ∉ S) ∧ PairFull p S ∧
        ∀ r ∈ ps, r ≠ p → PairSingle r S) := by
  induction ps with
  | nil =>
    intro J _ _ A e he heA _ S h
    rw [slotVertices] at h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    left
    refine ⟨j,fun i => ?_,by simp⟩
    simp only [Set.mem_insert_iff, heA i, or_false]
    exact he.eq_iff
  | cons p ps ih =>
    intro J _ _ A e he heA hps S h
    have hab := hps.1
    have ha := hps.2.1
    have hb := hps.2.2.1
    obtain ⟨hfa,hfb⟩ := slotsFresh_child e A p ps hps
    have branch (a b : Γ) (hab : a ≠ b) (haA : a ∉ A) (hbE : b ∉ Set.range e)
        (haE : a ∉ Set.range e)
        (hf : SlotsFresh ps (insert b A ∪ Set.range (appendPoint e a)))
        (hm : S ∈ slotVertices ps (insert b A) (appendPoint e a)) :
        (∃ j, (∀ i, e i ∈ S ↔ i = j) ∧
          PairSingle (a,b) S ∧ ∀ r ∈ ps, PairSingle r S) ∨
        ((∀ i, e i ∉ S) ∧ PairFull (a,b) S ∧ ∀ r ∈ ps, PairSingle r S) ∨
        (∃ r ∈ ps, (∀ i, e i ∉ S) ∧ PairFull r S ∧ PairSingle (a,b) S ∧
          ∀ t ∈ ps, t ≠ r → PairSingle t S) := by
      have hbS : b ∈ S := slotVertices_fixed ps _ _ S hm (Set.mem_insert _ _)
      have hh := ih (insert b A) (appendPoint e a)
        (appendPoint_injective e a he haE)
        (appendPoint_fresh e A a b heA hab haA hbE) hf S hm
      rcases hh with ⟨j,hj,hr⟩ | ⟨r,hr,he',hfull,hrest⟩
      · cases j with
        | none =>
          right; left
          refine ⟨fun i hi => ?_,⟨?_,hbS⟩,hr⟩
          · exact Option.some_ne_none i ((hj (some i)).mp hi)
          · exact (hj none).mpr rfl
        | some j =>
          left
          refine ⟨j,fun i => ?_,Or.inr ⟨hbS,?_⟩,hr⟩
          · simpa only [appendPoint, Option.some.injEq] using hj (some i)
          · intro haS; exact Option.some_ne_none j (((hj none).mp haS).symm)
      · right; right
        exact ⟨r,hr,fun i => he' (some i),hfull,Or.inr ⟨hbS,he' none⟩,hrest⟩
    rw [slotVertices] at h
    rcases Finset.mem_union.mp h with h | h
    · have hh := branch p.1 p.2 hab (fun h => ha (Or.inl h))
        (fun h => hb (Or.inr h)) (fun h => ha (Or.inr h)) hfa h
      rcases hh with ⟨j,hj,hp,hr⟩ | ⟨hi,hp,hr⟩ | ⟨r,hr,hi,hfull,hp,hrest⟩
      · left; exact ⟨j,hj,fun r hr' => (List.mem_cons.mp hr').elim (fun heq => heq ▸ hp) (hr r)⟩
      · right
        refine ⟨p,List.mem_cons_self,hi,hp,?_⟩
        intro r hr' hne
        exact hr r ((List.mem_cons.mp hr').resolve_left hne)
      · right
        refine ⟨r,List.mem_cons_of_mem _ hr,hi,hfull,?_⟩
        intro t ht hne
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hp
        · exact hrest t ht hne
    · have hh := branch p.2 p.1 hab.symm (fun h => hb (Or.inl h))
        (fun h => ha (Or.inr h)) (fun h => hb (Or.inr h)) hfb h
      have hsingle : PairSingle (p.2,p.1) S → PairSingle p S := fun h => h.elim Or.inr Or.inl
      have hfull : PairFull (p.2,p.1) S → PairFull p S := And.symm
      rcases hh with ⟨j,hj,hp,hr⟩ | ⟨hi,hp,hr⟩ | ⟨r,hr,hi,hfr,hp,hrest⟩
      · left; exact ⟨j,hj,fun r hr' => (List.mem_cons.mp hr').elim (fun heq => heq ▸ hsingle hp) (hr r)⟩
      · right
        refine ⟨p,List.mem_cons_self,hi,hfull hp,?_⟩
        intro r hr' hne
        exact hr r ((List.mem_cons.mp hr').resolve_left hne)
      · right
        refine ⟨r,List.mem_cons_of_mem _ hr,hi,hfr,?_⟩
        intro t ht hne
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hsingle hp
        · exact hrest t ht hne

end StateGeometry

section RestrictedEnergy
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance38 : Fintype Γ] [sectionInstance39 : DecidableEq Γ]

def Respects (A B S : Set Γ) : Prop := A ⊆ S ∧ Disjoint B S

def EdgeRespects (A B : Set Γ) (ST : Set Γ × Set Γ) : Prop :=
  Respects A B ST.1 ∧ Respects A B ST.2

noncomputable def restrictedEnergy (E : Finset (Set Γ × Set Γ))
    (c : (Set Γ × Set Γ) → ℝ) (H : Set Γ → ℝ) (A B : Set Γ) : ℝ :=
  (∑ ST ∈ E, if EdgeRespects A B ST then c ST*(H ST.1-H ST.2)^2 else 0)/2

omit sectionInstance38 sectionInstance39 in
lemma Respects.parent [Fintype Γ] [DecidableEq Γ] {A B S : Set Γ} {a b : Γ}
    (h : Respects (insert a A) (insert b B) S) : Respects A B S :=
  ⟨(Set.subset_insert _ _).trans h.1, h.2.mono_left (Set.subset_insert _ _)⟩

omit sectionInstance38 sectionInstance39 in
lemma Respects.child_disjoint [Fintype Γ] [DecidableEq Γ] {A B S : Set Γ} {a b : Γ}
    (h : Respects (insert a A) (insert b B) S) :
    ¬ Respects (insert b A) (insert a B) S := by
  intro h'
  exact Set.disjoint_left.mp h'.2 (Set.mem_insert _ _) (h.1 (Set.mem_insert _ _))

omit sectionInstance38 sectionInstance39 in
lemma restrictedEnergy_nonneg [Fintype Γ] [DecidableEq Γ] (E : Finset (Set Γ × Set Γ))
    (c : (Set Γ × Set Γ) → ℝ) (H : Set Γ → ℝ) (A B : Set Γ)
    (hc : ∀ ST ∈ E, 0 ≤ c ST) : 0 ≤ restrictedEnergy E c H A B := by
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro ST hST
  split_ifs
  · exact mul_nonneg (hc ST hST) (sq_nonneg _)
  · rfl

lemma restrictedEnergy_children (E : Finset (Set Γ × Set Γ))
    (c : (Set Γ × Set Γ) → ℝ) (H : Set Γ → ℝ) (A B : Set Γ) (a b : Γ)
    (hc : ∀ ST ∈ E, 0 ≤ c ST) :
    restrictedEnergy E c H (insert a A) (insert b B) +
      restrictedEnergy E c H (insert b A) (insert a B) ≤ restrictedEnergy E c H A B := by
  unfold restrictedEnergy
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro ST hST
  have hw : 0 ≤ c ST*(H ST.1-H ST.2)^2 := mul_nonneg (hc ST hST) (sq_nonneg _)
  by_cases h₁ : EdgeRespects (insert a A) (insert b B) ST
  · have hp : EdgeRespects A B ST := ⟨h₁.1.parent,h₁.2.parent⟩
    have hn : ¬ EdgeRespects (insert b A) (insert a B) ST := fun h₂ => h₁.1.child_disjoint h₂.1
    simp only [if_pos h₁,if_neg hn,if_pos hp,add_zero,le_refl]
  · by_cases h₂ : EdgeRespects (insert b A) (insert a B) ST
    · have hp : EdgeRespects A B ST := ⟨h₂.1.parent,h₂.2.parent⟩
      simp only [if_neg h₁,if_pos h₂,if_pos hp,zero_add,le_refl]
    · simp only [if_neg h₁,if_neg h₂,zero_add]
      split_ifs <;> positivity

theorem adaptive_variance_bound (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S)
    (E : Finset (Set Γ × Set Γ)) (c : (Set Γ × Set Γ) → ℝ)
    (hc : ∀ ST ∈ E, 0 ≤ c ST) (C : ℝ) (hC : 0 ≤ C)
    (P : List (Γ × Γ) → Set Γ → Set Γ → Prop)
    (hchoose : ∀ ps A B, P ps A B → ps ≠ [] →
      ∃ p qs, ps.Perm (p::qs) ∧ SlotsFresh (p::qs) A ∧
        P qs (insert p.1 A) (insert p.2 B) ∧ P qs (insert p.2 A) (insert p.1 B) ∧
        slotVariance (p::qs) f H A - slotVariance qs f H (insert p.1 A) -
          slotVariance qs f H (insert p.2 A) ≤ C*restrictedEnergy E c H A B) :
    ∀ ps A B, P ps A B → slotVariance ps f H A ≤
      (ps.length : ℝ)*C*restrictedEnergy E c H A B := by
  intro ps
  induction hn : ps.length using Nat.strong_induction_on generalizing ps with
  | h n ih =>
    intro A B hP
    by_cases hnil : ps = []
    · subst ps
      have hn0 : n = 0 := hn.symm
      subst n
      simp only [slotVariance_nil f H A (ne_of_gt (hf A)),List.length_nil,Nat.cast_zero,zero_mul,le_refl]
    · obtain ⟨p,qs,hperm,hfresh,hP₁,hP₂,hnode⟩ := hchoose ps A B hP hnil
      have hpq : ps.length = qs.length+1 := by simpa using hperm.length_eq
      have hq : qs.length < n := by omega
      have ha := ih qs.length hq qs rfl (insert p.1 A) (insert p.2 B) hP₁
      have hb := ih qs.length hq qs rfl (insert p.2 A) (insert p.1 B) hP₂
      have he := restrictedEnergy_children E c H A B p.1 p.2 hc
      have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg (Nat.cast_nonneg qs.length) hC)
      rw [← hn, slotVariance_perm hperm f H A,hpq,Nat.cast_add,Nat.cast_one]
      nlinarith

end RestrictedEnergy

section ChainIdentification
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance40 : Fintype Γ] [sectionInstance41 : DecidableEq Γ]

omit sectionInstance40 sectionInstance41 in
lemma slotVertices_excluded [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) :
    ∀ {J : Type*} [Fintype J] (A B : Set Γ) (e : J → Γ),
      Disjoint A B → (∀ j, e j ∉ B) → (∀ p ∈ ps, p.1 ∉ B ∧ p.2 ∉ B) →
      ∀ S ∈ slotVertices ps A e, Disjoint B S := by
  induction ps with
  | nil =>
    intro J _ A B e hAB he _ S hS
    rw [slotVertices] at hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    exact Set.disjoint_insert_right.mpr ⟨he j,hAB.symm⟩
  | cons p ps ih =>
    intro J _ A B e hAB he hp S hS
    obtain ⟨hp₁,hp₂⟩ := hp p List.mem_cons_self
    have hrest := fun r hr => hp r (List.mem_cons_of_mem _ hr)
    rw [slotVertices] at hS
    rcases Finset.mem_union.mp hS with hS | hS
    · apply ih (insert p.2 A) B (appendPoint e p.1)
        (Set.disjoint_insert_left.mpr ⟨hp₂,hAB⟩) _ hrest S hS
      intro j; cases j <;> first | exact hp₁ | exact he _
    · apply ih (insert p.1 A) B (appendPoint e p.2)
        (Set.disjoint_insert_left.mpr ⟨hp₁,hAB⟩) _ hrest S hS
      intro j; cases j <;> first | exact hp₂ | exact he _

def FixedOutside (gs ps : List (Γ × Γ)) (A B : Set Γ) : Prop :=
  ∀ r ∈ gs, r ∉ ps → (r.1 ∈ A ∧ r.2 ∈ B) ∨ (r.2 ∈ A ∧ r.1 ∈ B)

omit sectionInstance40 sectionInstance41 in
lemma FixedOutside.single [Fintype Γ] [DecidableEq Γ] {gs ps : List (Γ × Γ)} {A B S : Set Γ}
    (h : FixedOutside gs ps A B) (hS : Respects A B S)
    (r : Γ × Γ) (hr : r ∈ gs) (hn : r ∉ ps) : PairSingle r S := by
  rcases h r hr hn with h | h
  · exact Or.inl ⟨hS.1 h.1,fun hx => Set.disjoint_left.mp hS.2 h.2 hx⟩
  · exact Or.inr ⟨hS.1 h.1,fun hx => Set.disjoint_left.mp hS.2 h.2 hx⟩

noncomputable def chainMultiplier (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (S : Set Γ) : ℝ :=
  if h : ∃ p r, DefectState gs p r S then w h.choose h.choose_spec.choose else 1

lemma chainMultiplier_plain (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (S : Set Γ) (h : PlainState gs S) : chainMultiplier gs w S = 1 := by
  unfold chainMultiplier
  rw [dif_neg]
  rintro ⟨p,r,hpr⟩
  exact hpr.not_plain h

lemma chainMultiplier_defect (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (S : Set Γ) {p r : Γ × Γ} (h : DefectState gs p r S) :
    chainMultiplier gs w S = w p r := by
  have he : ∃ p r, DefectState gs p r S := ⟨p,r,h⟩
  unfold chainMultiplier
  rw [dif_pos he]
  have hh := he.choose_spec.choose_spec.unique h
  exact congrArg₂ w hh.1 hh.2

omit sectionInstance41 in
lemma chainMultiplier_pos [DecidableEq Γ] (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (hw : ∀ p r, 0 < w p r) (S : Set Γ) : 0 < chainMultiplier gs w S := by
  unfold chainMultiplier
  split_ifs <;> first | exact hw _ _ | norm_num

def ChainState (gs : List (Γ × Γ)) (S : Set Γ) : Prop :=
  PlainState gs S ∨ ∃ p r, DefectState gs p r S

noncomputable def chainEdges (gs : List (Γ × Γ)) : Finset (Set Γ × Set Γ) :=
  Finset.univ.filter (fun ST => ChainState gs ST.1 ∧ ChainState gs ST.2 ∧
    ExchangeAdjacent ST.1 ST.2)

noncomputable def chainConductance (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (ST : Set Γ × Set Γ) : ℝ :=
  min (chainMultiplier gs w ST.1*f ST.1) (chainMultiplier gs w ST.2*f ST.2)

lemma list_sum_single {β : Type*} [DecidableEq β] (ps : List β) (hn : ps.Nodup)
    (p : β) (hp : p ∈ ps) (g : β → ℝ) (hg : ∀ r ∈ ps, r ≠ p → g r = 0) :
    (ps.map g).sum = g p := by
  rw [← List.sum_toFinset _ hn]
  exact Finset.sum_eq_single p (fun b hb hbp => hg b (List.mem_toFinset.mp hb) hbp)
    (fun hn => False.elim (hn (List.mem_toFinset.mpr hp)))

lemma missingMultiplier_old {J : Type*} [Fintype J] [DecidableEq J]
    (ps : List (Γ × Γ)) (e : J → Γ) (W : Γ → ℝ) (S : Set Γ) (j : J)
    (hj : ∀ i, e i ∈ S ↔ i = j) (hp : ∀ p ∈ ps, PairSingle p S) :
    missingMultiplier ps e W S = W (e j) := by
  unfold missingMultiplier
  have hz : (ps.map (fun p => if p.1 ∈ S ∧ p.2 ∈ S then W p.1 else 0)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hx
    exact if_neg (hp p hp').not_full
  rw [hz,add_zero]
  simp only [hj]
  simp

lemma missingMultiplier_new {J : Type*} [Fintype J]
    (ps : List (Γ × Γ)) (hn : ps.Nodup) (e : J → Γ) (W : Γ → ℝ) (S : Set Γ)
    (p : Γ × Γ) (hp : p ∈ ps) (he : ∀ i, e i ∉ S) (hf : PairFull p S)
    (hr : ∀ r ∈ ps, r ≠ p → PairSingle r S) :
    missingMultiplier ps e W S = W p.1 := by
  unfold missingMultiplier
  simp only [he,ite_false,Finset.sum_const_zero,zero_add]
  have hh := list_sum_single ps hn p hp
    (fun r => if r.1 ∈ S ∧ r.2 ∈ S then W r.1 else 0)
    (fun r hr' hne => if_neg (hr r hr' hne).not_full)
  exact hh.trans (if_pos hf)

lemma SlotsFresh.pair_contains_unique {ps : List (Γ × Γ)} {A : Set Γ}
    (h : SlotsFresh ps A) {p r : Γ × Γ} (hp : p ∈ ps) (hr : r ∈ ps)
    {x : Γ} (hxp : x = p.1 ∨ x = p.2) (hxr : x = r.1 ∨ x = r.2) : p = r := by
  by_contra hne
  have hh := (SlotsFresh.perm (slots_perm_two hp hr hne) A).mp h
  have hr₁ := hh.2.2.2.2.1
  have hr₂ := hh.2.2.2.2.2.1
  rcases hxp with rfl | rfl <;> rcases hxr with heq | heq
  · exact hr₁ (Or.inl heq.symm)
  · exact hr₂ (Or.inl heq.symm)
  · exact hr₁ (Or.inr (Or.inl heq.symm))
  · exact hr₂ (Or.inr (Or.inl heq.symm))

noncomputable def pairMultiplier (ps : List (Γ × Γ)) (w : (Γ × Γ) → ℝ) (x : Γ) : ℝ :=
  if h : ∃ p ∈ ps, x = p.1 ∨ x = p.2 then w h.choose else 1

omit sectionInstance40 in
lemma pairMultiplier_pos [Fintype Γ] (ps : List (Γ × Γ)) (w : (Γ × Γ) → ℝ)
    (hw : ∀ p, 0 < w p) (x : Γ) : 0 < pairMultiplier ps w x := by
  unfold pairMultiplier
  split_ifs <;> first | exact hw _ | norm_num

lemma pairMultiplier_on {ps : List (Γ × Γ)} {A : Set Γ} (hps : SlotsFresh ps A)
    (w : (Γ × Γ) → ℝ) (p : Γ × Γ) (hp : p ∈ ps) (x : Γ)
    (hx : x = p.1 ∨ x = p.2) : pairMultiplier ps w x = w p := by
  have he : ∃ p ∈ ps, x = p.1 ∨ x = p.2 := ⟨p,hp,hx⟩
  unfold pairMultiplier
  rw [dif_pos he]
  rw [hps.pair_contains_unique he.choose_spec.1 hp he.choose_spec.2 hx]

lemma pairMultiplier_fresh {ps : List (Γ × Γ)} {A : Set Γ} (hps : SlotsFresh ps A)
    (w : (Γ × Γ) → ℝ) (x : Γ) (hx : x ∈ A) : pairMultiplier ps w x = 1 := by
  unfold pairMultiplier
  rw [dif_neg]
  rintro ⟨p,hp,h⟩
  rcases h with rfl | rfl
  · exact (hps.elements_fresh p hp).1 hx
  · exact (hps.elements_fresh p hp).2 hx

lemma variance_vertex_identification (gs ps : List (Γ × Γ)) (A B : Set Γ) (p : Γ × Γ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (hsub : ∀ r ∈ p::ps, r ∈ gs) (hAB : Disjoint A B)
    (hfresh : SlotsFresh (p::ps) (A ∪ B)) (hout : FixedOutside gs (p::ps) A B)
    (S : Set Γ) (hS : S ∈ slotVertices ps A (rootEmbedding p.1 p.2)) :
    ChainState gs S ∧ Respects A B S ∧
      missingMultiplier ps (rootEmbedding p.1 p.2) (pairMultiplier ps (w p)) S =
        chainMultiplier gs w S := by
  have hps : SlotsFresh ps (A ∪ Set.range (rootEmbedding p.1 p.2)) :=
    hfresh.2.2.2.mono (by
      intro x hx
      rcases hx with hx | ⟨i,rfl⟩
      · exact Or.inr (Or.inr (Or.inl hx))
      · cases i <;> simp [rootEmbedding])
  have heA : ∀ j, rootEmbedding p.1 p.2 j ∉ A := by
    intro j; cases j <;> first | exact fun h => hfresh.2.1 (Or.inl h) | exact fun h => hfresh.2.2.1 (Or.inl h)
  have heB : ∀ j, rootEmbedding p.1 p.2 j ∉ B := by
    intro j; cases j <;> first | exact fun h => hfresh.2.1 (Or.inr h) | exact fun h => hfresh.2.2.1 (Or.inr h)
  have hSB : Disjoint B S := slotVertices_excluded ps A B _ hAB heB
    (fun r hr => let hh := hfresh.elements_fresh r (List.mem_cons_of_mem _ hr)
                ⟨fun h => hh.1 (Or.inr h),fun h => hh.2 (Or.inr h)⟩) S hS
  have hrespect : Respects A B S := ⟨slotVertices_fixed ps A _ S hS,hSB⟩
  have hclass := slotVertices_classify ps A _ (rootEmbedding_injective _ _ hfresh.1) heA hps S hS
  rcases hclass with ⟨j,hj,hrest⟩ | ⟨r,hr,he,hfull,hrest⟩
  · have hp : PairSingle p S := by
      cases j
      · exact Or.inl ⟨(hj false).mpr rfl,fun h => Bool.noConfusion ((hj true).mp h)⟩
      · exact Or.inr ⟨(hj true).mpr rfl,fun h => Bool.noConfusion ((hj false).mp h)⟩
    have hplain : PlainState gs S := by
      intro r hr
      by_cases hm : r ∈ p::ps
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hp
        · exact hrest r hm
      · exact hout.single hrespect r hr hm
    refine ⟨Or.inl hplain,hrespect,?_⟩
    rw [chainMultiplier_plain gs w S hplain,missingMultiplier_old ps _ _ S j hj hrest]
    exact pairMultiplier_fresh hps _ _ (Or.inr ⟨j,rfl⟩)
  · have hdef : DefectState gs p r S := by
      refine ⟨hsub p List.mem_cons_self,hsub r (List.mem_cons_of_mem _ hr),
        hfresh.pair_ne_of_mem hr,⟨he false,he true⟩,hfull,?_⟩
      intro t ht htp htr
      by_cases hm : t ∈ p::ps
      · exact hrest t ((List.mem_cons.mp hm).resolve_left htp) htr
      · exact hout.single hrespect t ht hm
    refine ⟨Or.inr ⟨p,r,hdef⟩,hrespect,?_⟩
    rw [chainMultiplier_defect gs w S hdef,
      missingMultiplier_new ps hps.nodup _ _ S r hr he hfull hrest]
    exact pairMultiplier_on hps _ r hr r.1 (Or.inl rfl)

lemma variance_energy_identification (gs ps : List (Γ × Γ)) (A B : Set Γ) (p : Γ × Γ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f H : Set Γ → ℝ)
    (hw : ∀ p r, 0 < w p r) (hf : ∀ S, 0 < f S)
    (hsub : ∀ r ∈ p::ps, r ∈ gs) (hAB : Disjoint A B)
    (hfresh : SlotsFresh (p::ps) (A ∪ B)) (hout : FixedOutside gs (p::ps) A B) :
    slotGraphEnergy ps f H A (rootEmbedding p.1 p.2) (pairMultiplier ps (w p)) ≤
      restrictedEnergy (chainEdges gs) (chainConductance gs w f) H A B := by
  have hvertex := variance_vertex_identification gs ps A B p w hsub hAB hfresh hout
  unfold slotGraphEnergy restrictedEnergy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  let D := slotGraphEdges ps A (rootEmbedding p.1 p.2)
  have hE : D ⊆ chainEdges gs := by
    intro ST hST
    obtain ⟨hprod,hadj⟩ := Finset.mem_filter.mp hST
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hprod
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hvertex ST.1 hs).1,(hvertex ST.2 ht).1,hadj⟩
  calc
    _ = ∑ ST ∈ D, if EdgeRespects A B ST then
        chainConductance gs w f ST*(H ST.1-H ST.2)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro ST hST
      obtain ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hST).1
      have hs' := hvertex ST.1 hs
      have ht' := hvertex ST.2 ht
      rw [if_pos (show EdgeRespects A B ST from ⟨hs'.2.1,ht'.2.1⟩)]
      simp only [slotEdgeEnergy,hs'.2.2,ht'.2.2,chainConductance]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hE
      intro ST hST _
      split_ifs
      · exact mul_nonneg (le_min
          (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
          (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)) (sq_nonneg _)
      · rfl

end ChainIdentification

section TransversalVariance
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance42 : Fintype Γ] [sectionInstance43 : DecidableEq Γ]

omit sectionInstance42 sectionInstance43 in
lemma slotPunctures_perm [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) (x : (Γ × Γ) × List (Γ × Γ))
    (hx : x ∈ slotPunctures ps) : ps.Perm (x.1::x.2) := by
  induction ps generalizing x with
  | nil => simp [slotPunctures] at hx
  | cons p ps ih =>
    rw [slotPunctures,List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact List.Perm.refl _
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact ((ih y hy).cons p).trans (List.Perm.swap _ _ _)

lemma slotDefect_puncture (ps : List (Γ × Γ)) (p : Γ × Γ) (A : Set Γ)
    (f : Set Γ → ℝ) (hps : SlotsFresh (p::ps) A)
    (x : (Γ × Γ) × List (Γ × Γ)) (hx : x ∈ slotPunctures ps) :
    slotDefect (p::ps) f A x.1 p = slotTotal x.2 f (insert p.1 (insert p.2 A)) := by
  have hperm := slotPunctures_perm ps x hx
  have hm : x.1 ∈ ps := hperm.mem_iff.mpr List.mem_cons_self
  rw [slotDefect_perm (hperm.cons p)]
  simp [slotDefect,hps.pair_ne_of_mem hm]

def VarianceNode (gs ps : List (Γ × Γ)) (A B : Set Γ) : Prop :=
  Disjoint A B ∧ SlotsFresh ps (A ∪ B) ∧ (∀ p ∈ ps, p ∈ gs) ∧ FixedOutside gs ps A B

lemma VarianceNode.perm {gs ps qs : List (Γ × Γ)} {A B : Set Γ}
    (h : VarianceNode gs ps A B) (hp : ps.Perm qs) : VarianceNode gs qs A B := by
  refine ⟨h.1,(SlotsFresh.perm hp _).mp h.2.1,fun r hr => h.2.2.1 r (hp.mem_iff.mpr hr),?_⟩
  intro r hr hn
  exact h.2.2.2 r hr (fun hm => hn (hp.mem_iff.mp hm))

lemma VarianceNode.children {gs ps : List (Γ × Γ)} {A B : Set Γ} {p : Γ × Γ}
    (h : VarianceNode gs (p::ps) A B) :
    VarianceNode gs ps (insert p.1 A) (insert p.2 B) ∧
      VarianceNode gs ps (insert p.2 A) (insert p.1 B) := by
  obtain ⟨hAB,hfresh,hsub,hout⟩ := h
  have hab := hfresh.1
  have haA : p.1 ∉ A := fun hx => hfresh.2.1 (Or.inl hx)
  have haB : p.1 ∉ B := fun hx => hfresh.2.1 (Or.inr hx)
  have hbA : p.2 ∉ A := fun hx => hfresh.2.2.1 (Or.inl hx)
  have hbB : p.2 ∉ B := fun hx => hfresh.2.2.1 (Or.inr hx)
  have ho (a b : Γ) (hp : (a,b) = p ∨ (a,b) = (p.2,p.1)) :
      FixedOutside gs ps (insert a A) (insert b B) := by
    intro r hr hn
    by_cases hrp : r = p
    · subst r
      rcases hp with hp | hp
      · have h₁ := congrArg Prod.fst hp
        have h₂ := congrArg Prod.snd hp
        exact Or.inl ⟨Or.inl h₁.symm,Or.inl h₂.symm⟩
      · have h₁ := congrArg Prod.fst hp
        have h₂ := congrArg Prod.snd hp
        exact Or.inr ⟨Or.inl h₁.symm,Or.inl h₂.symm⟩
    · rcases hout r hr (by simp [hrp,hn]) with hh | hh
      · exact Or.inl ⟨Or.inr hh.1,Or.inr hh.2⟩
      · exact Or.inr ⟨Or.inr hh.1,Or.inr hh.2⟩
  constructor
  · refine ⟨?_,hfresh.2.2.2.mono ?_,fun r hr => hsub r (List.mem_cons_of_mem _ hr),ho _ _ (Or.inl rfl)⟩
    · simp only [Set.disjoint_insert_left,Set.mem_insert_iff,not_or,Set.disjoint_insert_right]
      tauto
    · intro x hx
      simp only [Set.mem_union,Set.mem_insert_iff] at hx ⊢
      tauto
  · refine ⟨?_,hfresh.2.2.2.mono ?_,fun r hr => hsub r (List.mem_cons_of_mem _ hr),ho _ _ (Or.inr rfl)⟩
    · simp only [Set.disjoint_insert_left,Set.mem_insert_iff,not_or,Set.disjoint_insert_right]
      tauto
    · intro x hx
      simp only [Set.mem_union,Set.mem_insert_iff] at hx ⊢
      tauto

lemma variance_node_bound (gs ps : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hf : ∀ S, 0 < f S)
    (hsig : HasSlotSignature f) (hgs : SlotsFresh gs ∅)
    (hw : ∀ p r, 0 < w p r)
    (hgood : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r →
      slotTotal gs f ∅ / (4*slotDefect gs f ∅ p r) ≤ w p r)
    (A B : Set Γ) (hnode : VarianceNode gs ps A B) (hne : ps ≠ []) :
    ∃ p qs, ps.Perm (p::qs) ∧ SlotsFresh (p::qs) A ∧
      VarianceNode gs qs (insert p.1 A) (insert p.2 B) ∧
      VarianceNode gs qs (insert p.2 A) (insert p.1 B) ∧
      slotVariance (p::qs) f H A - slotVariance qs f H (insert p.1 A) -
        slotVariance qs f H (insert p.2 A) ≤
        (1+8*(gs.length : ℝ))*restrictedEnergy (chainEdges gs) (chainConductance gs w f) H A B := by
  obtain ⟨p,hp,hsink⟩ := slot_scores_have_sink ps gs f hf hsig A ∅
    (hnode.2.1.mono Set.subset_union_left) hgs hnode.2.2.1 hne
  let qs := ps.erase p
  have hperm : ps.Perm (p::qs) := List.perm_cons_erase hp
  have hnode' := hnode.perm hperm
  have hfr := hnode'.2.1
  have hfrA : SlotsFresh (p::qs) A := hfr.mono Set.subset_union_left
  have hps : SlotsFresh qs (A ∪ Set.range (rootEmbedding p.1 p.2)) :=
    hfrA.2.2.2.mono (by
      intro x hx
      rcases hx with hx | ⟨i,rfl⟩
      · exact Or.inr (Or.inr hx)
      · cases i <;> simp [rootEmbedding])
  let W := pairMultiplier qs (w p)
  have hW : ∀ x, 0 < W x := pairMultiplier_pos qs (w p) (hw p)
  have hws : ∀ r ∈ qs, W r.1 = W r.2 := by
    intro r hr
    dsimp only [W]
    rw [pairMultiplier_on hps _ r hr r.1 (Or.inl rfl),
      pairMultiplier_on hps _ r hr r.2 (Or.inr rfl)]
  have hWp : W p.1 = 1 := pairMultiplier_fresh hps _ _ (Or.inr ⟨false,rfl⟩)
  have hWd : W p.2 = 1 := pairMultiplier_fresh hps _ _ (Or.inr ⟨true,rfl⟩)
  have hsink' : ∀ x ∈ slotPunctures qs,
      slotTotal x.2 f (insert p.1 (insert p.2 A))/W x.1.1 ≤
        4*(slotTotal qs f (insert p.1 A)+slotTotal qs f (insert p.2 A)) := by
    intro x hx
    have hxq : x.1 ∈ qs := (slotPunctures_perm qs x hx).mem_iff.mpr List.mem_cons_self
    have hxp : p ≠ x.1 := hfr.pair_ne_of_mem hxq
    have hxps : x.1 ∈ ps := hperm.mem_iff.mpr (List.mem_cons_of_mem _ hxq)
    have hpG := hnode.2.2.1 p hp
    have hxG := hnode.2.2.1 x.1 hxps
    have hcpos := slotDefect_pos gs f hf ∅ hgs p x.1 hpG hxG hxp
    have hzpos := slotTotal_pos ps f hf A (hnode.2.1.mono Set.subset_union_left)
    have hs := hsink x.1 hxps hxp
    rw [slotDefect_perm hperm,slotDefect_puncture qs p A f hfrA x hx] at hs
    have hg := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) hcpos)).mp (hgood p hpG x.1 hxG hxp)
    have hgz := mul_le_mul_of_nonneg_left hg hzpos.le
    have hbound : slotTotal x.2 f (insert p.1 (insert p.2 A)) ≤
        4*slotTotal ps f A*w p x.1 := by
      apply (mul_le_mul_iff_of_pos_right hcpos).mp
      nlinarith
    change slotTotal x.2 f (insert p.1 (insert p.2 A))/pairMultiplier qs (w p) x.1.1 ≤ _
    rw [pairMultiplier_on hps _ x.1 hxq x.1.1 (Or.inl rfl)]
    apply (div_le_iff₀ (hw p x.1)).mpr
    rw [slotTotal_perm hperm f,slotTotal_cons p qs f A hfrA.1 hfrA.2.1 hfrA.2.2.1] at hbound
    exact hbound
  have ht := transport_node_variance qs f H A p.1 p.2 W hf hsig hfrA.1 hfrA.2.1 hfrA.2.2.1
    hps hW hws hWp hWd hsink'
  have he := variance_energy_identification gs qs A B p w f H hw hf
    hnode'.2.2.1 hnode'.1 hfr hnode'.2.2.2
  have hqle : qs.length ≤ gs.length := by
    have hnodup := (hnode.2.1.nodup).erase p
    exact List.Subperm.length_le (List.subperm_of_subset hnodup (fun r hr => hnode'.2.2.1 r (List.mem_cons_of_mem _ hr)))
  have hqleR : (qs.length : ℝ) ≤ gs.length := by exact_mod_cast hqle
  have hepos : 0 ≤ restrictedEnergy (chainEdges gs) (chainConductance gs w f) H A B := by
    apply restrictedEnergy_nonneg
    intro ST _
    exact le_min (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
      (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
  have hfinal := ht.trans ((mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1+8*(qs.length : ℝ))).trans
    (mul_le_mul_of_nonneg_right (by linarith : (1:ℝ)+8*(qs.length:ℝ) ≤ 1+8*(gs.length:ℝ)) hepos))
  refine ⟨p,qs,hperm,hfrA,hnode'.children.1,hnode'.children.2,?_⟩
  rw [slotVariance_split qs f H hf A p hfrA,slotTotal_cons p qs f A hfrA.1 hfrA.2.1 hfrA.2.2.1]
  linarith

theorem transversal_variance_bound (gs : List (Γ × Γ)) (f H : Set Γ → ℝ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hf : ∀ S, 0 < f S)
    (hsig : HasSlotSignature f) (hgs : SlotsFresh gs ∅)
    (hw : ∀ p r, 0 < w p r)
    (hgood : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r →
      slotTotal gs f ∅ / (4*slotDefect gs f ∅ p r) ≤ w p r) :
    slotVariance gs f H ∅ ≤ (gs.length : ℝ)*(1+8*(gs.length : ℝ))*
      restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ := by
  apply adaptive_variance_bound f H hf (chainEdges gs) (chainConductance gs w f)
    (fun ST _ => le_min (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
      (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le))
    (1+8*(gs.length:ℝ)) (by positivity) (VarianceNode gs)
    (fun ps A B hnode hne => variance_node_bound gs ps f H w hf hsig hgs hw hgood A B hnode hne)
  exact ⟨by simp,by simpa using hgs,fun _ => id,fun r hr hn => False.elim (hn hr)⟩

end TransversalVariance

section ChoiceEnumeration
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance44 : Fintype Γ] [sectionInstance45 : DecidableEq Γ]

def pairSupport (ps : List (Γ × Γ)) : Set Γ :=
  {x | ∃ p ∈ ps, x = p.1 ∨ x = p.2}

omit sectionInstance44 sectionInstance45 in
@[simp] lemma pairSupport_nil [Fintype Γ] [DecidableEq Γ] : pairSupport ([] : List (Γ × Γ)) = ∅ := by ext; simp [pairSupport]
omit sectionInstance44 sectionInstance45 in
lemma pairSupport_cons [Fintype Γ] [DecidableEq Γ] (p : Γ × Γ) (ps : List (Γ × Γ)) :
    pairSupport (p::ps) = insert p.1 (insert p.2 (pairSupport ps)) := by
  ext x
  simp only [pairSupport,Set.mem_ofPred_eq,List.mem_cons,Set.mem_insert_iff]
  aesop

noncomputable def choiceVertices (ps : List (Γ × Γ)) (A : Set Γ) : Finset (Set Γ) :=
  match ps with
  | [] => {A}
  | p::ps => choiceVertices ps (insert p.1 A) ∪ choiceVertices ps (insert p.2 A)

omit sectionInstance44 sectionInstance45 in
lemma choiceVertices_fixed [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) (A S : Set Γ)
    (hS : S ∈ choiceVertices ps A) : A ⊆ S := by
  induction ps generalizing A with
  | nil =>
    rw [choiceVertices,Finset.mem_singleton] at hS
    exact hS ▸ Set.Subset.rfl
  | cons p ps ih =>
    rw [choiceVertices] at hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact (Set.subset_insert _ _).trans (ih _ hS)
    · exact (Set.subset_insert _ _).trans (ih _ hS)

omit sectionInstance44 sectionInstance45 in
lemma choiceVertices_excluded [Fintype Γ] [DecidableEq Γ] (ps : List (Γ × Γ)) (A B S : Set Γ)
    (hAB : Disjoint A B) (hps : ∀ p ∈ ps, p.1 ∉ B ∧ p.2 ∉ B)
    (hS : S ∈ choiceVertices ps A) : Disjoint B S := by
  induction ps generalizing A with
  | nil =>
    rw [choiceVertices,Finset.mem_singleton] at hS
    exact hS ▸ hAB.symm
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := hps p List.mem_cons_self
    have hrest := fun r hr => hps r (List.mem_cons_of_mem _ hr)
    rw [choiceVertices] at hS
    rcases Finset.mem_union.mp hS with hS | hS
    · exact ih _ (Set.disjoint_insert_left.mpr ⟨ha,hAB⟩) hrest hS
    · exact ih _ (Set.disjoint_insert_left.mpr ⟨hb,hAB⟩) hrest hS

lemma choiceVertices_disjoint (ps : List (Γ × Γ)) (A : Set Γ) (p : Γ × Γ)
    (hps : SlotsFresh (p::ps) A) :
    Disjoint (choiceVertices ps (insert p.1 A)) (choiceVertices ps (insert p.2 A)) := by
  apply Finset.disjoint_left.mpr
  intro S h₁ h₂
  have hp₁ : p.1 ∈ S := choiceVertices_fixed ps (insert p.1 A) S h₁ (Set.mem_insert _ _)
  have hp₂ : Disjoint {p.1} S := choiceVertices_excluded ps (insert p.2 A) {p.1} S
    (by simp only [Set.disjoint_singleton_right,Set.mem_insert_iff,not_or]; exact ⟨hps.1,hps.2.1⟩)
    (by
      intro r hr
      have hh := hps.2.2.2.elements_fresh r hr
      exact ⟨fun heq => hh.1 (Or.inl heq),fun heq => hh.2 (Or.inl heq)⟩) h₂
  exact Set.disjoint_left.mp hp₂ rfl hp₁

lemma slotTotal_eq_choice_sum (ps : List (Γ × Γ)) (A : Set Γ) (f : Set Γ → ℝ)
    (hps : SlotsFresh ps A) : slotTotal ps f A = ∑ S ∈ choiceVertices ps A, f S := by
  induction ps generalizing A with
  | nil => simp [choiceVertices,slotTotal_nil]
  | cons p ps ih =>
    rw [slotTotal_cons p ps f A hps.1 hps.2.1 hps.2.2.1,choiceVertices,
      Finset.sum_union (choiceVertices_disjoint ps A p hps)]
    congr 1
    · exact ih _ (hps.2.2.2.mono (by intro x hx; simp only [Set.mem_insert_iff] at hx ⊢; tauto))
    · exact ih _ (hps.2.2.2.mono (Set.subset_insert _ _))

lemma choiceVertices_card (ps : List (Γ × Γ)) (A : Set Γ) (hps : SlotsFresh ps A) :
    (choiceVertices ps A).card = 2^ps.length := by
  induction ps generalizing A with
  | nil => simp [choiceVertices]
  | cons p ps ih =>
    rw [choiceVertices,Finset.card_union_of_disjoint (choiceVertices_disjoint ps A p hps),
      ih _ (hps.2.2.2.mono (by intro x hx; simp only [Set.mem_insert_iff] at hx ⊢; tauto)),
      ih _ (hps.2.2.2.mono (Set.subset_insert _ _)),List.length_cons,pow_succ]
    omega

lemma mem_choiceVertices_iff (ps : List (Γ × Γ)) (A S : Set Γ) (hps : SlotsFresh ps A) :
    S ∈ choiceVertices ps A ↔
      A ⊆ S ∧ S ⊆ A ∪ pairSupport ps ∧ PlainState ps S := by
  induction ps generalizing A with
  | nil => simp [choiceVertices,pairSupport_nil,PlainState,Set.Subset.antisymm_iff,and_comm]
  | cons p ps ih =>
    have hf₁ : SlotsFresh ps (insert p.1 A) := hps.2.2.2.mono (by
      intro x hx; simp only [Set.mem_insert_iff] at hx ⊢; tauto)
    have hf₂ : SlotsFresh ps (insert p.2 A) := hps.2.2.2.mono (Set.subset_insert _ _)
    rw [choiceVertices,Finset.mem_union,ih _ hf₁,ih _ hf₂]
    have hnot₁ : p.1 ∉ pairSupport ps := by
      rintro ⟨r,hr,h⟩
      have hh := hps.2.2.2.elements_fresh r hr
      rcases h with he | he
      · exact hh.1 (Or.inl he.symm)
      · exact hh.2 (Or.inl he.symm)
    have hnot₂ : p.2 ∉ pairSupport ps := by
      rintro ⟨r,hr,h⟩
      have hh := hps.2.2.2.elements_fresh r hr
      rcases h with he | he
      · exact hh.1 (Or.inr (Or.inl he.symm))
      · exact hh.2 (Or.inr (Or.inl he.symm))
    constructor
    · rintro (⟨hfix,hsupp,hsing⟩ | ⟨hfix,hsupp,hsing⟩)
      · refine ⟨(Set.subset_insert _ _).trans hfix,?_,?_⟩
        · intro x hx
          have hh := hsupp hx
          rw [pairSupport_cons]
          simp only [Set.mem_union,Set.mem_insert_iff] at hh ⊢
          tauto
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · left
            refine ⟨hfix (Set.mem_insert _ _),?_⟩
            intro hbad
            have hh := hsupp hbad
            rcases hh with hh | hh
            · rcases hh with hh | hh
              · exact hps.1 hh.symm
              · exact hps.2.2.1 hh
            · exact hnot₂ hh
          · exact hsing r hr
      · refine ⟨(Set.subset_insert _ _).trans hfix,?_,?_⟩
        · intro x hx
          have hh := hsupp hx
          rw [pairSupport_cons]
          simp only [Set.mem_union,Set.mem_insert_iff] at hh ⊢
          tauto
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · right
            refine ⟨hfix (Set.mem_insert _ _),?_⟩
            intro hbad
            have hh := hsupp hbad
            rcases hh with hh | hh
            · rcases hh with hh | hh
              · exact hps.1 hh
              · exact hps.2.1 hh
            · exact hnot₁ hh
          · exact hsing r hr
    · rintro ⟨hfix,hsupp,hsing⟩
      have hp := hsing p List.mem_cons_self
      have hrest : PlainState ps S := fun r hr => hsing r (List.mem_cons_of_mem _ hr)
      rcases hp with hp | hp
      · left
        refine ⟨Set.insert_subset hp.1 hfix,?_,hrest⟩
        intro x hx
        have hh := hsupp hx
        rw [pairSupport_cons] at hh
        simp only [Set.mem_union,Set.mem_insert_iff] at hh ⊢
        rcases hh with hh | rfl | rfl | hh
        · exact Or.inl (Or.inr hh)
        · exact Or.inl (Or.inl rfl)
        · exact False.elim (hp.2 hx)
        · exact Or.inr hh
      · right
        refine ⟨Set.insert_subset hp.1 hfix,?_,hrest⟩
        intro x hx
        have hh := hsupp hx
        rw [pairSupport_cons] at hh
        simp only [Set.mem_union,Set.mem_insert_iff] at hh ⊢
        rcases hh with hh | rfl | rfl | hh
        · exact Or.inl (Or.inr hh)
        · exact False.elim (hp.2 hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hh

lemma choiceVertices_plain (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) :
    choiceVertices gs ∅ = Finset.univ.filter (PlainState gs) := by
  ext S
  rw [mem_choiceVertices_iff gs ∅ S hgs]
  simp [hcover]

lemma slotTotal_eq_plain_sum (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (f : Set Γ → ℝ) :
    slotTotal gs f ∅ = ∑ S ∈ Finset.univ.filter (PlainState gs), f S := by
  rw [slotTotal_eq_choice_sum gs ∅ f hgs,choiceVertices_plain gs hgs hcover]

lemma slotVariance_eq_plain_variance (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (f H : Set Γ → ℝ) :
    slotVariance gs f H ∅ =
      (∑ S ∈ Finset.univ.filter (PlainState gs), f S*(H S)^2) -
      (∑ S ∈ Finset.univ.filter (PlainState gs), f S*H S)^2 /
        (∑ S ∈ Finset.univ.filter (PlainState gs), f S) := by
  unfold slotVariance
  rw [slotTotal_eq_plain_sum gs hgs hcover,slotTotal_eq_plain_sum gs hgs hcover,
    slotTotal_eq_plain_sum gs hgs hcover]

end ChoiceEnumeration

section DefectEnumeration
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance46 : Fintype Γ] [sectionInstance47 : DecidableEq Γ]

omit sectionInstance46 sectionInstance47 in
lemma pairSupport_perm [Fintype Γ] [DecidableEq Γ] {ps qs : List (Γ × Γ)} (hp : ps.Perm qs) : pairSupport ps = pairSupport qs := by
  ext x
  simp only [pairSupport,Set.mem_ofPred_eq,hp.mem_iff]

lemma SlotsFresh.support_disjoint {ps : List (Γ × Γ)} {A : Set Γ} (h : SlotsFresh ps A) :
    Disjoint (pairSupport ps) A := by
  apply Set.disjoint_left.mpr
  rintro x ⟨p,hp,hx⟩ hxA
  rcases hx with rfl | rfl
  · exact (h.elements_fresh p hp).1 hxA
  · exact (h.elements_fresh p hp).2 hxA

omit sectionInstance46 sectionInstance47 in
lemma PlainState.perm [Fintype Γ] [DecidableEq Γ] {ps qs : List (Γ × Γ)} {S : Set Γ} (h : PlainState ps S)
    (hp : ps.Perm qs) : PlainState qs S := fun p hm => h p (hp.mem_iff.mpr hm)

omit sectionInstance46 sectionInstance47 in
lemma DefectState.perm [Fintype Γ] [DecidableEq Γ] {ps qs : List (Γ × Γ)} {p r : Γ × Γ} {S : Set Γ}
    (h : DefectState ps p r S) (hp : ps.Perm qs) : DefectState qs p r S := by
  exact ⟨hp.mem_iff.mp h.1,hp.mem_iff.mp h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
    fun t ht => h.2.2.2.2.2 t (hp.mem_iff.mpr ht)⟩

lemma choiceVertices_defect (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (p r : Γ × Γ)
    (hp : p ∈ gs) (hr : r ∈ gs) (hpr : p ≠ r) :
    choiceVertices ((gs.erase p).erase r) {r.1,r.2} =
      Finset.univ.filter (DefectState gs p r) := by
  let ps := (gs.erase p).erase r
  have hperm : gs.Perm (p::r::ps) := slots_perm_two hp hr hpr
  have hslots := (SlotsFresh.perm hperm ∅).mp hgs
  have htail : SlotsFresh ps {r.1,r.2} := hslots.2.2.2.2.2.2.mono (by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false] at hx ⊢
    tauto)
  have hno : p.1 ∉ pairSupport (r::ps) ∧ p.2 ∉ pairSupport (r::ps) := by
    exact ⟨fun hx => Set.disjoint_left.mp hslots.2.2.2.support_disjoint hx (Or.inl rfl),
      fun hx => Set.disjoint_left.mp hslots.2.2.2.support_disjoint hx (Or.inr (Or.inl rfl))⟩
  have htailSupport : ({r.1,r.2} : Set Γ) ∪ pairSupport ps = pairSupport (r::ps) := by
    rw [pairSupport_cons]
    ext x
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  have hcover' : pairSupport (p::r::ps) = Set.univ := (pairSupport_perm hperm).symm.trans hcover
  ext S
  rw [mem_choiceVertices_iff _ _ _ htail,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · rintro ⟨hfix,hsupp,hsing⟩
    refine ⟨hp,hr,hpr,⟨?_,?_⟩,⟨hfix (Or.inl rfl),hfix (Or.inr rfl)⟩,?_⟩
    · intro hx; exact hno.1 (htailSupport ▸ hsupp hx)
    · intro hx; exact hno.2 (htailSupport ▸ hsupp hx)
    · intro t ht htp htr
      have ht' : t ∈ p::r::ps := hperm.mem_iff.mp ht
      simp only [List.mem_cons] at ht'
      exact hsing t (ht'.resolve_left htp |>.resolve_left htr)
  · intro hdef
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rcases hx with rfl | hx
      · exact hdef.2.2.2.2.1.1
      · exact hx ▸ hdef.2.2.2.2.1.2
    · intro x hx
      have hh : x ∈ pairSupport (p::r::ps) := hcover' ▸ Set.mem_univ x
      rw [pairSupport_cons] at hh
      rcases hh with rfl | rfl | hh
      · exact False.elim (hdef.2.2.2.1.1 hx)
      · exact False.elim (hdef.2.2.2.1.2 hx)
      · exact htailSupport ▸ hh
    · intro t ht
      exact hdef.2.2.2.2.2 t (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
        (hslots.pair_ne_of_mem (List.mem_cons_of_mem _ ht)).symm
        (hslots.2.2.2.pair_ne_of_mem ht).symm

lemma slotDefect_eq_defect_sum (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (f : Set Γ → ℝ) (p r : Γ × Γ)
    (hp : p ∈ gs) (hr : r ∈ gs) (hpr : p ≠ r) :
    slotDefect gs f ∅ p r = ∑ S ∈ Finset.univ.filter (DefectState gs p r), f S := by
  have hslots := (SlotsFresh.perm (slots_perm_two hp hr hpr) ∅).mp hgs
  have htail : SlotsFresh ((gs.erase p).erase r) {r.1,r.2} := hslots.2.2.2.2.2.2.mono (by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false] at hx ⊢
    tauto)
  unfold slotDefect
  simp only [insert_empty_eq]
  rw [slotTotal_eq_choice_sum _ _ f htail,choiceVertices_defect gs hgs hcover p r hp hr hpr]

lemma choiceVertices_alternatives (ps : List (Γ × Γ)) (A : Set Γ) (p : Γ × Γ)
    (hps : SlotsFresh (p::ps) A) :
    slotTotal (p::ps) (fun _ => (1:ℝ)) A = 2^(ps.length+1) := by
  rw [slotTotal_eq_choice_sum _ _ _ hps]
  simp [choiceVertices_card _ _ hps]

end DefectEnumeration

section DefectTransport
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance48 : Fintype Γ] [sectionInstance49 : DecidableEq Γ]

def SamePair (p q : Γ × Γ) : Prop := q = p ∨ q = p.swap

omit sectionInstance48 sectionInstance49 in
lemma SamePair.full [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) (S : Set Γ) :
    PairFull q S ↔ PairFull p S := by
  rcases h with rfl | rfl <;> simp [PairFull,and_comm]
omit sectionInstance48 sectionInstance49 in
lemma SamePair.empty [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) (S : Set Γ) :
    PairEmpty q S ↔ PairEmpty p S := by
  rcases h with rfl | rfl <;> simp [PairEmpty,and_comm]
omit sectionInstance48 sectionInstance49 in
lemma SamePair.single [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) (S : Set Γ) :
    PairSingle q S ↔ PairSingle p S := by
  rcases h with rfl | rfl <;> simp [PairSingle,or_comm]
omit sectionInstance48 sectionInstance49 in
lemma SamePair.set [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) :
    ({q.1,q.2} : Set Γ) = {p.1,p.2} := by
  rcases h with rfl | rfl <;> simp [Set.pair_comm]
omit sectionInstance48 sectionInstance49 in
lemma SamePair.insert [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) (A : Set Γ) :
    insert q.1 (insert q.2 A) = insert p.1 (insert p.2 A) := by
  rcases h with rfl | rfl <;> simp [Set.insert_comm]
omit sectionInstance48 sectionInstance49 in
lemma SamePair.fresh [Fintype Γ] [DecidableEq Γ] {p q : Γ × Γ} (h : SamePair p q) (ps : List (Γ × Γ)) (A : Set Γ) :
    SlotsFresh (q::ps) A ↔ SlotsFresh (p::ps) A := by
  rcases h with rfl | rfl
  · rfl
  · simp only [SlotsFresh,Prod.fst_swap,Prod.snd_swap,ne_eq]
    rw [Set.insert_comm]
    tauto

lemma slot_energy_le_chain (gs ps : List (Γ × Γ)) (A : Set Γ) (p d : Γ)
    (W : Γ → ℝ) (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f H : Set Γ → ℝ)
    (hw : ∀ p r, 0 < w p r) (hf : ∀ S, 0 < f S)
    (hv : ∀ S ∈ slotVertices ps A (rootEmbedding p d),
      ChainState gs S ∧ missingMultiplier ps (rootEmbedding p d) W S = chainMultiplier gs w S) :
    slotGraphEnergy ps f H A (rootEmbedding p d) W ≤
      restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ := by
  unfold slotGraphEnergy restrictedEnergy
  simp only [EdgeRespects,Respects,Set.empty_subset,Set.empty_disjoint,true_and,ite_true]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hE : slotGraphEdges ps A (rootEmbedding p d) ⊆ chainEdges gs := by
    intro ST hST
    obtain ⟨hp,ha⟩ := Finset.mem_filter.mp hST
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv _ hs).1,(hv _ ht).1,ha⟩
  calc
    _ = ∑ ST ∈ slotGraphEdges ps A (rootEmbedding p d),
        chainConductance gs w f ST*(H ST.1-H ST.2)^2 := by
      apply Finset.sum_congr rfl
      intro ST hST
      obtain ⟨hs,ht⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hST).1
      simp only [slotEdgeEnergy,(hv _ hs).2,(hv _ ht).2,chainConductance]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hE
      intro ST _ _
      exact mul_nonneg (le_min
        (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
        (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)) (sq_nonneg _)

lemma defect_vertex_identification (gs ps : List (Γ × Γ)) (p r u v : Γ × Γ)
    (hperm : gs.Perm (p::r::ps)) (hgs : SlotsFresh gs ∅)
    (hu : SamePair p u) (hv : SamePair r v)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (S : Set Γ) (hS : S ∈ slotVertices ps {v.2} (rootEmbedding v.1 u.1)) :
    ChainState gs S ∧ missingMultiplier ps (rootEmbedding v.1 u.1)
      (pairMultiplier (r::ps) (w p)) S = chainMultiplier gs w S := by
  have hslots := (SlotsFresh.perm hperm ∅).mp hgs
  have horient : SlotsFresh (u::v::ps) ∅ := by
    apply (hu.fresh _ _).mpr
    change _ ∧ _ ∧ _ ∧ SlotsFresh (v::ps) (insert p.1 (insert p.2 ∅))
    exact ⟨hslots.1,hslots.2.1,hslots.2.2.1,(hv.fresh _ _).mpr hslots.2.2.2⟩
  have hfull : insert u.1 (insert u.2 (insert v.1 (insert v.2 (∅ : Set Γ)))) =
      insert v.1 (insert v.2 (insert u.1 (insert u.2 ∅))) := by
    ext x; simp only [Set.mem_insert_iff]; tauto
  have htail := horient.2.2.2.2.2.2
  have hbase : SlotsFresh ps ({v.2} ∪ Set.range (rootEmbedding v.1 u.1)) :=
    htail.mono (by
      intro x hx
      rcases hx with hx | ⟨i,rfl⟩
      · simp only [Set.mem_singleton_iff] at hx; subst x; simp
      · cases i <;> simp [rootEmbedding])
  have hne : v.1 ≠ u.1 := by
    intro he; exact horient.2.2.2.2.1 (Or.inl he)
  have hvu : v.2 ≠ u.1 := by
    intro he; exact horient.2.2.2.2.2.1 (Or.inl he)
  have heA : ∀ j, rootEmbedding v.1 u.1 j ∉ ({v.2} : Set Γ) := by
    intro j; cases j
    · exact horient.2.2.2.1
    · exact hvu.symm
  have hinc : v.2 ∈ S := slotVertices_fixed ps {v.2} _ S hS rfl
  have heB : ∀ j, rootEmbedding v.1 u.1 j ∉ ({u.2} : Set Γ) := by
    intro j; cases j
    · exact fun he => horient.2.2.2.2.1 (Or.inr (Or.inl he))
    · exact horient.1
  have hexc : u.2 ∉ S := by
    have hh := slotVertices_excluded ps {v.2} {u.2} (rootEmbedding v.1 u.1)
      (by simpa only [Set.disjoint_singleton] using (show v.2 ≠ u.2 from fun he =>
        horient.2.2.2.2.2.1 (Or.inr (Or.inl he)))) heB
      (fun t ht => let hh := htail.elements_fresh t ht
                   ⟨fun he => hh.1 (Or.inr (Or.inr (Or.inr (Or.inl he)))),
                    fun he => hh.2 (Or.inr (Or.inr (Or.inr (Or.inl he))))⟩) S hS
    exact fun hx => Set.disjoint_left.mp hh rfl hx
  have hmem (t : Γ × Γ) (ht : t ∈ gs) (hp : t ≠ p) (hr : t ≠ r) : t ∈ ps :=
    ((List.mem_cons.mp (hperm.mem_iff.mp ht)).resolve_left hp |> List.mem_cons.mp).resolve_left hr
  have hp : p ∈ gs := hperm.mem_iff.mpr List.mem_cons_self
  have hr : r ∈ gs := hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpr : p ≠ r := hslots.pair_ne_of_mem List.mem_cons_self
  have hcl := slotVertices_classify ps {v.2} _ (rootEmbedding_injective _ _ hne) heA hbase S hS
  rcases hcl with ⟨j,hj,hrest⟩ | ⟨t,ht,he,hfull,hrest⟩
  · cases j
    · have hdef : DefectState gs p r S := by
        refine ⟨hp,hr,hpr,(hu.empty S).mp ⟨?_,hexc⟩,(hv.full S).mp ⟨?_,hinc⟩,?_⟩
        · exact fun hh => Bool.noConfusion ((hj true).mp hh)
        · exact (hj false).mpr rfl
        · intro t ht htp htr; exact hrest t (hmem t ht htp htr)
      refine ⟨Or.inr ⟨p,r,hdef⟩,?_⟩
      rw [chainMultiplier_defect gs w S hdef,missingMultiplier_old ps _ _ S false hj hrest]
      apply pairMultiplier_on hslots.2.2.2 _ r List.mem_cons_self v.1
      rcases hv with rfl | rfl <;> simp
    · have hplain : PlainState gs S := by
        intro t ht
        by_cases ht₁ : t = p
        · subst t; apply (hu.single S).mp; exact Or.inl ⟨(hj true).mpr rfl,hexc⟩
        by_cases ht₂ : t = r
        · subst t; apply (hv.single S).mp
          exact Or.inr ⟨hinc,fun hh => Bool.noConfusion ((hj false).mp hh)⟩
        exact hrest t (hmem t ht ht₁ ht₂)
      refine ⟨Or.inl hplain,?_⟩
      rw [chainMultiplier_plain gs w S hplain,missingMultiplier_old ps _ _ S true hj hrest]
      apply pairMultiplier_fresh hslots.2.2.2
      rcases hu with rfl | rfl <;> simp [rootEmbedding]
  · have hdef : DefectState gs p t S := by
      refine ⟨hp,hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)),
        hslots.pair_ne_of_mem (List.mem_cons_of_mem _ ht),(hu.empty S).mp ⟨he true,hexc⟩,hfull,?_⟩
      intro z hz hzp hzt
      by_cases hzr : z = r
      · subst z; exact (hv.single S).mp (Or.inr ⟨hinc,he false⟩)
      · exact hrest z (hmem z hz hzp hzr) hzt
    refine ⟨Or.inr ⟨p,t,hdef⟩,?_⟩
    rw [chainMultiplier_defect gs w S hdef,
      missingMultiplier_new ps htail.nodup _ _ S t ht he hfull hrest]
    exact pairMultiplier_on hslots.2.2.2 _ t (List.mem_cons_of_mem _ ht) t.1 (Or.inl rfl)

lemma SamePair.fresh_two {p r u v : Γ × Γ} (hu : SamePair p u) (hv : SamePair r v)
    (ps : List (Γ × Γ)) (A : Set Γ) (h : SlotsFresh (p::r::ps) A) :
    SlotsFresh (u::v::ps) A := by
  apply (hu.fresh _ _).mpr
  exact ⟨h.1,h.2.1,h.2.2.1,(hv.fresh _ _).mpr h.2.2.2⟩

lemma slotDefect_rest (gs ps : List (Γ × Γ)) (p r : Γ × Γ)
    (hperm : gs.Perm (p::r::ps)) (f : Set Γ → ℝ) :
    slotDefect gs f ∅ p r = slotTotal ps f {r.1,r.2} := by
  rw [slotDefect_perm hperm]
  simp [slotDefect]

lemma defect_puncture_le (gs ps : List (Γ × Γ)) (p r u v : Γ × Γ)
    (hperm : gs.Perm (p::r::ps)) (hgs : SlotsFresh gs ∅)
    (hu : SamePair p u) (hv : SamePair r v) (f : Set Γ → ℝ) (hf : ∀ S, 0 < f S)
    (x : (Γ × Γ) × List (Γ × Γ)) (hx : x ∈ slotPunctures ps) :
    slotTotal x.2 f (insert v.1 (insert u.1 {v.2})) ≤ slotDefect gs f ∅ x.1 r := by
  have hxp := slotPunctures_perm ps x hx
  have hxmem : x.1 ∈ ps := hxp.mem_iff.mpr List.mem_cons_self
  have hslots := (SlotsFresh.perm hperm ∅).mp hgs
  have hpt := hslots.pair_ne_of_mem (List.mem_cons_of_mem _ hxmem)
  have hrt := hslots.2.2.2.pair_ne_of_mem hxmem
  have hpr := hslots.pair_ne_of_mem List.mem_cons_self
  have heq : insert v.1 (insert u.1 ({v.2} : Set Γ)) = insert u.1 {r.1,r.2} := by
    rw [Set.insert_comm v.1 u.1,hv.set]
  rw [heq,slotDefect_perm (hperm.trans ((hxp.cons r).cons p))]
  simp only [slotDefect]
  simp [hpt,hrt,hpr,insert_empty_eq]
  have hp₁ : p.1 ∉ ({r.1,r.2} : Set Γ) := by
    rintro (he | he)
    · exact hslots.2.2.2.2.1 (Or.inl he.symm)
    · exact hslots.2.2.2.2.2.1 (Or.inl he.symm)
  have hp₂ : p.2 ∉ ({r.1,r.2} : Set Γ) := by
    rintro (he | he)
    · exact hslots.2.2.2.2.1 (Or.inr (Or.inl he.symm))
    · exact hslots.2.2.2.2.2.1 (Or.inr (Or.inl he.symm))
  rw [slotTotal_cons p x.2 f {r.1,r.2} hslots.1 hp₁ hp₂]
  rcases hu with rfl | rfl
  · exact le_add_of_nonneg_right (slotTotal_nonneg _ f (fun S => (hf S).le) _)
  · exact le_add_of_nonneg_left (slotTotal_nonneg _ f (fun S => (hf S).le) _)

theorem defect_conditional_transport (gs ps : List (Γ × Γ)) (p r u v : Γ × Γ)
    (hperm : gs.Perm (p::r::ps)) (hgs : SlotsFresh gs ∅)
    (hu : SamePair p u) (hv : SamePair r v)
    (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ p r, 0 < w p r)
    (hgood : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r) :
    let z := slotTotal gs f ∅
    let sp := slotDefect gs f ∅ p r
    let sd := slotTotal ps f {u.1,v.2}
    sd*(slotDefect gs (fun S => f S*H S) ∅ p r/sp -
      slotTotal ps (fun S => f S*H S) {u.1,v.2}/sd)^2 ≤
      (4*sd/z+1+8*(ps.length:ℝ))*
        restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ := by
  let z := slotTotal gs f ∅
  let sp := slotDefect gs f ∅ p r
  let sd := slotTotal ps f {u.1,v.2}
  let W := pairMultiplier (r::ps) (w p)
  let D := restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅
  have hslots := (SlotsFresh.perm hperm ∅).mp hgs
  have horient := hu.fresh_two hv ps ∅ hslots
  have hp : p ∈ gs := hperm.mem_iff.mpr List.mem_cons_self
  have hr : r ∈ gs := hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpr := hslots.pair_ne_of_mem List.mem_cons_self
  have hz : 0 < z := slotTotal_pos gs f hf ∅ hgs
  have hsp : 0 < sp := slotDefect_pos gs f hf ∅ hgs p r hp hr hpr
  have hsd : 0 < sd := slotTotal_pos ps f hf _ (horient.2.2.2.2.2.2.mono (by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp))
  have hbase : SlotsFresh ps ({v.2} ∪ Set.range (rootEmbedding v.1 u.1)) :=
    horient.2.2.2.2.2.2.mono (by
      intro x hx
      rcases hx with hx | ⟨i,rfl⟩
      · simp only [Set.mem_singleton_iff] at hx; subst x; simp
      · cases i <;> simp [rootEmbedding])
  have hne : v.1 ≠ u.1 := fun he => horient.2.2.2.2.1 (Or.inl he)
  have hpA : v.1 ∉ ({v.2} : Set Γ) := horient.2.2.2.1
  have hdA : u.1 ∉ ({v.2} : Set Γ) := fun he => horient.2.2.2.2.2.1 (Or.inl he.symm)
  have hW : ∀ x, 0 < W x := pairMultiplier_pos _ _ (hw p)
  have hws : ∀ t ∈ ps, W t.1 = W t.2 := by
    intro t ht
    dsimp [W]
    rw [pairMultiplier_on hslots.2.2.2 _ t (List.mem_cons_of_mem _ ht) t.1 (Or.inl rfl),
      pairMultiplier_on hslots.2.2.2 _ t (List.mem_cons_of_mem _ ht) t.2 (Or.inr rfl)]
  have hWp : W v.1 = w p r := by
    apply pairMultiplier_on hslots.2.2.2 _ r List.mem_cons_self v.1
    rcases hv with rfl | rfl <;> simp
  have hWd : W u.1 = 1 := by
    apply pairMultiplier_fresh hslots.2.2.2
    rcases hu with rfl | rfl <;> simp
  have heqsp (g : Set Γ → ℝ) : slotTotal ps g (insert v.1 {v.2}) = slotDefect gs g ∅ p r := by
    rw [hv.set,slotDefect_rest gs ps p r hperm g]
  have hgoodpr : z ≤ 4*sp*w p r := by
    have hh := (div_le_iff₀ (by positivity : 0 < 4*sp)).mp (hgood p hp r hr hpr)
    dsimp [z,sp] at *; nlinarith
  have hfirst : 1/(sp*w p r) ≤ 4/z := by
    apply (div_le_div_iff₀ (mul_pos hsp (hw p r)) hz).mpr
    nlinarith
  have hsink : ∀ x ∈ slotPunctures ps,
      slotTotal x.2 f (insert v.1 (insert u.1 {v.2}))/W x.1.1 ≤ 4*sp := by
    intro x hx
    have hxmem : x.1 ∈ ps := (slotPunctures_perm ps x hx).mem_iff.mpr List.mem_cons_self
    have hxg : x.1 ∈ gs := hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxmem))
    have hpt := hslots.pair_ne_of_mem (List.mem_cons_of_mem _ hxmem)
    have hrt := hslots.2.2.2.pair_ne_of_mem hxmem
    have hcx := slotDefect_pos gs f hf ∅ hgs p x.1 hp hxg hpt
    have htriple := slotDefect_triple_bound gs f hf hsig ∅ hgs p x.1 r hp hxg hr hpt hrt.symm hpr
    have hvle := defect_puncture_le gs ps p r u v hperm hgs hu hv f hf x hx
    have hg := (div_le_iff₀ (by positivity : 0 < 4*slotDefect gs f ∅ p x.1)).mp
      (hgood p hp x.1 hxg hpt)
    have hg' := mul_le_mul_of_nonneg_left hg hsp.le
    have hv' := mul_le_mul_of_nonneg_left hvle hcx.le
    have hb : slotTotal x.2 f (insert v.1 (insert u.1 {v.2})) ≤ 4*sp*w p x.1 := by
      apply (mul_le_mul_iff_of_pos_right hcx).mp
      dsimp [z,sp] at *
      nlinarith
    dsimp [W]
    rw [pairMultiplier_on hslots.2.2.2 _ x.1 (List.mem_cons_of_mem _ hxmem) x.1.1 (Or.inl rfl)]
    exact (div_le_iff₀ (hw p x.1)).mpr hb
  have hsum := list_sum_map_le_const (slotPunctures ps)
    (fun x => slotTotal x.2 f (insert v.1 (insert u.1 {v.2}))/W x.1.1) (4*sp) hsink
  rw [slotPunctures_length] at hsum
  have hcoef : sd*rootCoefficient ps f {v.2} v.1 u.1 W ≤ 4*sd/z+1+8*(ps.length:ℝ) := by
    unfold rootCoefficient
    rw [heqsp f,hWp,hWd]
    dsimp only
    rw [mul_one]
    change sd*(1/(sp*w p r)+1/sd+2/(sp*sd)*_) ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hfirst hsd.le
    have h₂ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2/sp by positivity)
    have heq (a b : ℝ) : sd*(a+1/sd+2/(sp*sd)*b) = sd*a+1+(2/sp)*b := by
      field_simp

    rw [heq]
    have heq' : 2/sp*((ps.length:ℝ)*(4*sp)) = 8*(ps.length:ℝ) := by
      field_simp
      ; ring
    rw [heq'] at h₂
    calc
      _ ≤ sd*(4/z)+1+8*(ps.length:ℝ) := by linarith only [h₁,h₂]
      _ = _ := by ring
  have he := slot_energy_le_chain gs ps {v.2} v.1 u.1 W w f H hw hf
    (defect_vertex_identification gs ps p r u v hperm hgs hu hv w)
  have ht := transport_graph_bound ps f H {v.2} v.1 u.1 W hf hsig hne hpA hdA hbase hW hws
  have hcp := rootCoefficient_pos ps f hf {v.2} v.1 u.1 W hbase hW
  have hD : 0 ≤ D := restrictedEnergy_nonneg _ _ _ _ _ (by
    intro ST _
    exact le_min (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
      (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le))
  have htnew := mul_le_mul_of_nonneg_left ht hsd.le
  rw [← mul_assoc] at htnew
  have hb := htnew.trans
    ((mul_le_mul_of_nonneg_left he (mul_nonneg hsd.le hcp.le)).trans
      (mul_le_mul_of_nonneg_right hcoef hD))
  simpa only [heqsp f,heqsp (fun S => f S*H S),← mul_assoc] using hb

end DefectTransport

section DefectMeans
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance50 : Fintype Γ] [sectionInstance51 : DecidableEq Γ]

def orientPair (p : Γ × Γ) (b : Bool) : Γ × Γ := if b then p.swap else p
omit sectionInstance50 sectionInstance51 in
lemma orientPair_same [Fintype Γ] [DecidableEq Γ] (p : Γ × Γ) (b : Bool) : SamePair p (orientPair p b) := by
  cases b <;> simp [orientPair,SamePair]

lemma slotTotal_four (gs ps : List (Γ × Γ)) (p r : Γ × Γ)
    (hperm : gs.Perm (p::r::ps)) (hgs : SlotsFresh gs ∅) (f : Set Γ → ℝ) :
    ∑ o : Bool × Bool, slotTotal ps f {(orientPair p o.1).1,(orientPair r o.2).2} =
      slotTotal gs f ∅ := by
  have hslots := (SlotsFresh.perm hperm ∅).mp hgs
  have hr₁ : r.1 ∉ (insert p.1 (∅ : Set Γ)) := fun hx => hslots.2.2.2.2.1 (by
    simp only [Set.mem_insert_iff] at hx ⊢; tauto)
  have hr₂ : r.2 ∉ (insert p.1 (∅ : Set Γ)) := fun hx => hslots.2.2.2.2.2.1 (by
    simp only [Set.mem_insert_iff] at hx ⊢; tauto)
  have hr₃ : r.1 ∉ (insert p.2 (∅ : Set Γ)) := fun hx => hslots.2.2.2.2.1 (Or.inr hx)
  have hr₄ : r.2 ∉ (insert p.2 (∅ : Set Γ)) := fun hx => hslots.2.2.2.2.2.1 (Or.inr hx)
  rw [slotTotal_perm hperm f,slotTotal_cons p (r::ps) f ∅ hslots.1 hslots.2.1 hslots.2.2.1,
    slotTotal_cons r ps f _ hslots.2.2.2.1 hr₁ hr₂,
    slotTotal_cons r ps f _ hslots.2.2.2.1 hr₃ hr₄]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,orientPair,Bool.false_eq_true,
    ite_false,ite_true,Prod.fst_swap,Prod.snd_swap,insert_empty_eq]
  rw [Set.pair_comm r.1 p.1,Set.pair_comm r.2 p.1,Set.pair_comm r.1 p.2,Set.pair_comm r.2 p.2]
  ring

lemma weighted_square_mean {J : Type*} [Fintype J] (w x : J → ℝ) (hw : ∀ j, 0 < w j) :
    (∑ j, w j*x j)^2/(∑ j, w j) ≤ ∑ j, w j*(x j)^2 := by
  have h := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun j => w j*x j) (fun j _ => hw j)
  have heq : (∑ j, (w j*x j)^2/w j) = ∑ j, w j*(x j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    field_simp [ne_of_gt (hw j)]

  rw [heq] at h
  exact h

theorem defect_mean_bound (gs : List (Γ × Γ)) (p r : Γ × Γ)
    (hgs : SlotsFresh gs ∅) (hp : p ∈ gs) (hr : r ∈ gs) (hpr : p ≠ r)
    (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S) (hsig : HasSlotSignature f)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ p r, 0 < w p r)
    (hgood : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r) :
    slotTotal gs f ∅ *
      (slotDefect gs (fun S => f S*H S) ∅ p r/slotDefect gs f ∅ p r -
        slotTotal gs (fun S => f S*H S) ∅/slotTotal gs f ∅)^2 ≤
      (8+32*(gs.length:ℝ))*restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ := by
  let ps := (gs.erase p).erase r
  have hperm : gs.Perm (p::r::ps) := slots_perm_two hp hr hpr
  let z := slotTotal gs f ∅
  let m := slotDefect gs (fun S => f S*H S) ∅ p r/slotDefect gs f ∅ p r
  let s : Bool × Bool → ℝ := fun o => slotTotal ps f {(orientPair p o.1).1,(orientPair r o.2).2}
  let a : Bool × Bool → ℝ := fun o => slotTotal ps (fun S => f S*H S)
    {(orientPair p o.1).1,(orientPair r o.2).2}
  let D := restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅
  have hz : 0 < z := slotTotal_pos gs f hf ∅ hgs
  have hs : ∀ o, 0 < s o := by
    intro o
    have hh := (orientPair_same p o.1).fresh_two (orientPair_same r o.2) ps ∅
      ((SlotsFresh.perm hperm ∅).mp hgs)
    apply slotTotal_pos ps f hf _ (hh.2.2.2.2.2.2.mono _)
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hsum : ∑ o, s o = z := slotTotal_four gs ps p r hperm hgs f
  have hsumA : ∑ o, a o = slotTotal gs (fun S => f S*H S) ∅ :=
    slotTotal_four gs ps p r hperm hgs _
  have ha (o : Bool × Bool) : s o*(m-a o/s o) = s o*m-a o := by
    field_simp [ne_of_gt (hs o)]

  have hmean := weighted_square_mean s (fun o => m-a o/s o) hs
  simp_rw [ha] at hmean
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hsum,hsumA] at hmean
  have heq : (z*m-slotTotal gs (fun S => f S*H S) ∅)^2/z =
      z*(m-slotTotal gs (fun S => f S*H S) ∅/z)^2 := by
    field_simp

  rw [heq] at hmean
  have hc (o : Bool × Bool) : s o*(m-a o/s o)^2 ≤
      (4*s o/z+1+8*(ps.length:ℝ))*D :=
    defect_conditional_transport gs ps p r (orientPair p o.1) (orientPair r o.2)
      hperm hgs (orientPair_same p o.1) (orientPair_same r o.2) f H hf hsig w hw hgood
  have hsumc := Finset.sum_le_sum (fun o (_ : o ∈ (Finset.univ : Finset (Bool × Bool))) => hc o)
  have hsumcoef : (∑ o : Bool × Bool, (4*s o/z+1+8*(ps.length:ℝ))*D) =
      (8+32*(ps.length:ℝ))*D := by
    rw [← Finset.sum_mul]
    congr 1
    simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,hsum]
    simp [ne_of_gt hz]
    ; ring
  rw [hsumcoef] at hsumc
  have hD : 0 ≤ D := restrictedEnergy_nonneg _ _ _ _ _ (by
    intro ST _
    exact le_min (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
      (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le))
  have hlen : (ps.length:ℝ) ≤ gs.length := by
    have hh := hperm.length_eq
    simp only [List.length_cons] at hh
    exact_mod_cast (show ps.length ≤ gs.length by omega)
  exact (hmean.trans hsumc).trans (mul_le_mul_of_nonneg_right (by linarith) hD)

end DefectMeans

section Observable
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance52 : Fintype Γ] [DecidableEq Γ]

noncomputable def chainStates (gs : List (Γ × Γ)) : Finset (Set Γ) :=
  Finset.univ.filter (ChainState gs)
noncomputable def defectTypes (gs : List (Γ × Γ)) : Finset ((Γ × Γ) × (Γ × Γ)) :=
  gs.toFinset.offDiag
noncomputable def chainWeight (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (S : Set Γ) : ℝ :=
  chainMultiplier gs w S * f S
noncomputable def chainTotal (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) : ℝ :=
  ∑ S ∈ chainStates gs, chainWeight gs w f S
noncomputable def plainMean (gs : List (Γ × Γ)) (f H : Set Γ → ℝ) : ℝ :=
  slotTotal gs (fun S => f S*H S) ∅/slotTotal gs f ∅
noncomputable def defectMean (gs : List (Γ × Γ)) (f H : Set Γ → ℝ) (p r : Γ × Γ) : ℝ :=
  slotDefect gs (fun S => f S*H S) ∅ p r/slotDefect gs f ∅ p r
noncomputable def observableProjection (gs : List (Γ × Γ)) (f H : Set Γ → ℝ) (S : Set Γ) : ℝ :=
  if h : ∃ p r, DefectState gs p r S then defectMean gs f H h.choose h.choose_spec.choose else H S

lemma observableProjection_plain (gs : List (Γ × Γ)) (f H : Set Γ → ℝ) (S : Set Γ)
    (h : PlainState gs S) : observableProjection gs f H S = H S := by
  unfold observableProjection
  rw [dif_neg]
  rintro ⟨p,r,hpr⟩
  exact hpr.not_plain h
lemma observableProjection_defect (gs : List (Γ × Γ)) (f H : Set Γ → ℝ) (S : Set Γ)
    {p r : Γ × Γ} (h : DefectState gs p r S) : observableProjection gs f H S = defectMean gs f H p r := by
  have he : ∃ p r, DefectState gs p r S := ⟨p,r,h⟩
  unfold observableProjection
  rw [dif_pos he]
  have hh := he.choose_spec.choose_spec.unique h
  exact congrArg₂ (defectMean gs f H) hh.1 hh.2

omit sectionInstance52 in
lemma mem_defectTypes [Fintype Γ] (gs : List (Γ × Γ)) (pr : (Γ × Γ) × (Γ × Γ)) :
    pr ∈ defectTypes gs ↔ pr.1 ∈ gs ∧ pr.2 ∈ gs ∧ pr.1 ≠ pr.2 := by
  simp [defectTypes,Finset.mem_offDiag]

lemma chain_sum_decomposition (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (g : Set Γ → ℝ) :
    (∑ S ∈ chainStates gs, chainMultiplier gs w S*g S) =
      (∑ S ∈ Finset.univ.filter (PlainState gs),g S) +
      ∑ pr ∈ defectTypes gs, w pr.1 pr.2 *
        ∑ S ∈ Finset.univ.filter (DefectState gs pr.1 pr.2),g S := by
  simp only [chainStates,Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hp : PlainState gs S
  · have hd : ∀ p r, ¬ DefectState gs p r S := fun p r hh => hh.not_plain hp
    simp [hp,ChainState,chainMultiplier_plain gs w S hp,hd]
  · by_cases hd : ∃ p r, DefectState gs p r S
    · obtain ⟨p,r,hpr⟩ := hd
      have hmem : (p,r) ∈ defectTypes gs := (mem_defectTypes gs _).mpr ⟨hpr.1,hpr.2.1,hpr.2.2.1⟩
      have hu : ∀ pr ∈ defectTypes gs, pr ≠ (p,r) → ¬ DefectState gs pr.1 pr.2 S := by
        intro pr _ hn hh
        have he := hh.unique hpr
        exact hn (Prod.ext he.1 he.2)
      rw [if_pos (show ChainState gs S from Or.inr ⟨p,r,hpr⟩),if_neg hp,zero_add,
        Finset.sum_eq_single (p,r)]
      · simp [hpr,chainMultiplier_defect gs w S hpr]
      · intro pr hm hn
        simp [hu pr hm hn]
      · exact fun hn => False.elim (hn hmem)
    · have hd' : ∀ p r, ¬ DefectState gs p r S := fun p r hh => hd ⟨p,r,hh⟩
      simp [ChainState,hp,hd']

lemma chainTotal_eq (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) :
    chainTotal gs w f = slotTotal gs f ∅ +
      ∑ pr ∈ defectTypes gs, w pr.1 pr.2*slotDefect gs f ∅ pr.1 pr.2 := by
  unfold chainTotal chainWeight
  rw [chain_sum_decomposition,← slotTotal_eq_plain_sum gs hgs hcover f]
  congr 1
  apply Finset.sum_congr rfl
  intro pr hm
  obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hm
  rw [slotDefect_eq_defect_sum gs hgs hcover f pr.1 pr.2 hp hr hpr]

lemma chainTotal_ge_plain (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hf : ∀ S, 0 < f S) (hw : ∀ p r, 0 < w p r) :
    slotTotal gs f ∅ ≤ chainTotal gs w f := by
  rw [chainTotal_eq gs hgs hcover w f]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro pr hm
  obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hm
  exact mul_nonneg (hw _ _).le (slotDefect_pos gs f hf ∅ hgs pr.1 pr.2 hp hr hpr).le

lemma chainTotal_pos (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hf : ∀ S, 0 < f S) (hw : ∀ p r, 0 < w p r) :
    0 < chainTotal gs w f :=
  (slotTotal_pos gs f hf ∅ hgs).trans_le (chainTotal_ge_plain gs hgs hcover w f hf hw)

omit sectionInstance52 in
lemma defectTypes_card_le [Fintype Γ] (gs : List (Γ × Γ)) :
    (defectTypes gs).card ≤ gs.length*gs.length := by
  calc
    _ ≤ gs.toFinset.card*gs.toFinset.card := by simp [defectTypes,Finset.offDiag_card]
    _ ≤ _ := Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)

lemma chainTotal_le (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hf : ∀ S, 0 < f S)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r) :
    chainTotal gs w f ≤ 5*(gs.length:ℝ)^2*slotTotal gs f ∅ := by
  rw [chainTotal_eq gs hgs hcover w f]
  have hz := slotTotal_pos gs f hf ∅ hgs
  have hc : (∑ pr ∈ defectTypes gs, w pr.1 pr.2*slotDefect gs f ∅ pr.1 pr.2) ≤
      (defectTypes gs).card*(4*slotTotal gs f ∅) := by
    calc
      _ ≤ ∑ _pr ∈ defectTypes gs, 4*slotTotal gs f ∅ := by
        apply Finset.sum_le_sum
        intro pr hm
        obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hm
        exact (le_div_iff₀ (slotDefect_pos gs f hf ∅ hgs pr.1 pr.2 hp hr hpr)).mp
          (hupper pr.1 hp pr.2 hr hpr)
      _ = _ := by simp
  have hcard : ((defectTypes gs).card:ℝ) ≤ (gs.length:ℝ)^2 := by
    exact_mod_cast (show (defectTypes gs).card ≤ gs.length^2 by simpa [pow_two] using defectTypes_card_le gs)
  have hn : 1 ≤ (gs.length:ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hn2 : 1 ≤ (gs.length:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4*slotTotal gs f ∅ by positivity)]

lemma finite_center_sum {X : Type*} (s : Finset X) (w H : X → ℝ) (a : ℝ) :
    (∑ x ∈ s, w x*(H x-a)^2) = (∑ x ∈ s, w x*(H x)^2) -
      2*a*(∑ x ∈ s,w x*H x)+a^2*(∑ x ∈ s,w x) := by
  have he (x : X) : w x*(H x-a)^2 = w x*(H x)^2 - 2*a*(w x*H x)+a^2*w x := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]

lemma finite_center_at_mean {X : Type*} (s : Finset X) (w H : X → ℝ)
    (hz : (∑ x ∈ s,w x) ≠ 0) :
    (∑ x ∈ s, w x*(H x-(∑ y ∈ s,w y*H y)/(∑ y ∈ s,w y))^2) =
      (∑ x ∈ s,w x*(H x)^2) - (∑ x ∈ s,w x*H x)^2/(∑ x ∈ s,w x) := by
  rw [finite_center_sum]
  field_simp
  ; ring

lemma finite_center_min {X : Type*} (s : Finset X) (w H : X → ℝ) (a : ℝ)
    (hz : 0 < ∑ x ∈ s,w x) :
    (∑ x ∈ s, w x*(H x-(∑ y ∈ s,w y*H y)/(∑ y ∈ s,w y))^2) ≤
      ∑ x ∈ s,w x*(H x-a)^2 := by
  rw [finite_center_at_mean s w H (ne_of_gt hz),finite_center_sum]
  have hsq : 0 ≤ ((∑ x ∈ s,w x*H x)-a*(∑ x ∈ s,w x))^2 := sq_nonneg _
  apply (mul_le_mul_iff_left₀ hz).mp
  field_simp
  nlinarith

lemma plain_center_eq_variance (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S) :
    (∑ S ∈ Finset.univ.filter (PlainState gs), f S*(H S-plainMean gs f H)^2) =
      slotVariance gs f H ∅ := by
  have hz := slotTotal_pos gs f hf ∅ hgs
  rw [slotTotal_eq_plain_sum gs hgs hcover] at hz
  unfold plainMean
  rw [slotTotal_eq_plain_sum gs hgs hcover,slotTotal_eq_plain_sum gs hgs hcover,
    finite_center_at_mean _ _ _ (ne_of_gt hz),slotVariance_eq_plain_variance gs hgs hcover]

lemma projection_center_decomposition (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S) :
    (∑ S ∈ chainStates gs, chainWeight gs w f S*
      (observableProjection gs f H S-plainMean gs f H)^2) = slotVariance gs f H ∅ +
      ∑ pr ∈ defectTypes gs, w pr.1 pr.2*slotDefect gs f ∅ pr.1 pr.2*
        (defectMean gs f H pr.1 pr.2-plainMean gs f H)^2 := by
  simp only [chainWeight,mul_assoc]
  rw [chain_sum_decomposition]
  congr 1
  · rw [← plain_center_eq_variance gs hgs hcover f H hf]
    apply Finset.sum_congr rfl
    intro S hS
    rw [observableProjection_plain gs f H S (Finset.mem_filter.mp hS).2]
  · apply Finset.sum_congr rfl
    intro pr hm
    obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hm
    rw [slotDefect_eq_defect_sum gs hgs hcover f pr.1 pr.2 hp hr hpr,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    rw [observableProjection_defect gs f H S (Finset.mem_filter.mp hS).2]

noncomputable def chainMean (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f H : Set Γ → ℝ) : ℝ :=
  (∑ S ∈ chainStates gs,chainWeight gs w f S*H S)/chainTotal gs w f
noncomputable def chainVariance (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f H : Set Γ → ℝ) : ℝ :=
  (∑ S ∈ chainStates gs,chainWeight gs w f S*(H S-chainMean gs w f H)^2)/chainTotal gs w f
noncomputable def chainDirichlet (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f H : Set Γ → ℝ) : ℝ :=
  restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅/
    (2*(gs.length:ℝ)^2*chainTotal gs w f)

lemma projection_center_bound (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (hw : ∀ p r, 0 < w p r) (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S)
    (hsig : HasSlotSignature f)
    (hlower : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r) :
    (∑ S ∈ chainStates gs, chainWeight gs w f S*
      (observableProjection gs f H S-plainMean gs f H)^2) ≤
      ((gs.length:ℝ)*(1+8*(gs.length:ℝ))+4*((defectTypes gs).card:ℝ)*(8+32*(gs.length:ℝ)))*
        restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ := by
  rw [projection_center_decomposition gs hgs hcover w f H hf]
  have hp := transversal_variance_bound gs f H w hf hsig hgs hw hlower
  let D := restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅
  have hd : ∀ pr ∈ defectTypes gs,
      w pr.1 pr.2*slotDefect gs f ∅ pr.1 pr.2*(defectMean gs f H pr.1 pr.2-plainMean gs f H)^2 ≤
        4*(8+32*(gs.length:ℝ))*D := by
    intro pr hm
    obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hm
    have hu := (le_div_iff₀ (slotDefect_pos gs f hf ∅ hgs pr.1 pr.2 hp hr hpr)).mp
      (hupper pr.1 hp pr.2 hr hpr)
    have ht := defect_mean_bound gs pr.1 pr.2 hgs hp hr hpr f H hf hsig w hw hlower
    change slotTotal gs f ∅*(defectMean gs f H pr.1 pr.2-plainMean gs f H)^2 ≤ _ at ht
    have hh := mul_le_mul_of_nonneg_right hu
      (sq_nonneg (defectMean gs f H pr.1 pr.2-plainMean gs f H))
    dsimp only [D]
    linarith
  have hs := Finset.sum_le_sum (fun pr hpr => hd pr hpr)
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  dsimp only [D] at hs
  nlinarith

theorem observable_poincare (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (hw : ∀ p r, 0 < w p r) (f H : Set Γ → ℝ) (hf : ∀ S, 0 < f S)
    (hsig : HasSlotSignature f)
    (hlower : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r) :
    chainVariance gs w f (observableProjection gs f H) ≤
      2000*(gs.length:ℝ)^6*chainDirichlet gs w f H := by
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw
  have hm := finite_center_min (chainStates gs) (chainWeight gs w f)
    (observableProjection gs f H) (plainMean gs f H) hΛ
  have hb := projection_center_bound gs hgs hcover w hw f H hf hsig hlower hupper
  let n : ℝ := gs.length
  let D := restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅
  have hD : 0 ≤ D := restrictedEnergy_nonneg _ _ _ _ _ (by
    intro ST _
    exact le_min (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le)
      (mul_nonneg (chainMultiplier_pos gs w hw _).le (hf _).le))
  have hn : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast List.length_pos_iff.mpr hne
  have hn0 : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hcard : ((defectTypes gs).card:ℝ) ≤ n^2 := by
    dsimp only [n]
    exact_mod_cast (show (defectTypes gs).card ≤ gs.length^2 by simpa [pow_two] using defectTypes_card_le gs)
  have hc : n*(1+8*n)+4*((defectTypes gs).card:ℝ)*(8+32*n) ≤ 1000*n^4 := by
    have hn2 : n ≤ n^2 := by nlinarith
    have hn3 : n^2 ≤ n^3 := by nlinarith [mul_le_mul_of_nonneg_left hn2 hn0.le]
    have hn4 : n^3 ≤ n^4 := by nlinarith [mul_le_mul_of_nonneg_left hn3 hn0.le]
    have hh := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 4*(8+32*n) by positivity)
    nlinarith
  have hbound := (hm.trans hb).trans (mul_le_mul_of_nonneg_right hc hD)
  change chainVariance gs w f (observableProjection gs f H) ≤ 2000*n^6*(D/(2*n^2*chainTotal gs w f))
  unfold chainVariance chainMean
  apply (div_le_iff₀ hΛ).mpr
  have he : 2000*n^6*(D/(2*n^2*chainTotal gs w f))*chainTotal gs w f = 1000*n^4*D := by
    field_simp
    ; ring
  rw [he]
  exact hbound

end Observable

section ChainGeometry
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance54 : Fintype Γ] [sectionInstance55 : DecidableEq Γ]

lemma pairSupport_ncard (ps : List (Γ × Γ)) (A : Set Γ) (hps : SlotsFresh ps A) :
    (A ∪ pairSupport ps).ncard = A.ncard+2*ps.length := by
  induction ps generalizing A with
  | nil => simp
  | cons p ps ih =>
    have he : A ∪ pairSupport (p::ps) = (insert p.1 (insert p.2 A)) ∪ pairSupport ps := by
      rw [pairSupport_cons]
      ext x
      simp only [Set.mem_union,Set.mem_insert_iff]
      tauto
    rw [he,ih _ hps.2.2.2,Set.ncard_insert_of_notMem (by
      simpa only [Set.mem_insert_iff,not_or] using And.intro hps.1 hps.2.1),
      Set.ncard_insert_of_notMem hps.2.2.1,List.length_cons]
    omega

lemma slots_ground_card (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) : Fintype.card Γ = 2*gs.length := by
  have h := pairSupport_ncard gs ∅ hgs
  simpa [hcover,Set.ncard_univ,Nat.card_eq_fintype_card] using h

lemma choiceVertices_ncard (ps : List (Γ × Γ)) (A S : Set Γ) (hps : SlotsFresh ps A)
    (hS : S ∈ choiceVertices ps A) : S.ncard = A.ncard+ps.length := by
  induction ps generalizing A with
  | nil =>
    simp only [choiceVertices,Finset.mem_singleton] at hS
    subst S
    simp
  | cons p ps ih =>
    rw [choiceVertices,Finset.mem_union] at hS
    rcases hS with hS | hS
    · have ht : SlotsFresh ps (insert p.1 A) := hps.2.2.2.mono (by
        intro x hx
        simp only [Set.mem_insert_iff] at hx ⊢
        tauto)
      rw [ih _ ht hS,Set.ncard_insert_of_notMem hps.2.1,List.length_cons]
      omega
    · have ht : SlotsFresh ps (insert p.2 A) := hps.2.2.2.mono (Set.subset_insert _ _)
      rw [ih _ ht hS,Set.ncard_insert_of_notMem hps.2.2.1,List.length_cons]
      omega

lemma PlainState.ncard {gs : List (Γ × Γ)} (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) {S : Set Γ} (hS : PlainState gs S) : S.ncard = gs.length := by
  have hm : S ∈ choiceVertices gs ∅ := by rw [choiceVertices_plain gs hgs hcover]; simp [hS]
  simpa using choiceVertices_ncard gs ∅ S hgs hm

lemma DefectState.ncard {gs : List (Γ × Γ)} (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) {p r : Γ × Γ} {S : Set Γ} (hS : DefectState gs p r S) :
    S.ncard = gs.length := by
  let ps := (gs.erase p).erase r
  have hperm : gs.Perm (p::r::ps) := slots_perm_two hS.1 hS.2.1 hS.2.2.1
  have hs := (SlotsFresh.perm hperm ∅).mp hgs
  have ht : SlotsFresh ps {r.1,r.2} := hs.2.2.2.2.2.2.mono (by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_empty_iff_false,or_false] at hx ⊢
    tauto)
  have hm : S ∈ choiceVertices ps {r.1,r.2} := by
    rw [choiceVertices_defect gs hgs hcover p r hS.1 hS.2.1 hS.2.2.1]
    simp [hS]
  have hc := choiceVertices_ncard ps {r.1,r.2} S ht hm
  have hpair : ({r.1,r.2} : Set Γ).ncard = 2 := Set.ncard_pair hs.2.2.2.1
  rw [hpair] at hc
  have hl := hperm.length_eq
  simp only [List.length_cons] at hl
  omega

lemma ChainState.ncard {gs : List (Γ × Γ)} (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) {S : Set Γ} (hS : ChainState gs S) : S.ncard = gs.length := by
  rcases hS with hS | ⟨p,r,hS⟩
  · exact hS.ncard hgs hcover
  · exact hS.ncard hgs hcover

omit sectionInstance54 sectionInstance55 in
lemma ExchangeAdjacent.symm [Fintype Γ] [DecidableEq Γ] {S T : Set Γ} (h : ExchangeAdjacent S T) : ExchangeAdjacent T S := by
  obtain ⟨A,a,b,hab,ha,hb,hS,hT⟩ := h
  exact ⟨A,b,a,hab.symm,hb,ha,hT,hS⟩
omit sectionInstance54 sectionInstance55 in
lemma ExchangeAdjacent.ne [Fintype Γ] [DecidableEq Γ] {S T : Set Γ} (h : ExchangeAdjacent S T) : S ≠ T := by
  obtain ⟨A,a,b,hab,ha,hb,rfl,rfl⟩ := h
  intro he
  have hh : a ∈ insert b A := he ▸ Set.mem_insert a A
  exact (Set.mem_insert_iff.mp hh).elim hab ha

omit sectionInstance54 sectionInstance55 in
lemma ExchangeAdjacent.move [Fintype Γ] [DecidableEq Γ] {S T : Set Γ} (h : ExchangeAdjacent S T) :
    ∃ a ∈ S, ∃ b ∈ Sᶜ, T = insert b (S\{a}) := by
  obtain ⟨A,a,b,hab,ha,hb,rfl,rfl⟩ := h
  refine ⟨a,Set.mem_insert _ _,b,?_,?_⟩
  · simpa only [Set.mem_compl_iff,Set.mem_insert_iff,not_or] using And.intro hab.symm hb
  · congr 1
    ext x
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨Or.inr hx,fun he => ha (he ▸ hx)⟩
    · rintro ⟨hh,hn⟩
      exact hh.resolve_left hn

lemma exchange_neighbors_card (S : Set Γ) :
    (Finset.univ.filter (ExchangeAdjacent S)).card ≤ S.ncard*Sᶜ.ncard := by
  have hsub : Finset.univ.filter (ExchangeAdjacent S) ⊆
      (S.toFinset ×ˢ Sᶜ.toFinset).image (fun ab => insert ab.2 (S\{ab.1})) := by
    intro T hT
    obtain ⟨a,ha,b,hb,rfl⟩ := (Finset.mem_filter.mp hT).2.move
    exact Finset.mem_image.mpr ⟨(a,b),by simpa only [Finset.mem_product,Set.mem_toFinset] using And.intro ha hb,rfl⟩
  calc
    _ ≤ ((S.toFinset ×ˢ Sᶜ.toFinset).image (fun ab => insert ab.2 (S\{ab.1}))).card := Finset.card_le_card hsub
    _ ≤ (S.toFinset ×ˢ Sᶜ.toFinset).card := Finset.card_image_le
    _ = _ := by rw [Finset.card_product,← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card']

abbrev ChainIndex (gs : List (Γ × Γ)) := {S : Set Γ // ChainState gs S}

lemma chain_neighbors_card (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (S : ChainIndex gs) :
    (Finset.univ.filter (fun T : ChainIndex gs => ExchangeAdjacent S.val T.val)).card ≤ gs.length^2 := by
  let e : ChainIndex gs → Set Γ := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hsub : (Finset.univ.filter (fun T : ChainIndex gs => ExchangeAdjacent S.val T.val)).image e ⊆
      Finset.univ.filter (ExchangeAdjacent S.val) := by
    intro T hT
    obtain ⟨U,hU,hUT⟩ := Finset.mem_image.mp hT
    subst T
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hU).2⟩
  have hcompl : S.valᶜ.ncard = gs.length := by
    have hc := S.val.ncard_add_ncard_compl
    rw [Nat.card_eq_fintype_card,slots_ground_card gs hgs hcover,S.property.ncard hgs hcover] at hc
    omega
  calc
    _ = ((Finset.univ.filter (fun T : ChainIndex gs => ExchangeAdjacent S.val T.val)).image e).card :=
      (Finset.card_image_of_injective _ he).symm
    _ ≤ (Finset.univ.filter (ExchangeAdjacent S.val)).card := Finset.card_le_card hsub
    _ ≤ S.val.ncard*S.valᶜ.ncard := exchange_neighbors_card _
    _ = gs.length^2 := by rw [S.property.ncard hgs hcover,hcompl,pow_two]

end ChainGeometry

open scoped BigOperators Classical

structure FiniteChain (X : Type*) [Fintype X] where
  P : X → X → ℝ
  π : X → ℝ
  positive : ∀ x, 0 < π x
  normalized : ∑ x, π x = 1
  nonnegative : ∀ x y, 0 ≤ P x y
  stochastic : ∀ x, ∑ y, P x y = 1
  reversible : ∀ x y, π x*P x y = π y*P y x
  lazy : ∀ x, 1/2 ≤ P x x

namespace FiniteChain
variable {X : Type*} [sectionInstance56 : Fintype X] (C : FiniteChain X)

noncomputable def inner (f g : X → ℝ) : ℝ := ∑ x, C.π x*f x*g x
noncomputable def apply (f : X → ℝ) (x : X) : ℝ := ∑ y, C.P x y*f y
noncomputable def energy (f : X → ℝ) : ℝ := C.inner f (fun x => f x-C.apply f x)
noncomputable def iterate (k : ℕ) (f : X → ℝ) : X → ℝ := Nat.iterate C.apply k f

lemma inner_symm (f g : X → ℝ) : C.inner f g = C.inner g f := by
  unfold inner
  apply Finset.sum_congr rfl
  intro x _
  ring
lemma inner_add_right (f g h : X → ℝ) : C.inner f (fun x => g x+h x) = C.inner f g+C.inner f h := by
  simp [inner,mul_add,Finset.sum_add_distrib]
lemma inner_sub_right (f g h : X → ℝ) : C.inner f (fun x => g x-h x) = C.inner f g-C.inner f h := by
  simp [inner,mul_sub,Finset.sum_sub_distrib]
lemma inner_add_left (f g h : X → ℝ) : C.inner (fun x => f x+g x) h = C.inner f h+C.inner g h := by
  rw [inner_symm,inner_add_right,inner_symm C h f,inner_symm C h g]
lemma inner_sum_right {J : Type*} (s : Finset J) (f : X → ℝ) (g : J → X → ℝ) :
    C.inner f (fun x => ∑ j ∈ s,g j x) = ∑ j ∈ s,C.inner f (g j) := by
  simp only [inner,Finset.mul_sum]
  exact Finset.sum_comm
lemma inner_sum_left {J : Type*} (s : Finset J) (f : J → X → ℝ) (g : X → ℝ) :
    C.inner (fun x => ∑ j ∈ s,f j x) g = ∑ j ∈ s,C.inner (f j) g := by
  rw [inner_symm,inner_sum_right]
  apply Finset.sum_congr rfl
  intro j _
  exact C.inner_symm _ _
lemma inner_nonneg (f : X → ℝ) : 0 ≤ C.inner f f := by
  apply Finset.sum_nonneg
  intro x _
  nlinarith [C.positive x,sq_nonneg (f x)]
lemma apply_add (f g : X → ℝ) : C.apply (fun x => f x+g x) = fun x => C.apply f x+C.apply g x := by
  funext x
  simp [apply,mul_add,Finset.sum_add_distrib]
lemma apply_sum {J : Type*} (s : Finset J) (f : J → X → ℝ) :
    C.apply (fun x => ∑ j ∈ s,f j x) = fun x => ∑ j ∈ s,C.apply (f j) x := by
  funext x
  simp only [apply,Finset.mul_sum]
  exact Finset.sum_comm
lemma apply_const (a : ℝ) : C.apply (fun _ => a) = fun _ => a := by
  funext x
  simp [apply,← Finset.sum_mul,C.stochastic]

lemma stationary (y : X) : ∑ x, C.π x*C.P x y = C.π y := by
  simp_rw [C.reversible]
  rw [← Finset.mul_sum,C.stochastic,mul_one]
lemma apply_selfAdjoint (f g : X → ℝ) : C.inner f (C.apply g) = C.inner (C.apply f) g := by
  unfold inner apply
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  have h := C.reversible x y
  calc
    _ = (C.π x*C.P x y)*(f x*g y) := by ring
    _ = (C.π y*C.P y x)*(f x*g y) := by rw [h]
    _ = _ := by ring

lemma energy_eq (f : X → ℝ) : C.energy f =
    (∑ x, ∑ y, C.π x*C.P x y*(f x-f y)^2)/2 := by
  have h₁ : (∑ x,∑ y,C.π x*C.P x y*(f x)^2) = C.inner f f := by
    simp_rw [mul_assoc,← Finset.mul_sum,← Finset.sum_mul,C.stochastic,one_mul]
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h₂ : (∑ x,∑ y,C.π x*C.P x y*(f y)^2) = C.inner f f := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,C.stationary]
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h₃ : (∑ x,∑ y,C.π x*C.P x y*(f x*f y)) = C.inner f (C.apply f) := by
    unfold inner apply
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  have he (x y : X) : C.π x*C.P x y*(f x-f y)^2 =
      C.π x*C.P x y*(f x)^2+C.π x*C.P x y*(f y)^2-2*(C.π x*C.P x y*(f x*f y)) := by ring
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [h₁,h₂,h₃,energy,inner_sub_right]
  ring

lemma energy_nonneg (f : X → ℝ) : 0 ≤ C.energy f := by
  rw [C.energy_eq]
  apply div_nonneg _ (by norm_num)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (mul_nonneg (C.positive x).le (C.nonnegative x y)) (sq_nonneg _)

lemma energy_le_inner (f : X → ℝ) : C.energy f ≤ C.inner f f := by
  classical
  have ho (x : X) : ∑ y ∈ Finset.univ.erase x,C.P x y ≤ 1/2 := by
    have h := Finset.sum_erase_add Finset.univ (fun y => C.P x y) (Finset.mem_univ x)
    rw [C.stochastic] at h
    linarith [C.lazy x]
  have hbound : (∑ x,∑ y,C.π x*C.P x y*(f x-f y)^2) ≤
      ∑ x,∑ y ∈ Finset.univ.erase x,2*(C.π x*C.P x y*(f x)^2+C.π x*C.P x y*(f y)^2) := by
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    apply Finset.sum_le_sum
    intro y _
    have h := mul_le_mul_of_nonneg_left (show (f x-f y)^2 ≤ 2*((f x)^2+(f y)^2) by nlinarith [sq_nonneg (f x+f y)])
      (mul_nonneg (C.positive x).le (C.nonnegative x y))
    nlinarith
  have hs (x : X) : (∑ y ∈ Finset.univ.erase x,C.π x*C.P x y*(f x)^2) ≤ (C.π x*(f x)^2)/2 := by
    calc
      _ = (C.π x*(f x)^2)*(∑ y ∈ Finset.univ.erase x,C.P x y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (ho x) (mul_nonneg (C.positive x).le (sq_nonneg (f x)))]
  have hswap : (∑ x,∑ y ∈ Finset.univ.erase x,C.π x*C.P x y*(f y)^2) =
      ∑ x,∑ y ∈ Finset.univ.erase x,C.π x*C.P x y*(f x)^2 := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [C.reversible]
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hs x)
  have heq : (∑ x,C.π x*(f x)^2/2) = C.inner f f/2 := by
    rw [← Finset.sum_div]
    congr 1
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [heq] at hsum
  simp_rw [← Finset.mul_sum,Finset.sum_add_distrib] at hbound
  rw [hswap] at hbound
  rw [C.energy_eq]
  linarith

lemma apply_positive (f : X → ℝ) : 0 ≤ C.inner f (C.apply f) := by
  have h := C.energy_le_inner f
  rw [energy,inner_sub_right] at h
  linarith

@[simp] lemma iterate_zero (f : X → ℝ) : C.iterate 0 f = f := rfl
lemma iterate_succ (k : ℕ) (f : X → ℝ) : C.iterate (k+1) f = C.apply (C.iterate k f) := by
  exact Function.iterate_succ_apply' C.apply k f
lemma iterate_add (k l : ℕ) (f : X → ℝ) : C.iterate (k+l) f = C.iterate k (C.iterate l f) := by
  exact Function.iterate_add_apply C.apply k l f
lemma iterate_selfAdjoint (k : ℕ) (f g : X → ℝ) : C.inner f (C.iterate k g) = C.inner (C.iterate k f) g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [C.iterate_succ,C.apply_selfAdjoint,ih]
    change C.inner (C.iterate k (C.iterate 1 f)) g = _
    rw [← C.iterate_add]

lemma covariance_nonneg (k : ℕ) (f : X → ℝ) : 0 ≤ C.inner f (C.iterate k f) := by
  have hk : k = k/2+k/2 ∨ k = k/2+(k/2+1) := by
    have := Nat.mod_add_div k 2
    have := Nat.mod_lt k (by decide : 0 < 2)
    omega
  rcases hk with hk | hk
  · nth_rw 1 [hk]
    rw [C.iterate_add,C.iterate_selfAdjoint]
    exact C.inner_nonneg _
  · nth_rw 1 [hk]
    rw [C.iterate_add,C.iterate_selfAdjoint,C.iterate_succ]
    exact C.apply_positive _

noncomputable def partialResolvent (N : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  ∑ k ∈ Finset.range N,C.iterate k f x
lemma partialResolvent_zero (f : X → ℝ) : C.partialResolvent 0 f = fun _ => 0 := by
  funext x
  simp [partialResolvent]
lemma partialResolvent_succ (N : ℕ) (f : X → ℝ) :
    C.partialResolvent (N+1) f = fun x => C.partialResolvent N f x+C.iterate N f x := by
  funext x
  exact Finset.sum_range_succ _ _

lemma partialResolvent_residual (N : ℕ) (f : X → ℝ) :
    (fun x => C.partialResolvent N f x-C.apply (C.partialResolvent N f) x) =
      fun x => f x-C.iterate N f x := by
  induction N with
  | zero => rw [C.partialResolvent_zero,C.apply_const]; simp
  | succ N ih =>
    rw [C.partialResolvent_succ,C.apply_add,C.iterate_succ]
    funext x
    have hh := congrFun ih x
    dsimp only at hh ⊢
    linarith

lemma partialResolvent_inner (N : ℕ) (f : X → ℝ) :
    C.inner f (C.partialResolvent N f) = ∑ k ∈ Finset.range N,C.inner f (C.iterate k f) := by
  exact C.inner_sum_right _ _ _

lemma partialResolvent_energy_le (N : ℕ) (f : X → ℝ) :
    C.energy (C.partialResolvent N f) ≤ C.inner f (C.partialResolvent N f) := by
  rw [energy,C.partialResolvent_residual,C.inner_sub_right,C.inner_symm (C.partialResolvent N f) f]
  have hh : 0 ≤ C.inner (C.partialResolvent N f) (C.iterate N f) := by
    change 0 ≤ C.inner (fun x => ∑ k ∈ Finset.range N,C.iterate k f x) (C.iterate N f)
    rw [C.inner_sum_left]
    apply Finset.sum_nonneg
    intro k _
    rw [← C.iterate_selfAdjoint,← C.iterate_add]
    exact C.covariance_nonneg _ f
  linarith

theorem covariance_sum_bound (g : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ H, (C.inner g H)^2 ≤ K*C.inner g g*C.energy H) (N : ℕ) :
    (∑ k ∈ Finset.range N,C.inner g (C.iterate k g)) ≤ K*C.inner g g := by
  rw [← C.partialResolvent_inner]
  have h := hdual (C.partialResolvent N g)
  have he := C.partialResolvent_energy_le N g
  have hnon : 0 ≤ K*C.inner g g := mul_nonneg hK (C.inner_nonneg g)
  have hb := mul_le_mul_of_nonneg_left he hnon
  nlinarith

noncomputable def pathExpectation : ℕ → X → (List X → ℝ) → ℝ
  | 0,x,F => F [x]
  | N+1,x,F => ∑ y,C.P x y*pathExpectation N y (fun l => F (x::l))

lemma pathExpectation_nonneg (N : ℕ) (x : X) (F : List X → ℝ) (hF : ∀ l,0 ≤ F l) :
    0 ≤ C.pathExpectation N x F := by
  induction N generalizing x F with
  | zero => exact hF _
  | succ N ih =>
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (C.nonnegative x y) (ih y _ (fun l => hF _))
lemma pathExpectation_add (N : ℕ) (x : X) (F G : List X → ℝ) :
    C.pathExpectation N x (fun l => F l+G l) = C.pathExpectation N x F+C.pathExpectation N x G := by
  induction N generalizing x F G with
  | zero => rfl
  | succ N ih => simp [pathExpectation,ih,mul_add,Finset.sum_add_distrib]
lemma pathExpectation_mul (N : ℕ) (x : X) (a : ℝ) (F : List X → ℝ) :
    C.pathExpectation N x (fun l => a*F l) = a*C.pathExpectation N x F := by
  induction N generalizing x F with
  | zero => rfl
  | succ N ih => simp [pathExpectation,ih,Finset.mul_sum,mul_left_comm]
lemma pathExpectation_const (N : ℕ) (x : X) (a : ℝ) : C.pathExpectation N x (fun _ => a) = a := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => simp [pathExpectation,ih,← Finset.sum_mul,C.stochastic]
lemma pathExpectation_congr (N : ℕ) (x : X) (F G : List X → ℝ) (hFG : ∀ l,F l=G l) :
    C.pathExpectation N x F = C.pathExpectation N x G := by
  congr 1
  funext l
  exact hFG l

noncomputable def pathSum (g : X → ℝ) (l : List X) : ℝ := (l.map g).sum
noncomputable def squareMoment (g : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  if N=0 then 0 else C.pathExpectation (N-1) x (fun l => (pathSum g l)^2)

omit sectionInstance56 in
lemma pathSum_cons [Fintype X] (g : X → ℝ) (x : X) (l : List X) : pathSum g (x::l) = g x+pathSum g l := rfl
lemma pathExpectation_sum (g : X → ℝ) (N : ℕ) (x : X) :
    C.pathExpectation N x (pathSum g) = C.partialResolvent (N+1) g x := by
  induction N generalizing x with
  | zero => simp [pathExpectation,pathSum,partialResolvent]
  | succ N ih =>
    have hc (y : X) : C.pathExpectation N y (fun l => pathSum g (x::l)) =
        g x+C.partialResolvent (N+1) g y := by
      simp only [pathSum_cons]
      rw [C.pathExpectation_add,C.pathExpectation_const,ih]
    simp only [pathExpectation,hc,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,C.stochastic,one_mul]
    have hh := congrFun (C.partialResolvent_residual (N+1) g) x
    change g x+C.apply (C.partialResolvent (N+1) g) x = _
    rw [C.partialResolvent_succ (N+1)]
    dsimp only at hh ⊢
    linarith

lemma squareMoment_zero (g : X → ℝ) (x : X) : C.squareMoment g 0 x = 0 := rfl
lemma squareMoment_succ (g : X → ℝ) (N : ℕ) (x : X) :
    C.squareMoment g (N+1) x = (g x)^2 +
      2*g x*C.apply (C.partialResolvent N g) x+C.apply (C.squareMoment g N) x := by
  cases N with
  | zero => simp [squareMoment,pathExpectation,pathSum,partialResolvent,apply]
  | succ N =>
    simp only [squareMoment,Nat.succ_ne_zero,ite_false,
      Nat.add_sub_cancel,pathExpectation]
    have he (y : X) : C.pathExpectation N y (fun l => (pathSum g (x::l))^2) =
        (g x)^2+2*g x*C.partialResolvent (N+1) g y+
          C.pathExpectation N y (fun l => (pathSum g l)^2) := by
      calc
        _ = C.pathExpectation N y (fun l => (g x)^2+2*g x*pathSum g l+(pathSum g l)^2) := by
          apply C.pathExpectation_congr
          intro l
          rw [pathSum_cons]
          ring
        _ = _ := by rw [C.pathExpectation_add,C.pathExpectation_add,C.pathExpectation_const,
          C.pathExpectation_mul,C.pathExpectation_sum]
    simp only [he,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,C.stochastic,one_mul]
    unfold apply
    congr 1
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro y _
    ring

lemma squareMoment_nonneg (g : X → ℝ) (N : ℕ) (x : X) : 0 ≤ C.squareMoment g N x := by
  unfold squareMoment
  split_ifs
  · exact le_rfl
  · exact C.pathExpectation_nonneg _ x _ (fun l => sq_nonneg _)

lemma stationary_apply (f : X → ℝ) : ∑ x,C.π x*C.apply f x = ∑ x,C.π x*f x := by
  unfold apply
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp_rw [← mul_assoc,← Finset.sum_mul,C.stationary]

lemma stationary_squareMoment_succ (g : X → ℝ) (N : ℕ) :
    (∑ x,C.π x*C.squareMoment g (N+1) x) = (∑ x,C.π x*C.squareMoment g N x)+
      C.inner g g+2*∑ k ∈ Finset.range N,C.inner g (C.iterate (k+1) g) := by
  simp_rw [C.squareMoment_succ,mul_add,Finset.sum_add_distrib]
  rw [C.stationary_apply]
  have h₁ : (∑ x,C.π x*(g x)^2) = C.inner g g := by
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h₂ : (∑ x,C.π x*(2*g x*C.apply (C.partialResolvent N g) x)) =
      2*C.inner g (C.apply (C.partialResolvent N g)) := by
    unfold inner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [h₁,h₂]
  have hh : C.apply (C.partialResolvent N g) = fun x => ∑ k ∈ Finset.range N,C.iterate (k+1) g x := by
    change C.apply (fun x => ∑ k ∈ Finset.range N,C.iterate k g x) = _
    rw [C.apply_sum]
    simp_rw [C.iterate_succ]
  rw [hh,C.inner_sum_right]
  ring

theorem stationary_squareMoment_bound (g : X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ H, (C.inner g H)^2 ≤ K*C.inner g g*C.energy H) (N : ℕ) :
    (∑ x,C.π x*C.squareMoment g N x) ≤ 2*N*K*C.inner g g := by
  induction N with
  | zero => simp [squareMoment]
  | succ N ih =>
    rw [C.stationary_squareMoment_succ]
    have hc := C.covariance_sum_bound g K hK hdual (N+1)
    have hh : (∑ k ∈ Finset.range (N+1),C.inner g (C.iterate k g)) = C.inner g g+
        ∑ k ∈ Finset.range N,C.inner g (C.iterate (k+1) g) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hh] at hc
    have hg := C.inner_nonneg g
    push_cast
    nlinarith

theorem warm_squareMoment_bound (g : X → ℝ) (K U : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hdual : ∀ H, (C.inner g H)^2 ≤ K*C.inner g g*C.energy H)
    (ν : X → ℝ) (hwarm : ∀ x,ν x ≤ U*C.π x) (N : ℕ) (hN : 0 < N) :
    (∑ x,ν x*C.squareMoment g N x)/(N:ℝ)^2 ≤ 2*U*K*C.inner g g/N := by
  have hs : (∑ x,ν x*C.squareMoment g N x) ≤ U*∑ x,C.π x*C.squareMoment g N x := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hwarm x) (C.squareMoment_nonneg g N x)
  have hb := mul_le_mul_of_nonneg_left (C.stationary_squareMoment_bound g K hK hdual N) hU
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  have he : 2*U*K*C.inner g g/(N:ℝ)*(N:ℝ)^2 = U*(2*(N:ℝ)*K*C.inner g g) := by
    field_simp

  rw [he]
  exact hs.trans hb

variable [DecidableEq X]

noncomputable def ofMoves (π : X → ℝ) (m : X → X → ℝ)
    (hπ : ∀ x,0 < π x) (hπsum : ∑ x,π x = 1)
    (hm : ∀ x y,0 ≤ m x y) (hrow : ∀ x,∑ y,m x y ≤ 1/2)
    (hrev : ∀ x y,π x*m x y = π y*m y x) : FiniteChain X where
  P x y := m x y+if x=y then 1-∑ z,m x z else 0
  π := π
  positive := hπ
  normalized := hπsum
  nonnegative x y := by
    split_ifs
    · linarith [hm x y,hrow x]
    · simpa using hm x y
  stochastic x := by simp [Finset.sum_add_distrib]
  reversible x y := by
    by_cases h : x=y
    · subst y; rfl
    · simp [h,Ne.symm h,hrev]
  lazy x := by simp only [ite_true]; linarith [hm x x,hrow x]

lemma ofMoves_energy (π : X → ℝ) (m : X → X → ℝ)
    (hπ : ∀ x,0 < π x) (hπsum : ∑ x,π x = 1)
    (hm : ∀ x y,0 ≤ m x y) (hrow : ∀ x,∑ y,m x y ≤ 1/2)
    (hrev : ∀ x y,π x*m x y = π y*m y x) (f : X → ℝ) :
    (ofMoves π m hπ hπsum hm hrow hrev).energy f =
      (∑ x,∑ y,π x*m x y*(f x-f y)^2)/2 := by
  rw [energy_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change π x*(m x y+if x=y then _ else _)*(f x-f y)^2 = _
  by_cases h : x=y
  · subst y; simp
  · simp [h]

end FiniteChain
section Metropolis
open scoped BigOperators Classical
variable {Γ : Type*} [Fintype Γ] [sectionInstance59 : DecidableEq Γ]

lemma chainWeight_pos (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) (S : Set Γ) :
    0 < chainWeight gs w f S := mul_pos (chainMultiplier_pos gs w hw S) (hf S)

omit sectionInstance59 in
lemma chain_sum_subtype [DecidableEq Γ] (gs : List (Γ × Γ)) (g : Set Γ → ℝ) :
    (∑ S ∈ chainStates gs,g S) = ∑ S : ChainIndex gs,g S.val := by
  exact Finset.sum_subtype _ (by intro S; simp [chainStates]) g

noncomputable def metropolisMove (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (S T : ChainIndex gs) : ℝ :=
  if ExchangeAdjacent S.val T.val then
    min (chainWeight gs w f S.val) (chainWeight gs w f T.val)/
      (2*(gs.length:ℝ)^2*chainWeight gs w f S.val) else 0

lemma metropolisMove_nonneg (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ)
    (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) (S T : ChainIndex gs) :
    0 ≤ metropolisMove gs w f S T := by
  have hS := chainWeight_pos gs w f hw hf S.val
  unfold metropolisMove
  split_ifs
  · exact div_nonneg (le_min (chainWeight_pos gs w f hw hf _).le (chainWeight_pos gs w f hw hf _).le)
      (by positivity)
  · rfl

lemma metropolisMove_row (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) (S : ChainIndex gs) :
    ∑ T,metropolisMove gs w f S T ≤ 1/2 := by
  have hS := chainWeight_pos gs w f hw hf S.val
  have hn : (0:ℝ) < gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hinc (T : ChainIndex gs) : metropolisMove gs w f S T ≤
      if ExchangeAdjacent S.val T.val then 1/(2*(gs.length:ℝ)^2) else 0 := by
    unfold metropolisMove
    split_ifs
    · apply (div_le_iff₀ (by positivity : 0 < 2*(gs.length:ℝ)^2*chainWeight gs w f S.val)).mpr
      have he : 1/(2*(gs.length:ℝ)^2)*(2*(gs.length:ℝ)^2*chainWeight gs w f S.val) = chainWeight gs w f S.val := by
        field_simp
      rw [he]
      exact min_le_left _ _
    · rfl
  have hs := Finset.sum_le_sum (fun T (_ : T ∈ Finset.univ) => hinc T)
  have hc : ((Finset.univ.filter (fun T : ChainIndex gs => ExchangeAdjacent S.val T.val)).card:ℝ) ≤ (gs.length:ℝ)^2 := by
    exact_mod_cast chain_neighbors_card gs hgs hcover S
  have he : (gs.length:ℝ)^2*(1/(2*(gs.length:ℝ)^2)) = 1/2 := by field_simp
  calc
    _ ≤ _ := hs
    _ = ((Finset.univ.filter (fun T : ChainIndex gs => ExchangeAdjacent S.val T.val)).card:ℝ)*(1/(2*(gs.length:ℝ)^2)) := by
      rw [← Finset.sum_filter]; simp
    _ ≤ (gs.length:ℝ)^2*(1/(2*(gs.length:ℝ)^2)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := he

lemma metropolisMove_balanced (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) (S T : ChainIndex gs) :
    (chainWeight gs w f S.val/chainTotal gs w f)*metropolisMove gs w f S T =
    (chainWeight gs w f T.val/chainTotal gs w f)*metropolisMove gs w f T S := by
  have hs := (chainWeight_pos gs w f hw hf S.val).ne'
  have ht := (chainWeight_pos gs w f hw hf T.val).ne'
  by_cases h : ExchangeAdjacent S.val T.val
  · simp only [metropolisMove,if_pos h,if_pos h.symm]
    rw [min_comm (chainWeight gs w f T.val)]
    field_simp
  · have hh : ¬ ExchangeAdjacent T.val S.val := fun hh => h hh.symm
    simp [metropolisMove,h,hh]

noncomputable def metropolisChain (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) : FiniteChain (ChainIndex gs) :=
  FiniteChain.ofMoves (fun S => chainWeight gs w f S.val/chainTotal gs w f) (metropolisMove gs w f)
    (fun S => div_pos (chainWeight_pos gs w f hw hf S.val) (chainTotal_pos gs hgs hcover w f hf hw))
    (by rw [← Finset.sum_div,← chain_sum_subtype]; exact div_self (chainTotal_pos gs hgs hcover w f hf hw).ne')
    (metropolisMove_nonneg gs w f hw hf)
    (metropolisMove_row gs hgs hne hcover w f hw hf)
    (metropolisMove_balanced gs w f hw hf)

lemma chainEdges_sum (gs : List (Γ × Γ)) (g : (Set Γ × Set Γ) → ℝ) :
    (∑ ST ∈ chainEdges gs,g ST) =
      ∑ S : ChainIndex gs,∑ T : ChainIndex gs,
        if ExchangeAdjacent S.val T.val then g (S.val,T.val) else 0 := by
  calc
    _ = ∑ S ∈ chainStates gs,∑ T ∈ chainStates gs,
        if ExchangeAdjacent S T then g (S,T) else 0 := by
      simp only [chainEdges,chainStates,Finset.sum_filter,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs : ChainState gs S
      · simp only [hs,true_and,ite_true]
        apply Finset.sum_congr rfl
        intro T _
        by_cases ht : ChainState gs T <;> simp [ht]
      · simp [hs]
    _ = _ := by
      rw [chain_sum_subtype]
      apply Finset.sum_congr rfl
      intro S _
      exact chain_sum_subtype gs _

lemma restrictedEnergy_chain_eq (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f H : Set Γ → ℝ) :
    restrictedEnergy (chainEdges gs) (chainConductance gs w f) H ∅ ∅ =
      (∑ S : ChainIndex gs, ∑ T : ChainIndex gs,
        if ExchangeAdjacent S.val T.val then
          min (chainWeight gs w f S.val) (chainWeight gs w f T.val)*(H S.val-H T.val)^2 else 0)/2 := by
  unfold restrictedEnergy
  simp only [EdgeRespects,Respects,Set.empty_subset,Set.empty_disjoint,and_self,ite_true]
  rw [chainEdges_sum]
  rfl

theorem metropolisChain_energy (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f H : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) :
    (metropolisChain gs hgs hne hcover w f hw hf).energy (fun S => H S.val) = chainDirichlet gs w f H := by
  unfold metropolisChain
  rw [FiniteChain.ofMoves_energy]
  have he (S T : ChainIndex gs) :
      (chainWeight gs w f S.val/chainTotal gs w f)*metropolisMove gs w f S T*(H S.val-H T.val)^2 =
      (if ExchangeAdjacent S.val T.val then
        min (chainWeight gs w f S.val) (chainWeight gs w f T.val)*(H S.val-H T.val)^2 else 0)/
        (2*(gs.length:ℝ)^2*chainTotal gs w f) := by
    have hs := (chainWeight_pos gs w f hw hf S.val).ne'
    unfold metropolisMove
    split_ifs
    · field_simp
    · simp
  simp_rw [he,← Finset.sum_div]
  rw [chainDirichlet,restrictedEnergy_chain_eq]
  ring

end Metropolis

namespace FiniteChain
variable {X : Type*} [Fintype X] (C : FiniteChain X)

lemma inner_cauchy (f g : X → ℝ) : (C.inner f g)^2 ≤ C.inner f f*C.inner g g := by
  have he (f g : X → ℝ) : (∑ x,(Real.sqrt (C.π x)*f x)*(Real.sqrt (C.π x)*g x)) = C.inner f g := by
    unfold inner
    apply Finset.sum_congr rfl
    intro x _
    have hs := Real.sq_sqrt (C.positive x).le
    calc
      _ = (Real.sqrt (C.π x))^2*f x*g x := by ring
      _ = _ := by rw [hs]
  have hf (f : X → ℝ) : (∑ x,(Real.sqrt (C.π x)*f x)^2) = C.inner f f := by
    simpa only [pow_two] using he f f
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => Real.sqrt (C.π x)*f x) (fun x => Real.sqrt (C.π x)*g x)
  rwa [he,hf,hf] at h

noncomputable def mean (f : X → ℝ) : ℝ := ∑ x,C.π x*f x
noncomputable def variance (f : X → ℝ) : ℝ := C.inner (fun x => f x-C.mean f) (fun x => f x-C.mean f)

lemma centered_mean (f : X → ℝ) : C.mean (fun x => f x-C.mean f) = 0 := by
  unfold mean
  simp [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,C.normalized]

lemma inner_center_right (f g : X → ℝ) (hf : C.mean f = 0) (a : ℝ) :
    C.inner f (fun x => g x-a) = C.inner f g := by
  rw [C.inner_sub_right]
  have hz : C.inner f (fun _ => a) = 0 := by
    change (∑ x,C.π x*f x*a) = 0
    rw [← Finset.sum_mul]
    change C.mean f*a = 0
    rw [hf,zero_mul]
  rw [hz,sub_zero]

end FiniteChain
section ProjectionBridge
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance61 : Fintype Γ] [sectionInstance62 : DecidableEq Γ]

def ClassObservable (gs : List (Γ × Γ)) (G : Set Γ → ℝ) : Prop :=
  ∀ p r S T, DefectState gs p r S → DefectState gs p r T → G S = G T

lemma projection_classObservable (gs : List (Γ × Γ)) (f G : Set Γ → ℝ) :
    ClassObservable gs (observableProjection gs f G) := by
  intro p r S T hS hT
  rw [observableProjection_defect gs f G S hS,observableProjection_defect gs f G T hT]

omit sectionInstance61 sectionInstance62 in
lemma ClassObservable.sub_const [Fintype Γ] [DecidableEq Γ] {gs : List (Γ × Γ)} {G : Set Γ → ℝ}
    (hG : ClassObservable gs G) (a : ℝ) : ClassObservable gs (fun S => G S-a) := by
  intro p r S T hS hT
  dsimp only
  rw [hG p r S T hS hT]

lemma defect_pairing_projection (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (f G H : Set Γ → ℝ)
    (hf : ∀ S,0 < f S) (hG : ClassObservable gs G)
    (p r : Γ × Γ) (hp : p ∈ gs) (hr : r ∈ gs) (hpr : p ≠ r) :
    (∑ S ∈ Finset.univ.filter (DefectState gs p r), f S*G S*H S) =
    ∑ S ∈ Finset.univ.filter (DefectState gs p r), f S*G S*observableProjection gs f H S := by
  let t := Finset.univ.filter (DefectState gs p r)
  have hz := slotDefect_pos gs f hf ∅ hgs p r hp hr hpr
  rw [slotDefect_eq_defect_sum gs hgs hcover f p r hp hr hpr] at hz
  have ht : t.Nonempty := by
    by_contra h
    have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change 0 < ∑ S ∈ t,f S at hz
    rw [he,Finset.sum_empty] at hz
    exact lt_irrefl _ hz
  obtain ⟨T,hT⟩ := ht
  have hTp : DefectState gs p r T := (Finset.mem_filter.mp hT).2
  have hc (S : Set Γ) (hS : S ∈ t) : G S = G T :=
    hG p r S T (Finset.mem_filter.mp hS).2 hTp
  change (∑ S ∈ t,f S*G S*H S) = ∑ S ∈ t,f S*G S*observableProjection gs f H S
  calc
    _ = G T*(∑ S ∈ t,f S*H S) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [hc S hS]; ring
    _ = G T*((∑ S ∈ t,f S)*defectMean gs f H p r) := by
      congr 1
      unfold defectMean
      rw [slotDefect_eq_defect_sum gs hgs hcover f p r hp hr hpr,
        slotDefect_eq_defect_sum gs hgs hcover (fun S => f S*H S) p r hp hr hpr]
      change _ = (∑ S ∈ t,f S)*((∑ S ∈ t,f S*H S)/(∑ S ∈ t,f S))
      have hzt : (∑ S ∈ t,f S) ≠ 0 := hz.ne'
      field_simp [hzt]
    _ = _ := by
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      rw [hc S hS,observableProjection_defect gs f H S (Finset.mem_filter.mp hS).2]
      ring

lemma chain_pairing_projection (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G H : Set Γ → ℝ) (hf : ∀ S,0 < f S) (hG : ClassObservable gs G) :
    (∑ S ∈ chainStates gs,chainWeight gs w f S*G S*H S) =
      ∑ S ∈ chainStates gs,chainWeight gs w f S*G S*observableProjection gs f H S := by
  simp only [chainWeight,mul_assoc]
  rw [chain_sum_decomposition,chain_sum_decomposition]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    rw [observableProjection_plain gs f H S (Finset.mem_filter.mp hS).2]
  · apply Finset.sum_congr rfl
    intro pr hpr
    obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr).mp hpr
    congr 1
    simpa only [mul_assoc] using defect_pairing_projection gs hgs hcover f G H hf hG pr.1 pr.2 hp hr hpr

noncomputable def extendChainFun (gs : List (Γ × Γ)) (H : ChainIndex gs → ℝ) (S : Set Γ) : ℝ :=
  if h : ChainState gs S then H ⟨S,h⟩ else 0
omit sectionInstance61 sectionInstance62 in
lemma extendChainFun_apply [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (H : ChainIndex gs → ℝ) (S : ChainIndex gs) :
    extendChainFun gs H S.val = H S := by simp [extendChainFun,S.property]

end ProjectionBridge

section ObservableMSE
open scoped BigOperators Classical
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

lemma metropolisChain_inner (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G H : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) :
    (metropolisChain gs hgs hne hcover w f hw hf).inner (fun S => G S.val) (fun S => H S.val) =
    (∑ S ∈ chainStates gs,chainWeight gs w f S*G S*H S)/chainTotal gs w f := by
  change (∑ S : ChainIndex gs,(chainWeight gs w f S.val/chainTotal gs w f)*G S.val*H S.val) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,chain_sum_subtype]

lemma metropolisChain_mean (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) :
    (metropolisChain gs hgs hne hcover w f hw hf).mean (fun S => G S.val) = chainMean gs w f G := by
  change (∑ S : ChainIndex gs,(chainWeight gs w f S.val/chainTotal gs w f)*G S.val) = _
  simp_rw [div_mul_eq_mul_div]
  unfold chainMean
  rw [← Finset.sum_div,chain_sum_subtype]

lemma metropolisChain_variance (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S) :
    (metropolisChain gs hgs hne hcover w f hw hf).variance (fun S => G S.val) = chainVariance gs w f G := by
  rw [FiniteChain.variance,metropolisChain_mean]
  rw [metropolisChain_inner gs hgs hne hcover w f (fun S => G S-chainMean gs w f G) (fun S => G S-chainMean gs w f G) hw hf]
  unfold chainVariance
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem metropolisChain_dual (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hsig : HasSlotSignature f) (hG : ClassObservable gs G)
    (hlower : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (H : ChainIndex gs → ℝ) :
    let C := metropolisChain gs hgs hne hcover w f hw hf
    let g := fun S : ChainIndex gs => G S.val-chainMean gs w f G
    (C.inner g H)^2 ≤ (2000*(gs.length:ℝ)^6)*C.inner g g*C.energy H := by
  let C := metropolisChain gs hgs hne hcover w f hw hf
  let a := chainMean gs w f G
  let g := fun S : ChainIndex gs => G S.val-a
  let H' := extendChainFun gs H
  let QH := fun S : ChainIndex gs => observableProjection gs f H' S.val
  have hext : (fun S : ChainIndex gs => H' S.val) = H := by
    funext S
    exact extendChainFun_apply gs H S
  have hmean : C.mean g = 0 := by
    have hm := metropolisChain_mean gs hgs hne hcover w f G hw hf
    change C.mean (fun S => G S.val-a) = 0
    change C.mean (fun S : ChainIndex gs => G S.val) = a at hm
    rw [← hm]
    exact C.centered_mean _
  have hpair : C.inner g H = C.inner g QH := by
    rw [← hext]
    change C.inner (fun S => (G S.val-a)) (fun S => H' S.val) =
      C.inner (fun S => (G S.val-a)) (fun S => observableProjection gs f H' S.val)
    dsimp only [C]
    rw [metropolisChain_inner gs hgs hne hcover w f (fun S => G S-a) H' hw hf,
      metropolisChain_inner gs hgs hne hcover w f (fun S => G S-a) (observableProjection gs f H') hw hf]
    exact congrArg (fun t => t/chainTotal gs w f)
      (chain_pairing_projection gs hgs hcover w f (fun S => G S-a) H' hf (hG.sub_const a))
  have hbound : C.variance QH ≤ (2000*(gs.length:ℝ)^6)*C.energy H := by
    change (metropolisChain gs hgs hne hcover w f hw hf).variance
      (fun S => observableProjection gs f H' S.val) ≤ _
    rw [metropolisChain_variance]
    have hb := observable_poincare gs hgs hne hcover w hw f H' hf hsig hlower hupper
    rw [← metropolisChain_energy gs hgs hne hcover w f H' hw hf,hext] at hb
    exact hb
  change (C.inner g H)^2 ≤ (2000*(gs.length:ℝ)^6)*C.inner g g*C.energy H
  rw [hpair,← C.inner_center_right g QH hmean (C.mean QH)]
  calc
    _ ≤ C.inner g g*C.variance QH := C.inner_cauchy _ _
    _ ≤ C.inner g g*((2000*(gs.length:ℝ)^6)*C.energy H) :=
      mul_le_mul_of_nonneg_left hbound (C.inner_nonneg g)
    _ = _ := by ring

theorem metropolisChain_timeAverage (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hsig : HasSlotSignature f) (hG : ClassObservable gs G)
    (hlower : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (U : ℝ) (hU : 0 ≤ U) (ν : ChainIndex gs → ℝ)
    (hwarm : ∀ S,ν S ≤ U*chainWeight gs w f S.val/chainTotal gs w f)
    (N : ℕ) (hN : 0 < N) :
    let C := metropolisChain gs hgs hne hcover w f hw hf
    let g := fun S : ChainIndex gs => G S.val-chainMean gs w f G
    (∑ S,ν S*C.squareMoment g N S)/(N:ℝ)^2 ≤
      2*U*(2000*(gs.length:ℝ)^6)*chainVariance gs w f G/N := by
  let C := metropolisChain gs hgs hne hcover w f hw hf
  let g := fun S : ChainIndex gs => G S.val-chainMean gs w f G
  have hi : C.inner g g = chainVariance gs w f G := by
    rw [← metropolisChain_variance gs hgs hne hcover w f G hw hf]
    unfold FiniteChain.variance
    rw [metropolisChain_mean]
  have h := C.warm_squareMoment_bound g (2000*(gs.length:ℝ)^6) U (by positivity) hU
    (metropolisChain_dual gs hgs hne hcover w f G hw hf hsig hG hlower hupper) ν
    (by intro S; simpa only [C,metropolisChain,FiniteChain.ofMoves,mul_div_assoc] using hwarm S) N hN
  rw [hi] at h
  exact h

end ObservableMSE

structure KilledKernel (B : Type*) [Fintype B] where
  Q : B → B → ℝ
  r : ℝ
  nonnegative : ∀ x y,0 ≤ Q x y
  rnonneg : 0 ≤ r
  rlt : r < 1
  rowbound : ∀ x,∑ y,Q x y ≤ r

namespace KilledKernel
open scoped BigOperators Classical
open Filter
variable {B : Type*} [Fintype B] (Q : KilledKernel B)
noncomputable def apply (f : B → ℝ) (x : B) : ℝ := ∑ y,Q.Q x y*f y
noncomputable def iterate (k : ℕ) (f : B → ℝ) : B → ℝ := Nat.iterate Q.apply k f
@[simp] lemma iterate_zero (f : B → ℝ) : Q.iterate 0 f = f := rfl
lemma iterate_succ (k : ℕ) (f : B → ℝ) : Q.iterate (k+1) f = Q.apply (Q.iterate k f) :=
  Function.iterate_succ_apply' Q.apply k f
lemma iterate_succ' (k : ℕ) (f : B → ℝ) : Q.iterate (k+1) f = Q.iterate k (Q.apply f) :=
  Function.iterate_succ_apply Q.apply k f
lemma apply_add (f g : B → ℝ) : Q.apply (fun x => f x+g x) = fun x => Q.apply f x+Q.apply g x := by
  funext x
  simp [apply,mul_add,Finset.sum_add_distrib]
lemma apply_sub (f g : B → ℝ) : Q.apply (fun x => f x-g x) = fun x => Q.apply f x-Q.apply g x := by
  funext x
  simp [apply,mul_sub,Finset.sum_sub_distrib]
lemma apply_sum {J : Type*} (s : Finset J) (f : J → B → ℝ) :
    Q.apply (fun x => ∑ j ∈ s,f j x) = fun x => ∑ j ∈ s,Q.apply (f j) x := by
  funext x
  simp only [apply,Finset.mul_sum]
  exact Finset.sum_comm
lemma apply_mul (a : ℝ) (f : B → ℝ) : Q.apply (fun x => a*f x) = fun x => a*Q.apply f x := by
  funext x
  simp only [apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring
lemma apply_nonneg (f : B → ℝ) (hf : ∀ x,0 ≤ f x) (x : B) : 0 ≤ Q.apply f x :=
  Finset.sum_nonneg (fun y _ => mul_nonneg (Q.nonnegative x y) (hf y))
lemma iterate_nonneg (k : ℕ) (f : B → ℝ) (hf : ∀ x,0 ≤ f x) (x : B) : 0 ≤ Q.iterate k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [Q.iterate_succ]
    exact Q.apply_nonneg _ ih x

lemma apply_abs_bound (f : B → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x,|f x| ≤ M) (x : B) :
    |Q.apply f x| ≤ Q.r*M := by
  calc
    _ ≤ ∑ y,|Q.Q x y*f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y,Q.Q x y*|f y| := by simp_rw [abs_mul,abs_of_nonneg (Q.nonnegative x _) ]
    _ ≤ ∑ y,Q.Q x y*M := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hf y) (Q.nonnegative x y))
    _ = (∑ y,Q.Q x y)*M := (Finset.sum_mul _ _ _).symm
    _ ≤ Q.r*M := mul_le_mul_of_nonneg_right (Q.rowbound x) hM

lemma iterate_abs_bound (k : ℕ) (f : B → ℝ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x,|f x| ≤ M) (x : B) :
    |Q.iterate k f x| ≤ Q.r^k*M := by
  induction k generalizing x with
  | zero => simpa using hf x
  | succ k ih =>
    rw [Q.iterate_succ,pow_succ']
    simpa only [mul_assoc] using Q.apply_abs_bound (Q.iterate k f) (Q.r^k*M)
      (mul_nonneg (pow_nonneg Q.rnonneg _) hM) ih x

lemma summable_iterate (f : B → ℝ) (x : B) : Summable (fun k => Q.iterate k f x) := by
  let M := ∑ y,|f y|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun y _ => abs_nonneg _)
  have hf : ∀ y,|f y| ≤ M := fun y => Finset.single_le_sum (f := fun z => |f z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  exact (Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => Q.iterate_abs_bound k f M hM hf x)
    ((summable_geometric_of_lt_one Q.rnonneg Q.rlt).mul_right M)).of_abs

lemma iterate_tendsto_zero (f : B → ℝ) (x : B) : Tendsto (fun k => Q.iterate k f x) atTop (nhds 0) := by
  let M := ∑ y,|f y|
  have hM : 0 ≤ M := Finset.sum_nonneg (fun y _ => abs_nonneg _)
  have hf : ∀ y,|f y| ≤ M := fun y => Finset.single_le_sum (f := fun z => |f z|) (fun z _ => abs_nonneg _) (Finset.mem_univ y)
  have ht : Tendsto (fun k => Q.r^k*M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one Q.rnonneg Q.rlt).mul_const M
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (squeeze_zero (fun k => abs_nonneg _)
    (fun k => Q.iterate_abs_bound k f M hM hf x) ht)

noncomputable def green (f : B → ℝ) (x : B) : ℝ := ∑' k,Q.iterate k f x
lemma green_nonneg (f : B → ℝ) (hf : ∀ x,0 ≤ f x) (x : B) : 0 ≤ Q.green f x :=
  tsum_nonneg (fun k => Q.iterate_nonneg k f hf x)

lemma green_firstStep (f : B → ℝ) (x : B) : Q.green f x = f x+Q.apply (Q.green f) x := by
  unfold green
  rw [(Q.summable_iterate f x).tsum_eq_zero_add]
  simp only [Q.iterate_zero,Q.iterate_succ,apply]
  congr 1
  rw [Summable.tsum_finsetSum (fun y (_ : y ∈ Finset.univ) => (Q.summable_iterate f y).mul_left (Q.Q x y))]
  simp_rw [tsum_mul_left]

lemma iterate_sub (k : ℕ) (f g : B → ℝ) :
    Q.iterate k (fun x => f x-g x) = fun x => Q.iterate k f x-Q.iterate k g x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Q.iterate_succ,ih,Q.apply_sub,← Q.iterate_succ,← Q.iterate_succ]
lemma iterate_sum {J : Type*} (s : Finset J) (f : J → B → ℝ) (k : ℕ) :
    Q.iterate k (fun x => ∑ j ∈ s,f j x) = fun x => ∑ j ∈ s,Q.iterate k (f j) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Q.iterate_succ,ih,Q.apply_sum]; simp_rw [← Q.iterate_succ]
lemma iterate_mul (a : ℝ) (f : B → ℝ) (k : ℕ) :
    Q.iterate k (fun x => a*f x) = fun x => a*Q.iterate k f x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Q.iterate_succ,ih,Q.apply_mul,← Q.iterate_succ]

lemma green_sum {J : Type*} (s : Finset J) (f : J → B → ℝ) (x : B) :
    Q.green (fun x => ∑ j ∈ s,f j x) x = ∑ j ∈ s,Q.green (f j) x := by
  unfold green
  simp_rw [Q.iterate_sum]
  exact Summable.tsum_finsetSum (fun j _ => Q.summable_iterate (f j) x)
lemma green_mul (a : ℝ) (f : B → ℝ) (x : B) : Q.green (fun x => a*f x) x = a*Q.green f x := by
  unfold green
  simp_rw [Q.iterate_mul]
  exact tsum_mul_left

lemma iterate_residual_sum (f : B → ℝ) (N : ℕ) (x : B) :
    (∑ k ∈ Finset.range N,Q.iterate k (fun y => f y-Q.apply f y) x) = f x-Q.iterate N f x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Q.iterate_sub,← Q.iterate_succ']
    simp only
    ring

lemma green_residual (f : B → ℝ) (x : B) : Q.green (fun y => f y-Q.apply f y) x = f x := by
  have hs := (Q.summable_iterate (fun y => f y-Q.apply f y) x).tendsto_sum_tsum_nat
  simp_rw [Q.iterate_residual_sum] at hs
  have ht : Tendsto (fun N => f x-Q.iterate N f x) atTop (nhds (f x)) := by
    simpa using tendsto_const_nhds.sub (Q.iterate_tendsto_zero f x)
  exact tendsto_nhds_unique hs ht

end KilledKernel
namespace FiniteChain

section
open scoped BigOperators Classical
variable {X : Type*} [sectionInstance66 : Fintype X] (C : FiniteChain X) (A : X → Prop)

abbrev Inside := {x : X // A x}
abbrev Outside := {x : X // ¬ A x}

noncomputable def mergeFun (h : Inside A → ℝ) (b : Outside A → ℝ) (x : X) : ℝ :=
  if hx : A x then h ⟨x,hx⟩ else b ⟨x,hx⟩
omit sectionInstance66 in
@[simp] lemma mergeFun_inside [Fintype X] (h : Inside A → ℝ) (b : Outside A → ℝ) (x : Inside A) :
    mergeFun A h b x.val = h x := by simp [mergeFun,x.property]
omit sectionInstance66 in
@[simp] lemma mergeFun_outside [Fintype X] (h : Inside A → ℝ) (b : Outside A → ℝ) (x : Outside A) :
    mergeFun A h b x.val = b x := by simp [mergeFun,x.property]

variable (Q : KilledKernel (Outside A)) (hQ : ∀ x y : Outside A,Q.Q x y = C.P x.val y.val)

noncomputable def hitKernel (x : Outside A) (y : Inside A) : ℝ :=
  Q.green (fun z => C.P z.val y.val) x
lemma hitKernel_nonneg (x : Outside A) (y : Inside A) : 0 ≤ C.hitKernel A Q x y :=
  Q.green_nonneg _ (fun z => C.nonnegative z.val y.val) x

include hQ in
lemma exitRow (x : Outside A) : (∑ y : Inside A,C.P x.val y.val) = 1-Q.apply (fun _ => 1) x := by
  have hh := Fintype.sum_subtype_add_sum_subtype A (fun y => C.P x.val y)
  rw [C.stochastic] at hh
  have he : Q.apply (fun _ => 1) x = ∑ y : Outside A,C.P x.val y.val := by
    simp [KilledKernel.apply,hQ]
  rw [he]
  linarith

include hQ in
lemma hitKernel_row (x : Outside A) : ∑ y : Inside A,C.hitKernel A Q x y = 1 := by
  unfold hitKernel
  rw [← Q.green_sum Finset.univ]
  have he : (fun z : Outside A => ∑ y : Inside A,C.P z.val y.val) =
      fun z => 1-Q.apply (fun _ => 1) z := by
    funext z
    exact C.exitRow A Q hQ z
  rw [he,Q.green_residual]

include hQ in
lemma hitKernel_firstStep (x : Outside A) (y : Inside A) :
    C.hitKernel A Q x y = C.P x.val y.val+∑ z : Outside A,C.P x.val z.val*C.hitKernel A Q z y := by
  unfold hitKernel
  rw [Q.green_firstStep]
  simp only [KilledKernel.apply,hQ]

noncomputable def traceMatrix (x y : Inside A) : ℝ :=
  C.P x.val y.val+∑ z : Outside A,C.P x.val z.val*C.hitKernel A Q z y
noncomputable def traceApply (h : Inside A → ℝ) (x : Inside A) : ℝ :=
  ∑ y,C.traceMatrix A Q x y*h y

lemma traceMatrix_nonneg (x y : Inside A) : 0 ≤ C.traceMatrix A Q x y :=
  add_nonneg (C.nonnegative _ _) (Finset.sum_nonneg (fun z _ => mul_nonneg
    (C.nonnegative _ _) (C.hitKernel_nonneg A Q z y)))
lemma traceMatrix_lazy (x : Inside A) : 1/2 ≤ C.traceMatrix A Q x x := by
  exact (C.lazy x.val).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun z _ =>
    mul_nonneg (C.nonnegative _ _) (C.hitKernel_nonneg A Q z x))))
include hQ in
lemma traceMatrix_stochastic (x : Inside A) : ∑ y,C.traceMatrix A Q x y = 1 := by
  unfold traceMatrix
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,C.hitKernel_row A Q hQ,mul_one]
  rw [Fintype.sum_subtype_add_sum_subtype A,C.stochastic]

noncomputable def offExtension (h : Inside A → ℝ) (x : Outside A) : ℝ :=
  ∑ y : Inside A,C.hitKernel A Q x y*h y
noncomputable def harmonicExtension (h : Inside A → ℝ) : X → ℝ := mergeFun A h (C.offExtension A Q h)
@[simp] lemma harmonicExtension_inside (h : Inside A → ℝ) (x : Inside A) :
    C.harmonicExtension A Q h x.val = h x := mergeFun_inside _ _ _ _
@[simp] lemma harmonicExtension_outside (h : Inside A → ℝ) (x : Outside A) :
    C.harmonicExtension A Q h x.val = C.offExtension A Q h x := mergeFun_outside _ _ _ _

include hQ in
lemma offExtension_firstStep (h : Inside A → ℝ) (x : Outside A) :
    C.offExtension A Q h x = (∑ y : Inside A,C.P x.val y.val*h y)+
      ∑ z : Outside A,C.P x.val z.val*C.offExtension A Q h z := by
  unfold offExtension
  calc
    _ = ∑ y : Inside A,(C.P x.val y.val+∑ z : Outside A,C.P x.val z.val*C.hitKernel A Q z y)*h y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [C.hitKernel_firstStep A Q hQ]
    _ = _ := ?_
  simp only [add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [mul_assoc,← Finset.mul_sum]

include hQ in
lemma harmonicExtension_harmonic (h : Inside A → ℝ) (x : Outside A) :
    C.apply (C.harmonicExtension A Q h) x.val = C.harmonicExtension A Q h x.val := by
  unfold apply
  rw [← Fintype.sum_subtype_add_sum_subtype A]
  simp only [C.harmonicExtension_inside,C.harmonicExtension_outside]
  exact (C.offExtension_firstStep A Q hQ h x).symm

lemma apply_harmonicExtension_inside (h : Inside A → ℝ) (x : Inside A) :
    C.apply (C.harmonicExtension A Q h) x.val = C.traceApply A Q h x := by
  unfold apply
  rw [← Fintype.sum_subtype_add_sum_subtype A]
  simp only [C.harmonicExtension_inside,C.harmonicExtension_outside]
  unfold traceApply traceMatrix offExtension
  simp_rw [add_mul,Finset.sum_mul,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

include hQ in
lemma harmonic_inner_residual (h g : Inside A → ℝ) :
    C.inner (C.harmonicExtension A Q h)
      (fun x => C.harmonicExtension A Q g x-C.apply (C.harmonicExtension A Q g) x) =
    ∑ x : Inside A,C.π x.val*h x*(g x-C.traceApply A Q g x) := by
  unfold inner
  rw [← Fintype.sum_subtype_add_sum_subtype A]
  simp only [C.harmonicExtension_inside,C.apply_harmonicExtension_inside,
    C.harmonicExtension_harmonic A Q hQ,sub_self,mul_zero,Finset.sum_const_zero,add_zero]

end
section
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X) (A : X → Prop)
variable (Q : KilledKernel (Outside A)) (hQ : ∀ x y : Outside A,Q.Q x y = C.P x.val y.val)

lemma residual_symmetric (f g : X → ℝ) :
    C.inner f (fun x => g x-C.apply g x) = C.inner g (fun x => f x-C.apply f x) := by
  rw [C.inner_sub_right,C.inner_sub_right,C.apply_selfAdjoint,C.inner_symm f g,
    C.inner_symm (C.apply f) g]

include hQ in
lemma traceMatrix_reversible (x y : Inside A) :
    C.π x.val*C.traceMatrix A Q x y = C.π y.val*C.traceMatrix A Q y x := by
  by_cases hxy : x = y
  · subst y; rfl
  have h := C.residual_symmetric (C.harmonicExtension A Q (fun z => if z=x then 1 else 0))
    (C.harmonicExtension A Q (fun z => if z=y then 1 else 0))
  rw [C.harmonic_inner_residual A Q hQ,C.harmonic_inner_residual A Q hQ] at h
  simp [traceApply,hxy,Ne.symm hxy] at h
  linarith

noncomputable def insideMass : ℝ := ∑ x : Inside A,C.π x.val
lemma insideMass_pos [Nonempty (Inside A)] : 0 < C.insideMass A := by
  apply Finset.sum_pos
  · intro x _; exact C.positive _
  · exact Finset.univ_nonempty

noncomputable def traceChain [Nonempty (Inside A)] : FiniteChain (Inside A) where
  P := C.traceMatrix A Q
  π := fun x => C.π x.val/C.insideMass A
  positive := fun x => div_pos (C.positive _) (C.insideMass_pos A)
  normalized := by rw [← Finset.sum_div]; exact div_self (C.insideMass_pos A).ne'
  nonnegative := C.traceMatrix_nonneg A Q
  stochastic := C.traceMatrix_stochastic A Q hQ
  reversible := by
    intro x y
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,C.traceMatrix_reversible A Q hQ]
  lazy := C.traceMatrix_lazy A Q

lemma traceChain_energy [Nonempty (Inside A)] (h : Inside A → ℝ) :
    C.energy (C.harmonicExtension A Q h) =
      C.insideMass A*(C.traceChain A Q hQ).energy h := by
  rw [energy,C.harmonic_inner_residual A Q hQ]
  change _ = C.insideMass A*(∑ x : Inside A,
    (C.π x.val/C.insideMass A)*h x*(h x-C.traceApply A Q h x))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [(C.insideMass_pos A).ne']

lemma mean_apply (f : X → ℝ) : C.mean (C.apply f) = C.mean f := by
  unfold mean apply
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc,← Finset.sum_mul,C.stationary]
lemma mean_residual (f : X → ℝ) : C.mean (fun x => f x-C.apply f x) = 0 := by
  unfold mean
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  change C.mean f-C.mean (C.apply f) = 0
  rw [C.mean_apply,sub_self]

noncomputable def duration (x : Outside A) : ℝ := Q.green (fun _ => 1) x
noncomputable def returnCost (x : Inside A) : ℝ :=
  1+∑ y : Outside A,C.P x.val y.val*duration A Q y
lemma duration_nonneg (x : Outside A) : 0 ≤ duration A Q x :=
  Q.green_nonneg _ (by intro; norm_num) x
lemma returnCost_nonneg (x : Inside A) : 0 ≤ C.returnCost A Q x :=
  add_nonneg (by norm_num) (Finset.sum_nonneg (fun y _ =>
    mul_nonneg (C.nonnegative _ _) (duration_nonneg A Q y)))

include hQ in
lemma expected_returnCost : (∑ x : Inside A,C.π x.val*C.returnCost A Q x) = 1 := by
  let l : X → ℝ := mergeFun A (fun _ => 0) (duration A Q)
  have hi (x : Inside A) : l x.val = 0 := by simp [l]
  have ho (x : Outside A) : l x.val = duration A Q x := by simp [l]
  have hai (x : Inside A) : C.apply l x.val = ∑ y : Outside A,C.P x.val y.val*duration A Q y := by
    unfold apply
    rw [← Fintype.sum_subtype_add_sum_subtype A]
    simp only [hi,ho,mul_zero,Finset.sum_const_zero,zero_add]
  have hao (x : Outside A) : C.apply l x.val = Q.apply (duration A Q) x := by
    unfold apply
    rw [← Fintype.sum_subtype_add_sum_subtype A]
    simp only [hi,ho,mul_zero,Finset.sum_const_zero,zero_add,KilledKernel.apply,hQ]
  have hr (x : Outside A) : l x.val-C.apply l x.val = 1 := by
    rw [ho,hao]
    have hg := Q.green_firstStep (fun _ => (1:ℝ)) x
    change duration A Q x = 1+Q.apply (duration A Q) x at hg
    linarith
  have hm := C.mean_residual l
  unfold mean at hm
  rw [← Fintype.sum_subtype_add_sum_subtype A] at hm
  simp only [hi,hai,hr,zero_sub,mul_neg,Finset.sum_neg_distrib,mul_one] at hm
  have hmass := Fintype.sum_subtype_add_sum_subtype A C.π
  rw [C.normalized] at hmass
  unfold returnCost
  simp only [mul_add,mul_one,Finset.sum_add_distrib]
  linarith

lemma traceChain_returnCost [Nonempty (Inside A)] :
    (C.traceChain A Q hQ).mean (C.returnCost A Q) = 1/C.insideMass A := by
  change (∑ x : Inside A,(C.π x.val/C.insideMass A)*C.returnCost A Q x) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,C.expected_returnCost A Q hQ]

lemma warm_returnCost [Nonempty (Inside A)] (ν : Inside A → ℝ) (U : ℝ)
    (hν : ∀ x,ν x ≤ U*(C.traceChain A Q hQ).π x) :
    (∑ x,ν x*C.returnCost A Q x) ≤ U/C.insideMass A := by
  calc
    _ ≤ ∑ x,U*(C.traceChain A Q hQ).π x*C.returnCost A Q x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hν x) (C.returnCost_nonneg A Q x))
    _ = U*(C.traceChain A Q hQ).mean (C.returnCost A Q) := by simp [mean,Finset.mul_sum,mul_assoc]
    _ = _ := by rw [C.traceChain_returnCost A Q hQ]; ring
end
section
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X) (A : X → Prop)
variable (hExit : ∀ x : Outside A,∃ y : Inside A,0 < C.P x.val y.val)
noncomputable def exitProbability (x : Outside A) : ℝ := ∑ y : Inside A,C.P x.val y.val
lemma exitProbability_nonneg (x : Outside A) : 0 ≤ C.exitProbability A x :=
  Finset.sum_nonneg (fun y _ => C.nonnegative x.val y.val)
include hExit in
lemma exitProbability_pos (x : Outside A) : 0 < C.exitProbability A x := by
  obtain ⟨y,hy⟩ := hExit x
  exact hy.trans_le (Finset.single_le_sum (fun z _ => C.nonnegative _ _) (Finset.mem_univ y))
lemma exitProbability_le_one (x : Outside A) : C.exitProbability A x ≤ 1 := by
  have h := Fintype.sum_subtype_add_sum_subtype A (fun y => C.P x.val y)
  rw [C.stochastic] at h
  have hn : 0 ≤ ∑ y : Outside A,C.P x.val y.val := Finset.sum_nonneg (fun y _ => C.nonnegative _ _)
  change (∑ y : Inside A,C.P x.val y.val) ≤ 1
  linarith
noncomputable def killedChain : KilledKernel (Outside A) where
  Q := fun x y => C.P x.val y.val
  r := 1-∏ x : Outside A,C.exitProbability A x
  nonnegative := fun x y => C.nonnegative _ _
  rnonneg := sub_nonneg.mpr (Finset.prod_le_one (fun x _ => C.exitProbability_nonneg A x)
    (fun x _ => C.exitProbability_le_one A x))
  rlt := by
    have h : 0 < ∏ x : Outside A,C.exitProbability A x := Finset.prod_pos (fun x _ => C.exitProbability_pos A hExit x)
    linarith
  rowbound := by
    intro x
    have hprod : (∏ z : Outside A,C.exitProbability A z) ≤ C.exitProbability A x := by
      have h := Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr (Finset.mem_univ x))
        (fun z (_ : z ∈ Finset.univ) => C.exitProbability_nonneg A z)
        (fun z _ _ => C.exitProbability_le_one A z)
      simpa only [Finset.prod_singleton] using h
    have hs := Fintype.sum_subtype_add_sum_subtype A (fun y => C.P x.val y)
    rw [C.stochastic] at hs
    change (∑ y : Inside A,C.P x.val y.val)+(∑ y : Outside A,C.P x.val y.val) = 1 at hs
    unfold exitProbability at hprod ⊢
    linarith
end
open scoped Classical BigOperators
variable {X : Type*} [Fintype X] (C : FiniteChain X)

lemma apply_cauchy (f g : X → ℝ) :
    (C.inner f (C.apply g))^2 ≤ C.inner f (C.apply f)*C.inner g (C.apply g) := by
  let B : LinearMap.BilinForm ℝ (X → ℝ) := Matrix.toBilin' (fun x y => C.π x*C.P x y)
  have he (u v : X → ℝ) : B u v = C.inner u (C.apply v) := by
    simp only [B,inner,apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    change v y*(u x*(C.π x*C.P x y))=C.π x*u x*(C.P x y*v y)
    ring
  have hs : LinearMap.IsSymm B := by
    constructor
    intro u v
    simp only [he,RingHom.id_apply]
    rw [C.apply_selfAdjoint,C.inner_symm]
  simpa only [he] using B.apply_sq_le_of_symm (fun u => by rw [he]; exact C.apply_positive u) hs f g

lemma inner_sub_left (f g h : X → ℝ) :
    C.inner (fun x => f x-g x) h = C.inner f h-C.inner g h := by
  rw [C.inner_symm,C.inner_sub_right,C.inner_symm h f,C.inner_symm h g]
lemma apply_sub (f g : X → ℝ) : C.apply (fun x => f x-g x) = fun x => C.apply f x-C.apply g x := by
  funext x
  simp [apply,mul_sub,Finset.sum_sub_distrib]
lemma mean_const (a : ℝ) : C.mean (fun _ => a) = a := by
  simp [mean,← Finset.sum_mul,C.normalized]
lemma mean_sub (f g : X → ℝ) : C.mean (fun x => f x-g x) = C.mean f-C.mean g := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]
lemma variance_eq_inner (f : X → ℝ) (hf : C.mean f = 0) : C.variance f = C.inner f f := by
  simp [variance,hf]

lemma apply_contraction (r : ℝ) (hr : 0 ≤ r)
    (hgap : ∀ f : X → ℝ,C.mean f = 0 → C.inner f (C.apply f) ≤ r*C.inner f f)
    (f : X → ℝ) (hf : C.mean f = 0) :
    C.inner (C.apply f) (C.apply f) ≤ r^2*C.inner f f := by
  have hg : C.mean (C.apply f) = 0 := by rw [C.mean_apply,hf]
  have hcs := C.apply_cauchy (C.apply f) f
  have h₁ := hgap f hf
  have h₂ := hgap (C.apply f) hg
  have hp₁ := C.apply_positive f
  have hp₂ := C.apply_positive (C.apply f)
  have hn := C.inner_nonneg (C.apply f)
  have hm := C.inner_nonneg f
  have hb := mul_le_mul h₂ h₁ hp₁ (mul_nonneg hr hn)
  by_cases hz : C.inner (C.apply f) (C.apply f) = 0
  · rw [hz]; positivity
  · have hpos : 0 < C.inner (C.apply f) (C.apply f) := lt_of_le_of_ne hn (Ne.symm hz)
    nlinarith

lemma iterate_mean (k : ℕ) (f : X → ℝ) : C.mean (C.iterate k f) = C.mean f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [C.iterate_succ,C.mean_apply,ih]
lemma iterate_contraction (r : ℝ) (hr : 0 ≤ r)
    (hgap : ∀ f : X → ℝ,C.mean f = 0 → C.inner f (C.apply f) ≤ r*C.inner f f)
    (k : ℕ) (f : X → ℝ) (hf : C.mean f = 0) :
    C.inner (C.iterate k f) (C.iterate k f) ≤ r^(2*k)*C.inner f f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [C.iterate_succ]
    calc
      _ ≤ r^2*C.inner (C.iterate k f) (C.iterate k f) :=
        C.apply_contraction r hr hgap _ (by rw [C.iterate_mean,hf])
      _ ≤ r^2*(r^(2*k)*C.inner f f) := mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      _ = _ := by rw [show 2*(k+1)=2+2*k by omega,pow_add]; ring

noncomputable def pointDensity (x : X) (y : X) : ℝ := if y=x then 1/C.π x else 0
noncomputable def centeredPoint (x : X) (y : X) : ℝ := C.pointDensity x y-1
lemma pointDensity_mean (x : X) : C.mean (C.pointDensity x) = 1 := by
  simp [mean,pointDensity,(C.positive x).ne']
lemma centeredPoint_mean (x : X) : C.mean (C.centeredPoint x) = 0 := by
  change C.mean (fun z => C.pointDensity x z-1) = 0
  rw [C.mean_sub,C.pointDensity_mean,C.mean_const,sub_self]
lemma pointDensity_inner (x : X) (f : X → ℝ) : C.inner (C.pointDensity x) f = f x := by
  simp [inner,pointDensity,(C.positive x).ne']
lemma centeredPoint_norm (x : X) : C.inner (C.centeredPoint x) (C.centeredPoint x) ≤ 1/C.π x := by
  unfold centeredPoint
  rw [C.inner_sub_left,C.inner_sub_right,C.inner_sub_right,C.pointDensity_inner,
    C.pointDensity_inner,C.inner_symm (fun _ => 1),C.pointDensity_inner]
  have h₁ : C.inner (fun _ => 1) (fun _ => 1) = 1 := by simp [inner,C.normalized]
  rw [h₁]
  simp only [pointDensity,ite_true]
  linarith

lemma iterate_const (k : ℕ) (a : ℝ) : C.iterate k (fun _ => a) = fun _ => a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [C.iterate_succ,ih,C.apply_const]
lemma iterate_sub (k : ℕ) (f g : X → ℝ) :
    C.iterate k (fun x => f x-g x) = fun x => C.iterate k f x-C.iterate k g x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [C.iterate_succ,ih,C.apply_sub,C.iterate_succ,C.iterate_succ]

lemma point_mixing_squared (r : ℝ) (hr : 0 ≤ r)
    (hgap : ∀ f : X → ℝ,C.mean f = 0 → C.inner f (C.apply f) ≤ r*C.inner f f)
    (k : ℕ) (x y : X) :
    (C.iterate k (C.pointDensity y) x-1)^2 ≤ r^(2*k)/(C.π x*C.π y) := by
  have he : C.inner (C.centeredPoint x) (C.iterate k (C.centeredPoint y)) =
      C.iterate k (C.pointDensity y) x-1 := by
    change C.inner (fun z => C.pointDensity x z-1) (C.iterate k (C.centeredPoint y)) = _
    rw [C.inner_sub_left,C.pointDensity_inner]
    have hm : C.inner (fun _ => 1) (C.iterate k (C.centeredPoint y)) = 0 := by
      have hz := C.iterate_mean k (C.centeredPoint y)
      rw [C.centeredPoint_mean] at hz
      simpa only [inner,mean,mul_one] using hz
    rw [hm,sub_zero]
    change C.iterate k (fun z => C.pointDensity y z-1) x = _
    rw [C.iterate_sub,C.iterate_const]
  have hcs := C.inner_cauchy (C.centeredPoint x) (C.iterate k (C.centeredPoint y))
  rw [he] at hcs
  have hcon := C.iterate_contraction r hr hgap k (C.centeredPoint y) (C.centeredPoint_mean y)
  have hny := C.centeredPoint_norm y
  have hnx := C.centeredPoint_norm x
  have hb := mul_le_mul hnx (hcon.trans (mul_le_mul_of_nonneg_left hny (pow_nonneg hr _)))
    (C.inner_nonneg _) (div_nonneg (by norm_num) (C.positive x).le)
  calc
    _ ≤ _ := hcs.trans hb
    _ = _ := by field_simp
lemma variance_formula (f : X → ℝ) : C.variance f = C.inner f f-(C.mean f)^2 := by
  rw [variance,C.inner_sub_left,C.inner_sub_right,C.inner_sub_right]
  have h₁ : C.inner f (fun _ => C.mean f) = (C.mean f)^2 := by
    unfold inner
    rw [← Finset.sum_mul]
    change C.mean f*C.mean f = (C.mean f)^2
    ring
  have h₂ : C.inner (fun _ => C.mean f) (fun _ => C.mean f) = (C.mean f)^2 := by
    simp only [inner,← Finset.sum_mul,C.normalized,one_mul,pow_two]
  rw [h₁,C.inner_symm (fun _ => C.mean f) f,h₁,h₂]
  ring

lemma poincare_rayleigh (K : ℝ) (hK : 0 < K)
    (hp : ∀ f : X → ℝ,C.variance f ≤ K*C.energy f)
    (f : X → ℝ) (hf : C.mean f = 0) :
    C.inner f (C.apply f) ≤ (1-1/K)*C.inner f f := by
  have h := hp f
  rw [C.variance_eq_inner f hf,energy,C.inner_sub_right] at h
  apply (mul_le_mul_iff_right₀ hK).mp
  field_simp
  nlinarith

lemma point_mixing (r m : ℝ) (hr : 0 ≤ r) (hm : 0 < m) (hπ : ∀ x,m ≤ C.π x)
    (hgap : ∀ f : X → ℝ,C.mean f = 0 → C.inner f (C.apply f) ≤ r*C.inner f f)
    (k : ℕ) (x y : X) :
    |C.iterate k (C.pointDensity y) x-1| ≤ r^k/m := by
  have hs := C.point_mixing_squared r hr hgap k x y
  have hd : m^2 ≤ C.π x*C.π y := by simpa only [pow_two] using mul_le_mul (hπ x) (hπ y) hm.le (C.positive x).le
  have hb : r^(2*k)/(C.π x*C.π y) ≤ (r^k/m)^2 := by
    calc
      _ ≤ r^(2*k)/m^2 := div_le_div_of_nonneg_left (pow_nonneg hr _) (sq_pos_of_pos hm) hd
      _ = _ := by rw [mul_comm 2 k,pow_mul,div_pow]
  have ha : (|C.iterate k (C.pointDensity y) x-1|)^2 ≤ (r^k/m)^2 := by
    rw [sq_abs]
    exact hs.trans hb
  exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg (pow_nonneg hr _) hm.le)).mp ha

lemma point_mixing_exp (K m : ℝ) (hK : 1 ≤ K) (hm : 0 < m) (hπ : ∀ x,m ≤ C.π x)
    (hp : ∀ f : X → ℝ,C.variance f ≤ K*C.energy f)
    (k : ℕ) (x y : X) :
    |C.iterate k (C.pointDensity y) x-1| ≤ Real.exp (-(k:ℝ)/K)/m := by
  have hKp : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hr : 0 ≤ 1-1/K := sub_nonneg.mpr ((div_le_one hKp).mpr hK)
  have hpow : (1-1/K)^k ≤ Real.exp (-(k:ℝ)/K) := by
    have hle : 1-1/K ≤ Real.exp (-1/K) := by
      have hh := Real.add_one_le_exp (-1/K)
      convert hh using 1 ; ring
    calc
      _ ≤ (Real.exp (-1/K))^k := pow_le_pow_left₀ hr hle k
      _ = Real.exp ((k:ℝ)*(-1/K)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by congr 1; ring
  exact (C.point_mixing _ m hr hm hπ (C.poincare_rayleigh K hKp hp) k x y).trans
    (div_le_div_of_nonneg_right hpow hm.le)
end FiniteChain
section TraceGeometry
open scoped Classical BigOperators
variable {Γ : Type*} [Fintype Γ] [sectionInstance71 : DecidableEq Γ]

lemma SlotsFresh.cross_ne {gs : List (Γ × Γ)} {A : Set Γ} (hgs : SlotsFresh gs A)
    {p r : Γ × Γ} (hp : p ∈ gs) (hr : r ∈ gs) (hpr : p ≠ r)
    {x y : Γ} (hx : x=p.1 ∨ x=p.2) (hy : y=r.1 ∨ y=r.2) : x ≠ y := by
  intro hxy
  have := hgs.pair_contains_unique hp hr hx (hxy ▸ hy)
  exact hpr this

lemma DefectState.plain_neighbor {gs : List (Γ × Γ)} (hgs : SlotsFresh gs ∅)
    {p r : Γ × Γ} {S : Set Γ} (hS : DefectState gs p r S) :
    ∃ T,PlainState gs T ∧ ExchangeAdjacent S T := by
  obtain ⟨hp,hr,hpr,he,hf,ht⟩ := hS
  let T := insert p.1 (S\{r.1})
  have hpne : p.1 ≠ p.2 := ((SlotsFresh.perm (List.perm_cons_erase hp) ∅).mp hgs).1
  have hrne : r.1 ≠ r.2 := ((SlotsFresh.perm (List.perm_cons_erase hr) ∅).mp hgs).1
  have hpr11 : p.1 ≠ r.1 := hgs.cross_ne hp hr hpr (Or.inl rfl) (Or.inl rfl)
  have hpr21 : p.2 ≠ r.1 := hgs.cross_ne hp hr hpr (Or.inr rfl) (Or.inl rfl)
  have hpr12 : p.1 ≠ r.2 := hgs.cross_ne hp hr hpr (Or.inl rfl) (Or.inr rfl)
  refine ⟨T,?_,?_⟩
  · intro t htm
    by_cases htp : t=p
    · subst t
      simp [PairSingle,T,hpne.symm,he.1,he.2]
    by_cases htr : t=r
    · subst t
      simp [PairSingle,T,hpr11.symm,hpr12.symm,hrne.symm,hf.2]
    have h₁ : t.1 ≠ p.1 := hgs.cross_ne htm hp htp (Or.inl rfl) (Or.inl rfl)
    have h₂ : t.2 ≠ p.1 := hgs.cross_ne htm hp htp (Or.inr rfl) (Or.inl rfl)
    have h₃ : t.1 ≠ r.1 := hgs.cross_ne htm hr htr (Or.inl rfl) (Or.inl rfl)
    have h₄ : t.2 ≠ r.1 := hgs.cross_ne htm hr htr (Or.inr rfl) (Or.inl rfl)
    simpa only [PairSingle,T,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff,
      h₁,h₂,h₃,h₄,false_or,not_false_eq_true,and_true] using ht t htm htp htr
  · refine ⟨S\{r.1},r.1,p.1,hpr11.symm,by simp,?_,?_,rfl⟩
    · exact fun h => he.1 h.1
    · ext x
      simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
      constructor
      · intro hx
        by_cases h : x=r.1
        · exact Or.inl h
        · exact Or.inr ⟨hx,h⟩
      · rintro (rfl|⟨hx,_⟩)
        · exact hf.1
        · exact hx

abbrev PlainIndex (gs : List (Γ × Γ)) :=
  FiniteChain.Inside (fun S : ChainIndex gs => PlainState gs S.val)

omit sectionInstance71 in
lemma plainIndex_sum [DecidableEq Γ] (gs : List (Γ × Γ)) (g : Set Γ → ℝ) :
    (∑ S : PlainIndex gs,g S.val.val) = ∑ S ∈ Finset.univ.filter (PlainState gs),g S := by
  let e : PlainIndex gs ≃ {S : Set Γ // PlainState gs S} :=
    { toFun := fun S => ⟨S.val.val,S.property⟩
      invFun := fun S => ⟨⟨S.val,Or.inl S.property⟩,S.property⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl }
  calc
    _ = ∑ S : {S : Set Γ // PlainState gs S},g S.val :=
      Fintype.sum_equiv e _ _ (by intro S; rfl)
    _ = _ := (Finset.sum_subtype _ (by intro S; simp) g).symm

lemma plainIndex_nonempty (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs = Set.univ) : Nonempty (PlainIndex gs) := by
  have hz := slotTotal_pos gs (fun _ => (1:ℝ)) (by intro; norm_num) ∅ hgs
  rw [slotTotal_eq_plain_sum gs hgs hcover,← plainIndex_sum] at hz
  by_contra h
  have : IsEmpty (PlainIndex gs) := not_nonempty_iff.mp h
  simp at hz

lemma metropolis_plain_exit (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (S : FiniteChain.Outside (fun S : ChainIndex gs => PlainState gs S.val)) :
    ∃ T : PlainIndex gs,0 < (metropolisChain gs hgs hne hcover w f hw hf).P S.val T.val := by
  obtain ⟨p,r,hS⟩ := S.val.property.resolve_left S.property
  obtain ⟨T,hT,hST⟩ := hS.plain_neighbor hgs
  let t : PlainIndex gs := ⟨⟨T,Or.inl hT⟩,hT⟩
  refine ⟨t,?_⟩
  have hneST : S.val ≠ t.val := by intro h; exact hST.ne (congrArg Subtype.val h)
  change 0 < metropolisMove gs w f S.val t.val+if S.val=t.val then _ else _
  rw [if_neg hneST,add_zero]
  unfold metropolisMove
  rw [if_pos hST]
  have hn : (0:ℝ) < gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
  exact div_pos (lt_min (chainWeight_pos gs w f hw hf _) (chainWeight_pos gs w f hw hf _))
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hn)) (chainWeight_pos gs w f hw hf _))
end TraceGeometry
section TracePoincare
open scoped Classical BigOperators
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
variable (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
  (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
  (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)

abbrev plainPredicate (gs : List (Γ × Γ)) (S : ChainIndex gs) := PlainState gs S.val
noncomputable def metropolisKilled : KilledKernel (FiniteChain.Outside (plainPredicate gs)) :=
  (metropolisChain gs hgs hne hcover w f hw hf).killedChain (plainPredicate gs)
    (metropolis_plain_exit gs hgs hne hcover w f hw hf)

noncomputable def metropolisTrace : FiniteChain (PlainIndex gs) := by
  letI := plainIndex_nonempty gs hgs hcover
  exact (metropolisChain gs hgs hne hcover w f hw hf).traceChain (plainPredicate gs)
    (metropolisKilled gs hgs hne hcover w f hw hf) (by intro _ _; rfl)

lemma metropolis_insideMass :
    (metropolisChain gs hgs hne hcover w f hw hf).insideMass (plainPredicate gs) =
      slotTotal gs f ∅/chainTotal gs w f := by
  change (∑ S : PlainIndex gs,chainWeight gs w f S.val.val/chainTotal gs w f) = _
  have he (S : PlainIndex gs) : chainWeight gs w f S.val.val = f S.val.val := by
    rw [chainWeight,chainMultiplier_plain gs w S.val.val S.property,one_mul]
  simp_rw [he]
  rw [← Finset.sum_div,plainIndex_sum,slotTotal_eq_plain_sum gs hgs hcover]

lemma metropolisTrace_pi (S : PlainIndex gs) :
    (metropolisTrace gs hgs hne hcover w f hw hf).π S = f S.val.val/slotTotal gs f ∅ := by
  change (chainWeight gs w f S.val.val/chainTotal gs w f)/
    (metropolisChain gs hgs hne hcover w f hw hf).insideMass (plainPredicate gs) = _
  rw [metropolis_insideMass gs hgs hne hcover w f hw hf,chainWeight,
    chainMultiplier_plain gs w S.val.val S.property,one_mul]
  field_simp [(chainTotal_pos gs hgs hcover w f hf hw).ne']

lemma metropolisTrace_variance (H : Set Γ → ℝ) :
    (metropolisTrace gs hgs hne hcover w f hw hf).variance (fun S => H S.val.val) =
      slotVariance gs f H ∅/slotTotal gs f ∅ := by
  rw [FiniteChain.variance_formula]
  unfold FiniteChain.inner FiniteChain.mean
  simp_rw [metropolisTrace_pi,div_mul_eq_mul_div,← Finset.sum_div]
  rw [plainIndex_sum gs (fun S => f S*H S*H S),plainIndex_sum gs (fun S => f S*H S),
    slotVariance_eq_plain_variance gs hgs hcover,slotTotal_eq_plain_sum gs hgs hcover]
  have he : (∑ S with PlainState gs S,f S*H S*H S) = ∑ S with PlainState gs S,f S*(H S)^2 := by
    apply Finset.sum_congr rfl; intro S _; ring
  rw [he]
  have hz := (slotTotal_pos gs f hf ∅ hgs).ne'
  rw [slotTotal_eq_plain_sum gs hgs hcover] at hz
  field_simp

theorem metropolisTrace_poincare (hsig : HasSlotSignature f)
    (hgood : ∀ p ∈ gs,∀ r ∈ gs,p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (h : PlainIndex gs → ℝ) :
    (metropolisTrace gs hgs hne hcover w f hw hf).variance h ≤
      18*(gs.length:ℝ)^4*(metropolisTrace gs hgs hne hcover w f hw hf).energy h := by
  let := plainIndex_nonempty gs hgs hcover
  let C := metropolisChain gs hgs hne hcover w f hw hf
  let Q := metropolisKilled gs hgs hne hcover w f hw hf
  let H := C.harmonicExtension (plainPredicate gs) Q h
  let F := extendChainFun gs H
  have hF (S : ChainIndex gs) : F S.val = H S := extendChainFun_apply gs H S
  have hh (S : PlainIndex gs) : F S.val.val = h S := by
    rw [hF]; exact C.harmonicExtension_inside (plainPredicate gs) Q h S
  have hvar := metropolisTrace_variance gs hgs hne hcover w f hw hf F
  have hefun : (fun S : PlainIndex gs => F S.val.val) = h := funext hh
  rw [hefun] at hvar
  have hv := transversal_variance_bound gs f F w hf hsig hgs hw hgood
  have hz := slotTotal_pos gs f hf ∅ hgs
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw
  have hn : (1:ℝ) ≤ gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have henergy : restrictedEnergy (chainEdges gs) (chainConductance gs w f) F ∅ ∅ =
      (2*(gs.length:ℝ)^2*slotTotal gs f ∅)*(metropolisTrace gs hgs hne hcover w f hw hf).energy h := by
    have hc := metropolisChain_energy gs hgs hne hcover w f F hw hf
    have hfFn : (fun S : ChainIndex gs => F S.val) = H := funext hF
    rw [hfFn] at hc
    change C.energy (C.harmonicExtension (plainPredicate gs) Q h) = _ at hc
    rw [C.traceChain_energy (plainPredicate gs) Q (by intro _ _; rfl)] at hc
    change C.insideMass (plainPredicate gs)*(metropolisTrace gs hgs hne hcover w f hw hf).energy h = _ at hc
    rw [metropolis_insideMass gs hgs hne hcover w f hw hf] at hc
    unfold chainDirichlet at hc
    field_simp at hc
    nlinarith
  rw [henergy] at hv
  rw [hvar]
  have hE := (metropolisTrace gs hgs hne hcover w f hw hf).energy_nonneg h
  apply (div_le_iff₀ hz).mpr
  have hconst : (gs.length:ℝ)*(1+8*(gs.length:ℝ))*(2*(gs.length:ℝ)^2) ≤ 18*(gs.length:ℝ)^4 := by
    nlinarith [sq_nonneg ((gs.length:ℝ)-1),sq_nonneg (gs.length:ℝ)]
  have hb := mul_le_mul_of_nonneg_right hconst (mul_nonneg hz.le hE)
  nlinarith
end TracePoincare

namespace KilledKernel
open scoped BigOperators Classical
variable {B : Type*} [Fintype B] (Q : KilledKernel B)
lemma apply_mono {f g : B → ℝ} (h : ∀ x,f x ≤ g x) (x : B) : Q.apply f x ≤ Q.apply g x :=
  Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h y) (Q.nonnegative x y))
lemma iterate_mono {f g : B → ℝ} (h : ∀ x,f x ≤ g x) (k : ℕ) (x : B) :
    Q.iterate k f x ≤ Q.iterate k g x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih => rw [Q.iterate_succ,Q.iterate_succ]; exact Q.apply_mono ih x
lemma survival_antitone (x : B) : Antitone (fun k => Q.iterate k (fun _ => 1) x) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [Q.iterate_succ']
  apply Q.iterate_mono
  intro y
  simpa only [apply,mul_one] using (Q.rowbound y).trans Q.rlt.le
lemma duration_tail (N : ℕ) (x : B) :
    (N:ℝ)*Q.iterate N (fun _ => 1) x ≤ Q.green (fun _ => 1) x := by
  calc
    _ = ∑ k ∈ Finset.range N,Q.iterate N (fun _ => 1) x := by simp
    _ ≤ ∑ k ∈ Finset.range N,Q.iterate k (fun _ => 1) x :=
      Finset.sum_le_sum (fun k hk => Q.survival_antitone x (Finset.mem_range.mp hk).le)
    _ ≤ _ := (Q.summable_iterate (fun _ => 1) x).sum_le_tsum (Finset.range N)
      (fun k _ => Q.iterate_nonneg k _ (by intro; norm_num) x)
noncomputable def partialGreen (N : ℕ) (f : B → ℝ) (x : B) : ℝ :=
  ∑ k ∈ Finset.range N,Q.iterate k f x
lemma partialGreen_nonneg (N : ℕ) (f : B → ℝ) (hf : ∀ x,0 ≤ f x) (x : B) :
    0 ≤ Q.partialGreen N f x := Finset.sum_nonneg (fun k _ => Q.iterate_nonneg k f hf x)
lemma partialGreen_le (N : ℕ) (f : B → ℝ) (hf : ∀ x,0 ≤ f x) (x : B) :
    Q.partialGreen N f x ≤ Q.green f x :=
  (Q.summable_iterate f x).sum_le_tsum (Finset.range N) (fun k _ => Q.iterate_nonneg k f hf x)
lemma partialGreen_sum {J : Type*} (s : Finset J) (f : J → B → ℝ) (N : ℕ) (x : B) :
    Q.partialGreen N (fun y => ∑ j ∈ s,f j y) x = ∑ j ∈ s,Q.partialGreen N (f j) x := by
  unfold partialGreen
  simp_rw [Q.iterate_sum]
  exact Finset.sum_comm
end KilledKernel

namespace FiniteChain
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X) (A : X → Prop)
  (Q : KilledKernel (Outside A)) (hQ : ∀ x y,Q.Q x y=C.P x.val y.val)

noncomputable def cappedTrace (N : ℕ) (x y : Inside A) : ℝ :=
  C.P x.val y.val + ∑ z : Outside A,C.P x.val z.val*
    Q.partialGreen N (fun t => C.P t.val y.val) z
lemma cappedTrace_nonneg (N : ℕ) (x y : Inside A) : 0 ≤ C.cappedTrace A Q N x y := by
  apply add_nonneg (C.nonnegative _ _)
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (C.nonnegative _ _)
    (Q.partialGreen_nonneg N _ (fun t => C.nonnegative _ _) z))
lemma cappedTrace_le (N : ℕ) (x y : Inside A) : C.cappedTrace A Q N x y ≤ C.traceMatrix A Q x y := by
  unfold cappedTrace traceMatrix
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_left (Q.partialGreen_le N _ (fun t => C.nonnegative _ _) z) (C.nonnegative _ _)
include hQ in
lemma cappedTrace_mass (N : ℕ) (x : Inside A) :
    ∑ y,C.cappedTrace A Q N x y = 1-∑ z : Outside A,C.P x.val z.val*Q.iterate N (fun _ => 1) z := by
  unfold cappedTrace
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,← Q.partialGreen_sum]
  have he : (fun t : Outside A => ∑ y : Inside A,C.P t.val y.val) =
      fun t => 1-Q.apply (fun _ => 1) t := by
    funext t
    exact C.exitRow A Q hQ t
  rw [he]
  simp_rw [KilledKernel.partialGreen,Q.iterate_residual_sum,mul_sub,mul_one,Finset.sum_sub_distrib]
  have hs := Fintype.sum_subtype_add_sum_subtype A (fun y => C.P x.val y)
  rw [C.stochastic] at hs
  linarith

include hQ in
lemma cappedTrace_loss (N : ℕ) (x : Inside A) :
    (N:ℝ)*(1-∑ y,C.cappedTrace A Q N x y) ≤ C.returnCost A Q x := by
  rw [C.cappedTrace_mass A Q hQ]
  simp only [sub_sub_cancel]
  calc
    _ = ∑ z : Outside A,C.P x.val z.val*((N:ℝ)*Q.iterate N (fun _ => 1) z) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
    _ ≤ ∑ z : Outside A,C.P x.val z.val*duration A Q z :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (Q.duration_tail N z) (C.nonnegative _ _))
    _ ≤ _ := by unfold returnCost; linarith

include hQ in
lemma cappedTrace_substochastic (N : ℕ) (x : Inside A) : ∑ y,C.cappedTrace A Q N x y ≤ 1 := by
  calc
    _ ≤ ∑ y,C.traceMatrix A Q x y := Finset.sum_le_sum (fun y _ => C.cappedTrace_le A Q N x y)
    _ = 1 := C.traceMatrix_stochastic A Q hQ x

lemma cappedTrace_warm_loss [Nonempty (Inside A)] (N : ℕ) (U : ℝ) (ν : Inside A → ℝ)
    (hν : ∀ x,0 ≤ ν x) (hwarm : ∀ x,ν x ≤ U*(C.traceChain A Q hQ).π x) :
    (N:ℝ)*(∑ x,ν x*(1-∑ y,C.cappedTrace A Q N x y)) ≤ U/C.insideMass A := by
  calc
    _ = ∑ x,ν x*((N:ℝ)*(1-∑ y,C.cappedTrace A Q N x y)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    _ ≤ ∑ x,ν x*C.returnCost A Q x := Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (C.cappedTrace_loss A Q hQ N x) (hν x))
    _ ≤ _ := C.warm_returnCost A Q hQ ν U hwarm
end FiniteChain

structure FiniteKernel (X Y : Type*) [Fintype Y] where
  P : X → Y → ℝ
  nonnegative : ∀ x y,0 ≤ P x y
  substochastic : ∀ x,∑ y,P x y ≤ 1
namespace FiniteKernel
open scoped BigOperators Classical
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
noncomputable def identity : FiniteKernel X X where
  P x y := if x=y then 1 else 0
  nonnegative := by intros; split_ifs <;> norm_num
  substochastic := by intro x; simp
noncomputable def comp (K : FiniteKernel X Y) (L : FiniteKernel Y Z) : FiniteKernel X Z where
  P x z := ∑ y,K.P x y*L.P y z
  nonnegative := by intros; exact Finset.sum_nonneg (fun y _ => mul_nonneg (K.nonnegative _ _) (L.nonnegative _ _))
  substochastic := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ y,K.P x y*1 := Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (L.substochastic y) (K.nonnegative x y))
      _ ≤ 1 := by simp only [mul_one]; exact K.substochastic x
noncomputable def push (K : FiniteKernel X Y) (ν : X → ℝ) (y : Y) := ∑ x,ν x*K.P x y
lemma push_nonneg (K : FiniteKernel X Y) (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) (y : Y) :
    0 ≤ K.push ν y := Finset.sum_nonneg (fun x _ => mul_nonneg (hν x) (K.nonnegative x y))
lemma push_mono (K : FiniteKernel X Y) {ν ν' : X → ℝ} (h : ∀ x,ν x ≤ ν' x) (y : Y) :
    K.push ν y ≤ K.push ν' y := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (h x) (K.nonnegative x y))
lemma push_comp (K : FiniteKernel X Y) (L : FiniteKernel Y Z) (ν : X → ℝ) :
    (K.comp L).push ν = L.push (K.push ν) := by
  funext z
  simp only [push,comp,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
lemma push_identity (ν : X → ℝ) : (identity : FiniteKernel X X).push ν = ν := by
  funext x; simp [push,identity]
lemma push_mass (K : FiniteKernel X Y) (ν : X → ℝ) :
    ∑ y,K.push ν y = ∑ x,ν x*(∑ y,K.P x y) := by
  unfold push; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
lemma push_mass_le (K : FiniteKernel X Y) (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) :
    ∑ y,K.push ν y ≤ ∑ x,ν x := by
  rw [K.push_mass]
  exact Finset.sum_le_sum (fun x _ => by simpa using mul_le_mul_of_nonneg_left (K.substochastic x) (hν x))
noncomputable def power (K : FiniteKernel X X) : ℕ → FiniteKernel X X
  | 0 => identity
  | n+1 => (K.power n).comp K
lemma power_push_succ (K : FiniteKernel X X) (n : ℕ) (ν : X → ℝ) :
    (K.power (n+1)).push ν = K.push ((K.power n).push ν) := (K.power n).push_comp K ν
lemma push_domination (K L : FiniteKernel X Y) (hKL : ∀ x y,K.P x y ≤ L.P x y)
    (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) (y : Y) : K.push ν y ≤ L.push ν y :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hKL x y) (hν x))
lemma power_domination (K L : FiniteKernel X X) (hKL : ∀ x y,K.P x y ≤ L.P x y)
    (n : ℕ) (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) (y : X) :
    (K.power n).push ν y ≤ (L.power n).push ν y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [K.power_push_succ,L.power_push_succ]
    exact (K.push_mono (fun y => ih y) y).trans
      (K.push_domination L hKL _ ((L.power n).push_nonneg ν hν) y)

lemma one_step_defect (K L : FiniteKernel X Y) (hL : ∀ x,∑ y,L.P x y=1)
    (a b : X → ℝ) (_ : ∀ x,0 ≤ a x) (hab : ∀ x,a x ≤ b x) :
    (∑ y,L.push b y)-(∑ y,K.push a y) ≤
      (∑ x,b x)-(∑ x,a x)+∑ x,b x*(1-∑ y,K.P x y) := by
  rw [L.push_mass,K.push_mass]
  simp_rw [hL,mul_one]
  have hh : ∑ x,a x*(1-∑ y,K.P x y) ≤ ∑ x,b x*(1-∑ y,K.P x y) :=
    Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hab x) (sub_nonneg.mpr (K.substochastic x)))
  simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib] at hh ⊢
  linarith
end FiniteKernel

namespace FiniteChain

section
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X)
noncomputable def kernel : FiniteKernel X X where
  P := C.P
  nonnegative := C.nonnegative
  substochastic := fun x => (C.stochastic x).le
lemma kernel_stationary : C.kernel.push C.π = C.π := by
  funext y; exact C.stationary y
lemma push_warm (ν : X → ℝ) (U : ℝ) (hν : ∀ x,ν x ≤ U*C.π x) (y : X) :
    C.kernel.push ν y ≤ U*C.π y := by
  calc
    _ ≤ ∑ x,U*C.π x*C.P x y := C.kernel.push_mono hν y
    _ = U*C.π y := by simp only [mul_assoc,← Finset.mul_sum,C.stationary]
lemma power_warm (n : ℕ) (ν : X → ℝ) (U : ℝ) (hν : ∀ x,ν x ≤ U*C.π x) (y : X) :
    (C.kernel.power n).push ν y ≤ U*C.π y := by
  induction n generalizing y with
  | zero => simpa [FiniteKernel.power,FiniteKernel.push_identity] using hν y
  | succ n ih => rw [FiniteKernel.power_push_succ]; exact C.push_warm _ U (fun y => ih y) y
lemma kernel_power_stochastic (n : ℕ) (x : X) : ∑ y,(C.kernel.power n).P x y=1 := by
  induction n with
  | zero => simp [FiniteKernel.power,FiniteKernel.identity]
  | succ n ih =>
    change (∑ y,∑ z,(C.kernel.power n).P x z*C.P z y) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,C.stochastic,mul_one]
    exact ih
lemma power_push_mass (n : ℕ) (ν : X → ℝ) : ∑ y,(C.kernel.power n).push ν y = ∑ x,ν x := by
  rw [FiniteKernel.push_mass]
  simp_rw [C.kernel_power_stochastic,mul_one]

lemma capped_power_mass (K : FiniteKernel X X) (hK : ∀ x y,K.P x y≤C.P x y)
    (ν : X → ℝ) (hν : ∀ x,0≤ν x) (hnorm : ∑ x,ν x=1)
    (U e : ℝ) (hwarm : ∀ x,ν x≤U*C.π x)
    (hloss : ∀ a : X → ℝ,(∀ x,0≤a x) → (∀ x,a x≤U*C.π x) →
      (∑ x,a x*(1-∑ y,K.P x y))≤e) (T : ℕ) :
    1-(∑ x,(K.power T).push ν x)≤(T:ℝ)*e := by
  have hdom := fun n x => K.power_domination C.kernel hK n ν hν x
  induction T with
  | zero => simp [FiniteKernel.power,FiniteKernel.push_identity,hnorm]
  | succ T ih =>
    have h := K.one_step_defect C.kernel C.stochastic
      ((K.power T).push ν) ((C.kernel.power T).push ν)
      ((K.power T).push_nonneg ν hν) (hdom T)
    have hl := hloss ((C.kernel.power T).push ν)
      ((C.kernel.power T).push_nonneg ν hν) (C.power_warm T ν U hwarm)
    have hm := C.power_push_mass T ν
    have hm' := C.power_push_mass (T+1) ν
    rw [FiniteKernel.power_push_succ] at hm'
    rw [FiniteKernel.power_push_succ]
    simp only [hnorm] at hm hm'
    rw [hm,hm'] at h
    push_cast
    linarith

variable (A : X → Prop) (Q : KilledKernel (Outside A)) (hQ : ∀ x y,Q.Q x y=C.P x.val y.val)
noncomputable def cappedTraceKernel (N : ℕ) : FiniteKernel (Inside A) (Inside A) where
  P := C.cappedTrace A Q N
  nonnegative := C.cappedTrace_nonneg A Q N
  substochastic := C.cappedTrace_substochastic A Q hQ N
lemma cappedTrace_power_mass [Nonempty (Inside A)] (N T : ℕ) (hN : 0<N)
    (U : ℝ) (ν : Inside A → ℝ) (hν : ∀ x,0≤ν x) (hnorm : ∑ x,ν x=1)
    (hwarm : ∀ x,ν x≤U*(C.traceChain A Q hQ).π x) :
    1-(∑ x,((C.cappedTraceKernel A Q hQ N).power T).push ν x) ≤
      (T:ℝ)*(U/C.insideMass A/(N:ℝ)) := by
  apply (C.traceChain A Q hQ).capped_power_mass (C.cappedTraceKernel A Q hQ N)
    (C.cappedTrace_le A Q N) ν hν hnorm U _ hwarm
  intro a ha haw
  have h := C.cappedTrace_warm_loss A Q hQ N U a ha haw
  apply (le_div_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).mpr
  simpa only [cappedTraceKernel,mul_comm] using h
end

section
open scoped BigOperators Classical
variable {X : Type*} [sectionInstance81 : Fintype X] (C : FiniteChain X)
lemma pathExpectation_mono (N : ℕ) (x : X) (F G : List X → ℝ) (h : ∀ l,F l≤G l) :
    C.pathExpectation N x F≤C.pathExpectation N x G := by
  induction N generalizing x F G with
  | zero => exact h _
  | succ N ih =>
    apply Finset.sum_le_sum
    intro y _
    exact mul_le_mul_of_nonneg_left (ih y _ _ (fun l => h _)) (C.nonnegative x y)
lemma pathExpectation_finsum {J : Type*} (s : Finset J) (N : ℕ) (x : X) (F : J → List X → ℝ) :
    C.pathExpectation N x (fun l => ∑ j ∈ s,F j l) = ∑ j ∈ s,C.pathExpectation N x (F j) := by
  induction s using Finset.induction_on with
  | empty => simp [C.pathExpectation_const]
  | @insert j s hj ih => simp [Finset.sum_insert,hj,C.pathExpectation_add,ih]
lemma pathExpectation_congr_length (N : ℕ) (x : X) (F G : List X → ℝ)
    (h : ∀ l,l.length=N+1 → F l=G l) : C.pathExpectation N x F=C.pathExpectation N x G := by
  induction N generalizing x F G with
  | zero => exact h [x] rfl
  | succ N ih =>
    apply Finset.sum_congr rfl
    intro y _
    congr 1
    apply ih
    intro l hl
    exact h (x::l) (by simp [hl])
omit sectionInstance81 in
lemma pathSum_center [Fintype X] (G : X → ℝ) (m : ℝ) (l : List X) :
    pathSum (fun x => G x-m) l = pathSum G l-(l.length:ℝ)*m := by
  induction l with
  | nil => simp [pathSum]
  | cons x l ih => simp only [pathSum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]; rw [ih]; ring

noncomputable def pathProbability (ν : X → ℝ) (N : ℕ) (E : List X → Prop) : ℝ :=
  ∑ x,ν x*C.pathExpectation N x (fun l => if E l then 1 else 0)
lemma pathProbability_nonneg (ν : X → ℝ) (hν : ∀ x,0≤ν x) (N : ℕ) (E : List X → Prop) :
    0≤C.pathProbability ν N E := Finset.sum_nonneg (fun x _ => mul_nonneg (hν x)
      (C.pathExpectation_nonneg N x _ (by intro l; split_ifs <;> norm_num)))
lemma pathProbability_mono (ν : X → ℝ) (hν : ∀ x,0≤ν x) (N : ℕ) (E F : List X → Prop)
    (h : ∀ l,E l → F l) : C.pathProbability ν N E≤C.pathProbability ν N F := by
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hν x)
  apply C.pathExpectation_mono
  intro l
  by_cases he : E l
  · simp [he,h l he]
  · simp [he]; split_ifs <;> norm_num
lemma pathProbability_union {J : Type*} [Fintype J] (ν : X → ℝ) (hν : ∀ x,0≤ν x)
    (N : ℕ) (E : J → List X → Prop) :
    C.pathProbability ν N (fun l => ∃ j,E j l) ≤ ∑ j,C.pathProbability ν N (E j) := by
  classical
  have h : ∀ l,(if ∃ j,E j l then (1:ℝ) else 0)≤∑ j,if E j l then 1 else 0 := by
    intro l
    by_cases he : ∃ j,E j l
    · obtain ⟨j,hj⟩ := he
      rw [if_pos ⟨j,hj⟩]
      calc
        (1:ℝ) = (if E j l then 1 else 0) := by simp [hj]
        _ ≤ ∑ j,if E j l then 1 else 0 := Finset.single_le_sum (f := fun j => if E j l then (1:ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    · simp [show ∀ j,¬E j l from fun j hj => he ⟨j,hj⟩]
  unfold pathProbability
  calc
    _ = ∑ x,ν x*C.pathExpectation N x (fun l => if ∃ j,E j l then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      apply C.pathExpectation_congr
      intro l
      split_ifs <;> rfl
    _ ≤ ∑ x,ν x*C.pathExpectation N x (fun l => ∑ j,if E j l then 1 else 0) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (C.pathExpectation_mono N x _ _ h) (hν x))
    _ = _ := by simp_rw [C.pathExpectation_finsum,Finset.mul_sum]; exact Finset.sum_comm

lemma pathProbability_average_error (ν : X → ℝ) (hν : ∀ x,0≤ν x) (G : X → ℝ)
    (m t : ℝ) (ht : 0<t) (N : ℕ) (hN : 0<N) :
    C.pathProbability ν (N-1) (fun l => t < |pathSum G l/(N:ℝ)-m|) ≤
      ((∑ x,ν x*C.squareMoment (fun x => G x-m) N x)/(N:ℝ)^2)/t^2 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hpoint : ∀ l,(if t < |pathSum G l/(N:ℝ)-m| then (1:ℝ) else 0)≤
      (pathSum G l/(N:ℝ)-m)^2/t^2 := by
    intro l
    by_cases he : t < |pathSum G l/(N:ℝ)-m|
    · rw [if_pos he,le_div_iff₀ (sq_pos_of_pos ht)]
      have hh := (sq_lt_sq₀ ht.le (abs_nonneg _)).mpr he
      simpa only [sq_abs,one_mul] using hh.le
    · rw [if_neg he]; positivity
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (C.pathExpectation_mono (N-1) x _ _ hpoint) (hν x))
  change C.pathProbability ν (N-1) _ ≤ _ at h
  have he : ∀ x,C.pathExpectation (N-1) x (fun l => (pathSum G l/(N:ℝ)-m)^2/t^2) =
      C.squareMoment (fun x => G x-m) N x/(N:ℝ)^2/t^2 := by
    intro x
    rw [squareMoment,if_neg (Nat.ne_of_gt hN)]
    have hh : C.pathExpectation (N-1) x (fun l => (pathSum G l/(N:ℝ)-m)^2/t^2) =
        C.pathExpectation (N-1) x (fun l => (1/(N:ℝ)^2/t^2)*(pathSum (fun x => G x-m) l)^2) := by
      apply C.pathExpectation_congr_length
      intro l hl
      have hl' : l.length=N := by omega
      rw [pathSum_center,hl']
      field_simp

    rw [hh,C.pathExpectation_mul]
    ring
  simp_rw [he] at h
  simpa only [← mul_div_assoc,← Finset.sum_div] using h
end

open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X)
lemma variance_le_one (G : X → ℝ) (hG : ∀ x,0≤G x ∧ G x≤1) : C.variance G≤1 := by
  rw [C.variance_formula]
  have h : C.inner G G≤1 := by
    calc
      _ ≤ ∑ x,C.π x*1 := Finset.sum_le_sum (fun x _ => by
        have hx := hG x
        have hh : G x*G x≤1 := by nlinarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (C.positive x).le)
      _ = 1 := by simpa using C.normalized
  nlinarith [sq_nonneg (C.mean G)]

lemma relative_union_bound {J : Type*} [Fintype J]
    (ν : X → ℝ) (hν : ∀ x,0≤ν x) (G : J → X → ℝ)
    (m η v : ℝ) (hm : 0 < m) (hη : 0<η) (hv : 0≤v)
    (hmean : ∀ j,m≤C.mean (G j)) (N : ℕ) (hN : 0<N)
    (hmse : ∀ j,(∑ x,ν x*C.squareMoment (fun x => G j x-C.mean (G j)) N x)/(N:ℝ)^2≤v) :
    C.pathProbability ν (N-1) (fun l => ∃ j,η*C.mean (G j) <
      |pathSum (G j) l/(N:ℝ)-C.mean (G j)|) ≤ (Fintype.card J:ℝ)*v/(η*m)^2 := by
  calc
    _ ≤ ∑ j,C.pathProbability ν (N-1) (fun l => η*C.mean (G j) <
      |pathSum (G j) l/(N:ℝ)-C.mean (G j)|) := C.pathProbability_union ν hν (N-1) _
    _ ≤ ∑ j,v/(η*m)^2 := by
      apply Finset.sum_le_sum
      intro j _
      have hj : 0<C.mean (G j) := hm.trans_le (hmean j)
      have ht : 0<η*C.mean (G j) := mul_pos hη hj
      have hb := C.pathProbability_average_error ν hν (G j) (C.mean (G j))
        (η*C.mean (G j)) ht N hN
      have hden : (η*m)^2≤(η*C.mean (G j))^2 := by
        exact (sq_le_sq₀ (mul_nonneg hη.le hm.le) ht.le).mpr
          (mul_le_mul_of_nonneg_left (hmean j) hη.le)
      exact hb.trans ((div_le_div_of_nonneg_right (hmse j) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hv (sq_pos_of_pos (mul_pos hη hm)) hden))
    _ = _ := by simp [mul_div_assoc]
end FiniteChain

section PhaseProbability
open scoped BigOperators Classical
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]

theorem metropolisChain_bounded_MSE (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs ≠ [])
    (hcover : pairSupport gs = Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hsig : HasSlotSignature f) (hG : ClassObservable gs G)
    (hbounded : ∀ S,ChainState gs S → 0≤G S ∧ G S≤1)
    (hlower : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p ∈ gs, ∀ r ∈ gs, p ≠ r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (ν : ChainIndex gs → ℝ)
    (hwarm : ∀ S,ν S ≤ (10*(gs.length:ℝ)^2)*chainWeight gs w f S.val/chainTotal gs w f)
    (N : ℕ) (hN : 0 < N) :
    let C := metropolisChain gs hgs hne hcover w f hw hf
    (∑ S,ν S*C.squareMoment (fun S => G S.val-C.mean (fun S => G S.val)) N S)/(N:ℝ)^2 ≤
      40000*(gs.length:ℝ)^8/N := by
  have h := metropolisChain_timeAverage gs hgs hne hcover w f G hw hf hsig hG
    hlower hupper (10*(gs.length:ℝ)^2) (by positivity) ν hwarm N hN
  have hv := (metropolisChain gs hgs hne hcover w f hw hf).variance_le_one
    (fun S => G S.val) (fun S => hbounded S.val S.property)
  rw [metropolisChain_variance] at hv
  dsimp only
  rw [metropolisChain_mean]
  calc
    _ ≤ _ := h
    _ ≤ 2*(10*(gs.length:ℝ)^2)*(2000*(gs.length:ℝ)^6)*1/N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
    _ = _ := by ring

lemma phase_error_arithmetic (n L J N : ℕ) (hn : 0<n) (hJ : J≤2*n^2)
    (η : ℝ) (hη : 0<η)
    (hN : (10:ℝ)^10*(L+1)*n^14/η^2≤N) :
    (J:ℝ)*(40000*(n:ℝ)^8/N)/(η*(1/(20*(n:ℝ)^2)))^2 ≤ 1/(32*(L+1:ℝ)) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL : (0:ℝ)<L+1 := by positivity
  have hN' : (0:ℝ)<N := lt_of_lt_of_le (by positivity) hN
  have hJ' : (J:ℝ)≤2*(n:ℝ)^2 := by exact_mod_cast hJ
  have hh : (10:ℝ)^10*(L+1)*n^14≤(N:ℝ)*η^2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hN
  have hnum : (J:ℝ)*40000*(n:ℝ)^8*(20*(n:ℝ)^2)^2*(32*(L+1:ℝ)) ≤
      (10:ℝ)^10*(L+1)*n^14 := by
    have h := mul_le_mul_of_nonneg_right hJ' (show 0≤40000*(n:ℝ)^8*(20*(n:ℝ)^2)^2*(32*(L+1:ℝ)) by positivity)
    calc
      _ ≤ (2*(n:ℝ)^2)*(40000*(n:ℝ)^8*(20*(n:ℝ)^2)^2*(32*(L+1:ℝ))) := by nlinarith only [h]
      _ = 1024000000*(L+1)*(n:ℝ)^14 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hL.le) (by positivity)
  have hd : (J:ℝ)*(40000*(n:ℝ)^8/N)/(η*(1/(20*(n:ℝ)^2)))^2 =
      (J:ℝ)*40000*(n:ℝ)^8*(20*(n:ℝ)^2)^2/((N:ℝ)*η^2) := by
    field_simp
  rw [hd]
  apply (div_le_div_iff₀ (mul_pos hN' (sq_pos_of_pos hη)) (by positivity)).mpr
  simpa only [one_mul] using hnum.trans hh
end PhaseProbability

section SamplingObservables
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance85 : Fintype Γ] [DecidableEq Γ]
noncomputable def plainObservable (gs : List (Γ × Γ)) (g : Set Γ → ℝ) (S : Set Γ) : ℝ :=
  if PlainState gs S then g S else 0
noncomputable def defectIndicator (gs : List (Γ × Γ)) (p r : Γ × Γ) (S : Set Γ) : ℝ :=
  if DefectState gs p r S then 1 else 0
lemma plainObservable_class (gs : List (Γ × Γ)) (g : Set Γ → ℝ) :
    ClassObservable gs (plainObservable gs g) := by
  intro p r S T hS hT
  simp [plainObservable,hS.not_plain,hT.not_plain]
lemma defectIndicator_class (gs : List (Γ × Γ)) (p r : Γ × Γ) :
    ClassObservable gs (defectIndicator gs p r) := by
  intro p' r' S T hS hT
  have he : DefectState gs p r S ↔ DefectState gs p r T := by
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := hS.unique h
      exact hT
    · intro h
      obtain ⟨rfl,rfl⟩ := hT.unique h
      exact hS
  simp [defectIndicator,he]
lemma plainObservable_mean (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) : chainMean gs w f (plainObservable gs g) =
      slotTotal gs (fun S =>  f S*g S) ∅/chainTotal gs w f := by
  unfold chainMean
  congr 1
  simp only [chainWeight,mul_assoc]
  rw [chain_sum_decomposition,slotTotal_eq_plain_sum gs hgs hcover]
  have hplain : (∑ S with PlainState gs S,f S*plainObservable gs g S)=
      ∑ S with PlainState gs S,f S*g S := by
    apply Finset.sum_congr rfl
    intro S hS
    simp [plainObservable,(Finset.mem_filter.mp hS).2]
  rw [hplain]
  have hdef : ∀ pr ∈ defectTypes gs,(∑ S with DefectState gs pr.1 pr.2 S,f S*plainObservable gs g S)=0 := by
    intro pr hpr
    apply Finset.sum_eq_zero
    intro S hS
    simp [plainObservable,((Finset.mem_filter.mp hS).2).not_plain]
  rw [add_eq_left]
  apply Finset.sum_eq_zero
  intro pr hpr
  rw [hdef pr hpr,mul_zero]
lemma defectIndicator_mean (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (p r : Γ × Γ) (hp : p∈gs) (hr : r∈gs) (hpr : p≠r) :
    chainMean gs w f (defectIndicator gs p r) =
      w p r*slotDefect gs f ∅ p r/chainTotal gs w f := by
  unfold chainMean
  congr 1
  simp only [chainWeight,mul_assoc]
  rw [chain_sum_decomposition,slotDefect_eq_defect_sum gs hgs hcover f p r hp hr hpr]
  have hplain : (∑ S with PlainState gs S,f S*defectIndicator gs p r S)=0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hh : ¬DefectState gs p r S := fun h =>  h.not_plain (Finset.mem_filter.mp hS).2
    simp [defectIndicator,hh]
  rw [hplain,zero_add]
  rw [Finset.sum_eq_single (p,r)]
  · congr 1
    apply Finset.sum_congr rfl
    intro S hS
    simp [defectIndicator,(Finset.mem_filter.mp hS).2]
  · intro pr hm hne
    have he : ∀ S,DefectState gs pr.1 pr.2 S → ¬DefectState gs p r S := by
      intro S hS h
      exact hne (Prod.ext (hS.unique h).1 (hS.unique h).2)
    have hz : (∑ S with DefectState gs pr.1 pr.2 S,f S*defectIndicator gs p r S)=0 := by
      apply Finset.sum_eq_zero
      intro S hS
      simp [defectIndicator,he S (Finset.mem_filter.mp hS).2]
    rw [hz,mul_zero]
  · intro h
    exact (h ((mem_defectTypes gs (p,r)).mpr ⟨hp,hr,hpr⟩)).elim
lemma plain_mass_lower (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hupper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r) :
    1/(5*(gs.length:ℝ)^2) ≤ slotTotal gs f ∅/chainTotal gs w f := by
  have hz := slotTotal_pos gs f hf ∅ hgs
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw
  have hn : (0:ℝ) < gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
  apply (div_le_div_iff₀ (by positivity) hΛ).mpr
  simpa only [one_mul,mul_one,mul_comm] using chainTotal_le gs hgs hne hcover w f hf hupper
lemma defect_mass_lower (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hlower : ∀ p∈gs,∀ r∈gs,p≠r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (p r : Γ × Γ) (hp : p∈gs) (hr : r∈gs) (hpr : p≠r) :
    1/(20*(gs.length:ℝ)^2) ≤ chainMean gs w f (defectIndicator gs p r) := by
  rw [defectIndicator_mean gs hgs hcover w f p r hp hr hpr]
  have hc := slotDefect_pos gs f hf ∅ hgs p r hp hr hpr
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw
  have hwc : slotTotal gs f ∅/4 ≤ w p r*slotDefect gs f ∅ p r := by
    have h := (div_le_iff₀ (show 0 < 4*slotDefect gs f ∅ p r by positivity)).mp (hlower p hp r hr hpr)
    linarith
  calc
    _ = (1/(5*(gs.length:ℝ)^2))/4 := by ring
    _  ≤  (slotTotal gs f ∅/chainTotal gs w f)/4 :=
      div_le_div_of_nonneg_right (plain_mass_lower gs hgs hne hcover w f hw hf hupper) (by norm_num)
    _ = (slotTotal gs f ∅/4)/chainTotal gs w f := by ring
    _  ≤  _ := div_le_div_of_nonneg_right hwc hΛ.le
lemma chainMean_mono (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f G H : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (h : ∀ S,ChainState gs S → G S ≤ H S) : chainMean gs w f G ≤ chainMean gs w f H := by
  apply div_le_div_of_nonneg_right _ (chainTotal_pos gs hgs hcover w f hf hw).le
  apply Finset.sum_le_sum
  intro S hS
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_filter.mp hS).2)
    (mul_nonneg (chainMultiplier_pos gs w hw S).le (hf S).le)
lemma plainObservable_mass_lower (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hg : ∀ S,PlainState gs S → 1/2 ≤ g S)
    (hupper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r) :
    1/(20*(gs.length:ℝ)^2) ≤ chainMean gs w f (plainObservable gs g) := by
  have hm := chainMean_mono gs hgs hcover w f (plainObservable gs (fun _ =>  1/2))
    (plainObservable gs g) hw hf (by intro S hS; unfold plainObservable; split_ifs with hp; exact hg S hp; rfl)
  rw [plainObservable_mean gs hgs hcover] at hm
  have he : slotTotal gs (fun S =>  f S*(1/2)) ∅ = (1/2)*slotTotal gs f ∅ := by
    have hfun : (fun S =>  f S*(1/2)) = fun S =>  (1/2)*f S := by funext S; ring
    rw [hfun]
    exact coeffDerivs_scale _ _ _ _
  rw [he] at hm
  have hl := plain_mass_lower gs hgs hne hcover w f hw hf hupper
  have hn : (0:ℝ) < gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
  have hp : 0 ≤ 1/(5*(gs.length:ℝ)^2) := by positivity
  calc
    _  ≤  (1/(5*(gs.length:ℝ)^2))/2 := by field_simp; norm_num
    _  ≤  (slotTotal gs f ∅/chainTotal gs w f)/2 := div_le_div_of_nonneg_right hl (by norm_num)
    _  ≤  _ := by convert hm using 1 ; ring

abbrev PhaseObservables (gs : List (Γ × Γ)) := Option {pr // pr∈defectTypes gs} ⊕ Unit
lemma phaseObservables_card (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[]) :
    Fintype.card (PhaseObservables gs) ≤ 2*gs.length^2 := by
  have hn := List.length_pos_iff.mpr hne
  have hc : (defectTypes gs).card=gs.length*gs.length-gs.length := by
    rw [defectTypes,Finset.offDiag_card,List.toFinset_card_of_nodup hgs.nodup]
  simp only [PhaseObservables,Fintype.card_sum,Fintype.card_option,Fintype.card_coe,Fintype.card_unit,hc]
  have hh : gs.length ≤ gs.length*gs.length := by nlinarith
  rw [pow_two]
  omega
noncomputable def phaseObservable (gs : List (Γ × Γ)) (g : Set Γ → ℝ) :
    PhaseObservables gs → Set Γ → ℝ
  | .inl none => plainObservable gs (fun _ => 1)
  | .inl (some pr) => defectIndicator gs pr.val.1 pr.val.2
  | .inr _ => plainObservable gs g
lemma phaseObservable_class (gs : List (Γ × Γ)) (g : Set Γ → ℝ) (j : PhaseObservables gs) :
    ClassObservable gs (phaseObservable gs g j) := by
  rcases j with (_ | pr) | u
  · exact plainObservable_class gs _
  · exact defectIndicator_class gs _ _
  · exact plainObservable_class gs _
omit sectionInstance85 in
lemma phaseObservable_bounded [Fintype Γ] (gs : List (Γ × Γ)) (g : Set Γ → ℝ)
    (hg : ∀ S,PlainState gs S → 0 ≤ g S ∧ g S ≤ 1)
    (j : PhaseObservables gs) (S : Set Γ) :
    0 ≤ phaseObservable gs g j S ∧ phaseObservable gs g j S ≤ 1 := by
  rcases j with (_ | pr) | u
  · simp only [phaseObservable,plainObservable]; split_ifs <;> norm_num
  · simp only [phaseObservable,defectIndicator]; split_ifs <;> norm_num
  · simp only [phaseObservable,plainObservable]; split_ifs with h
    · exact hg S h
    · norm_num
lemma phaseObservable_mean_lower (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hg : ∀ S,PlainState gs S → 1/2 ≤ g S)
    (hlower : ∀ p∈gs,∀ r∈gs,p≠r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (j : PhaseObservables gs) :
    1/(20*(gs.length:ℝ)^2) ≤ chainMean gs w f (phaseObservable gs g j) := by
  rcases j with (_ | pr) | u
  · exact plainObservable_mass_lower gs hgs hne hcover w f _ hw hf (by intros; norm_num) hupper
  · obtain ⟨hp,hr,hpr⟩ := (mem_defectTypes gs pr.val).mp pr.property
    exact defect_mass_lower gs hgs hne hcover w f hw hf hlower hupper _ _ hp hr hpr
  · exact plainObservable_mass_lower gs hgs hne hcover w f g hw hf hg hupper

theorem metropolis_phase_failure (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (hw : ∀ p r,0 < w p r) (hf : ∀ S,0 < f S)
    (hsig : HasSlotSignature f) (hg : ∀ S,PlainState gs S → 1/2 ≤ g S ∧ g S ≤ 1)
    (hlower : ∀ p∈gs,∀ r∈gs,p≠r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r)
    (hupper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r)
    (ν : ChainIndex gs → ℝ) (hν : ∀ S,0 ≤ ν S)
    (hwarm : ∀ S,ν S ≤ (10*(gs.length:ℝ)^2)*chainWeight gs w f S.val/chainTotal gs w f)
    (L N : ℕ) (η : ℝ) (hη : 0 < η)
    (hN : (10:ℝ)^10*(L+1)*gs.length^14/η^2 ≤ N) :
    let C := metropolisChain gs hgs hne hcover w f hw hf
    C.pathProbability ν (N-1) (fun l => ∃ j : PhaseObservables gs,
      η*C.mean (fun S => phaseObservable gs g j S.val) <
        |FiniteChain.pathSum (fun S => phaseObservable gs g j S.val) l/(N:ℝ)-
          C.mean (fun S => phaseObservable gs g j S.val)|) ≤ 1/(32*(L+1:ℝ)) := by
  let C := metropolisChain gs hgs hne hcover w f hw hf
  have hn : 0 < gs.length := List.length_pos_iff.mpr hne
  have hn' : (0:ℝ) < gs.length := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hNm : 0 < N := by exact_mod_cast hN'
  have hμ : ∀ j,1/(20*(gs.length:ℝ)^2) ≤ C.mean (fun S => phaseObservable gs g j S.val) := by
    intro j
    rw [metropolisChain_mean]
    exact phaseObservable_mean_lower gs hgs hne hcover w f g hw hf (fun S hS => (hg S hS).1)
      hlower hupper j
  have hb := C.relative_union_bound ν hν (fun j S => phaseObservable gs g j S.val)
    (1/(20*(gs.length:ℝ)^2)) η (40000*(gs.length:ℝ)^8/N) (by positivity) hη (by positivity)
    hμ N hNm (fun j => metropolisChain_bounded_MSE gs hgs hne hcover w f
      (phaseObservable gs g j) hw hf hsig (phaseObservable_class gs g j)
      (fun S _ => phaseObservable_bounded gs g (fun S hS => ⟨by linarith [(hg S hS).1],(hg S hS).2⟩) j S)
      hlower hupper ν hwarm N hNm)
  exact hb.trans (phase_error_arithmetic gs.length L (Fintype.card (PhaseObservables gs)) N hn
    (phaseObservables_card gs hgs hne) η hη hN)
end SamplingObservables

open Set

section PairedReduction
variable {α β : Type*}

lemma sum_eRank (M : Matroid α) (N : Matroid β) :
    (M.sum N).eRank = M.eRank + N.eRank := by
  obtain ⟨B,hB⟩ := M.exists_isBase
  obtain ⟨C,hC⟩ := N.exists_isBase
  have hBC : (M.sum N).IsBase (Sum.inl '' B ∪ Sum.inr '' C) := by
    rw [Matroid.sum_isBase_iff]
    simpa [Set.preimage_image_eq _ Sum.inl_injective,
      Set.preimage_image_eq _ Sum.inr_injective] using And.intro hB hC
  rw [← hBC.encard_eq_eRank, Set.encard_union_eq,
    Set.InjOn.encard_image, Set.InjOn.encard_image,
    hB.encard_eq_eRank, hC.encard_eq_eRank]
  · exact Sum.inr_injective.injOn
  · exact Sum.inl_injective.injOn
  · exact Set.disjoint_image_inl_image_inr

def pairedMatroid (M₁ M₂ : Matroid α) : Matroid (α ⊕ α) := M₁.sum M₂✶

def transversal (A : Set α) : Set (α ⊕ α) := Sum.inl '' A ∪ Sum.inr '' Aᶜ

@[simp] lemma preimage_inl_transversal (A : Set α) :
    Sum.inl ⁻¹' transversal A = A := by
  simp [transversal, Set.preimage_image_eq _ Sum.inl_injective]

@[simp] lemma preimage_inr_transversal (A : Set α) :
    Sum.inr ⁻¹' transversal A = Aᶜ := by
  simp [transversal, 
    Set.preimage_image_eq _ Sum.inr_injective]

lemma transversal_injective : Function.Injective (@transversal α) := by
  intro A B h
  have := congrArg (fun S => Sum.inl ⁻¹' S) h
  simpa using this

lemma paired_ground (M₁ M₂ : Matroid α) (h₁ : M₁.E = Set.univ)
    (h₂ : M₂.E = Set.univ) : (pairedMatroid M₁ M₂).E = Set.univ := by
  ext x
  cases x <;> simp [pairedMatroid, h₁, h₂]

lemma transversal_isBase_iff (M₁ M₂ : Matroid α) (h₂ : M₂.E = Set.univ)
    (A : Set α) :
    (pairedMatroid M₁ M₂).IsBase (transversal A) ↔ M₁.IsBase A ∧ M₂.IsBase A := by
  simp only [pairedMatroid, Matroid.sum_isBase_iff, preimage_inl_transversal,
    preimage_inr_transversal, Matroid.dual_isBase_iff', h₂,
    ← Set.compl_eq_univ_sdiff, compl_compl, Set.subset_univ, and_true]

lemma paired_eRank [Fintype α] (M₁ M₂ : Matroid α) (h₂ : M₂.E = Set.univ)
    (hr : M₁.eRank = M₂.eRank) :
    (pairedMatroid M₁ M₂).eRank = (Fintype.card α : ℕ∞) := by
  rw [pairedMatroid, sum_eRank,hr, M₂.eRank_add_eRank_dual,h₂,
    Set.encard_univ, ENat.card_eq_coe_fintype_card]

lemma transversal_encard [Fintype α] (A : Set α) :
    (transversal A).encard = (Fintype.card α : ℕ∞) := by
  rw [transversal, Set.encard_union_eq,
    Set.InjOn.encard_image, Set.InjOn.encard_image,
    ← Set.encard_union_eq disjoint_compl_right, union_compl_self, Set.encard_univ,
    ENat.card_eq_coe_fintype_card]
  · exact Sum.inr_injective.injOn
  · exact Sum.inl_injective.injOn
  · exact Set.disjoint_image_inl_image_inr

lemma transversal_ncard [Fintype α] (A : Set α) :
    (transversal A).ncard = Fintype.card α := by
  exact_mod_cast (Set.coe_ncard_eq_encard (transversal A)).trans (transversal_encard A)

end PairedReduction

open scoped BigOperators Classical

noncomputable def annealRho (n : ℕ) : ℝ := 1 - 1 / (2 * (n : ℝ))
def annealLength (n b : ℕ) : ℕ := 2*n*(n+b)
noncomputable def annealTolerance (ε : ℝ) (L : ℕ) : ℝ := ε/(32*((L:ℝ)+1))

lemma annealRho_bounds (n : ℕ) (hn : 0<n) : 1/2 ≤ annealRho n ∧ annealRho n < 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold annealRho
  have hh : 0 < 2*(n:ℝ) := by positivity
  constructor
  · have := (div_le_iff₀ hh).mpr (show (1:ℝ) ≤ (1/2)*(2*n) by nlinarith)
    linarith
  · have := div_pos (show (0:ℝ)<1 by norm_num) hh
    linarith
lemma annealRho_pow_lower (n : ℕ) (hn : 0<n) : 1/2 ≤ annealRho n ^ n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := one_add_mul_le_pow (a := -(1/(2*(n:ℝ)))) (by
    have hh := (annealRho_bounds n hn).1
    unfold annealRho at hh
    linarith) n
  have he : 1+(n:ℝ)*(-(1/(2*n))) = 1/2 := by field_simp; ring
  simpa only [he,annealRho,sub_eq_add_neg] using h
lemma annealStep_bounds (n d : ℕ) (hn : 0<n) (hd : d≤n) :
    1/2 ≤ annealRho n ^ d ∧ annealRho n ^ d ≤ 1 := by
  have hr := annealRho_bounds n hn
  have h0 : 0 ≤ annealRho n := by linarith
  exact ⟨(annealRho_pow_lower n hn).trans (pow_le_pow_of_le_one h0 hr.2.le hd),
    pow_le_one₀ h0 hr.2.le⟩

section CoefficientDrift
variable {X : Type*} [Fintype X]

noncomputable def deficiencyPartition (d : X → ℕ) (q : ℝ) : ℝ := ∑ x,q^(d x)
lemma deficiencyPartition_pos [Nonempty X] (d : X → ℕ) (q : ℝ) (hq : 0<q) :
    0 < deficiencyPartition d q := Finset.sum_pos (fun _ _ => pow_pos hq _) Finset.univ_nonempty
lemma coefficient_step (d : X → ℕ) (n : ℕ) (hn : 0<n) (hd : ∀ x,d x≤n)
    (q : ℝ) (hq : 0≤q) :
    deficiencyPartition d q / 2 ≤ deficiencyPartition d (q*annealRho n) ∧
    deficiencyPartition d (q*annealRho n) ≤ deficiencyPartition d q := by
  unfold deficiencyPartition
  simp_rw [mul_pow]
  constructor
  · rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun x _ => by
      have := mul_le_mul_of_nonneg_left (annealStep_bounds n (d x) hn (hd x)).1 (pow_nonneg hq (d x))
      linarith)
  · exact Finset.sum_le_sum (fun x _ => by
      simpa using mul_le_mul_of_nonneg_left (annealStep_bounds n (d x) hn (hd x)).2 (pow_nonneg hq _))
lemma normalized_drift [Nonempty X] (d : X → ℕ) (n : ℕ) (hn : 0<n) (hd : ∀ x,d x≤n)
    (q : ℝ) (hq : 0<q) (x : X) :
    q^(d x)/deficiencyPartition d q ≤
      2*((q*annealRho n)^(d x)/deficiencyPartition d (q*annealRho n)) := by
  have hr := annealRho_bounds n hn
  have hr0 : 0<annealRho n := by linarith
  have hD := deficiencyPartition_pos d q hq
  have hD' := deficiencyPartition_pos d (q*annealRho n) (mul_pos hq hr0)
  have hstep := coefficient_step d n hn hd q hq.le
  have hw := annealStep_bounds n (d x) hn (hd x)
  rw [← mul_div_assoc,div_le_div_iff₀ hD hD']
  rw [mul_pow]
  have hq0 : 0 ≤ q^(d x) := (pow_pos hq _).le
  have h1 := mul_le_mul_of_nonneg_left hstep.2 hq0
  have h2 := mul_le_mul_of_nonneg_right (show q^(d x) ≤ 2*(q^(d x)*annealRho n^(d x)) by nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hw.1)]) hD.le
  exact h1.trans h2
end CoefficientDrift

lemma estimated_ratio_bounds (η p u phat uhat : ℝ) (hη0 : 0≤η) (hη1 : η<1)
    (hp : 0<p) (hu : 0<u)
    (hphat : (1-η)*p ≤ phat ∧ phat ≤ (1+η)*p)
    (huhat : (1-η)*u ≤ uhat ∧ uhat ≤ (1+η)*u) :
    0<phat ∧ (1-η)/(1+η) ≤ (uhat/phat)/(u/p) ∧
      (uhat/phat)/(u/p) ≤ (1+η)/(1-η) := by
  have hp' : 0<phat := lt_of_lt_of_le (mul_pos (by linarith) hp) hphat.1
  have hu' : 0<uhat := lt_of_lt_of_le (mul_pos (by linarith) hu) huhat.1
  refine ⟨hp',?_,?_⟩
  · rw [le_div_iff₀ (div_pos hu hp),div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) hp) hp']
    have h1 := mul_le_mul_of_nonneg_left hphat.2 (mul_nonneg (by linarith : 0≤1-η) hu.le)
    have h2 := mul_le_mul_of_nonneg_right huhat.1 (mul_nonneg (by linarith : 0≤1+η) hp.le)
    nlinarith
  · rw [div_le_iff₀ (div_pos hu hp),div_mul_div_comm,
      div_le_div_iff₀ hp' (mul_pos (by linarith) hp)]
    have h1 := mul_le_mul_of_nonneg_left hphat.1 (mul_nonneg (by linarith : 0≤1+η) hu.le)
    have h2 := mul_le_mul_of_nonneg_right huhat.2 (mul_nonneg (by linarith : 0≤1-η) hp.le)
    nlinarith

lemma ratio_coarse_bounds (η : ℝ) (h0 : 0≤η) (h1 : η≤1/3) :
    1/2 ≤ (1-η)/(1+η) ∧ (1+η)/(1-η) ≤ 2 := by
  constructor
  · rw [le_div_iff₀ (by linarith : 0<1+η)]; linarith
  · rw [div_le_iff₀ (by linarith : 0<1-η)]; linarith

lemma learned_multiplier_good (w p0 pt phat0 phatt ideal nextIdeal η : ℝ)
    (hw : 0<w) (hp0 : 0<p0) (hpt : 0<pt) (_ : 0 < ideal)
    (hidentity : w*(p0/pt)=ideal) (hη0 : 0≤η) (hη1 : η≤1/3)
    (hphat0 : (1-η)*p0≤phat0 ∧ phat0≤(1+η)*p0)
    (hphatt : (1-η)*pt≤phatt ∧ phatt≤(1+η)*pt)
    (hdrift : ideal/2≤nextIdeal ∧ nextIdeal≤2*ideal) :
    nextIdeal/4 ≤ w*(phat0/phatt) ∧ w*(phat0/phatt)≤4*nextIdeal := by
  have hb := estimated_ratio_bounds η pt p0 phatt phat0 hη0 (by linarith) hpt hp0 hphatt hphat0
  have hc := ratio_coarse_bounds η hη0 hη1
  have hl := (le_div_iff₀ (div_pos hp0 hpt)).mp (hc.1.trans hb.2.1)
  have hu := (div_le_iff₀ (div_pos hp0 hpt)).mp (hb.2.2.trans hc.2)
  have hl' := mul_le_mul_of_nonneg_left hl hw.le
  have hu' := mul_le_mul_of_nonneg_left hu hw.le
  have hl'' : ideal/2 ≤ w*(phat0/phatt) := by nlinarith [hidentity]
  have hu'' : w*(phat0/phatt) ≤ 2*ideal := by nlinarith [hidentity]
  constructor <;> linarith

lemma product_ratios (c : ℕ → ℝ) (hc : ∀ j,0 < c j) (L : ℕ) :
    (∏ j ∈ Finset.range L,c (j+1)/c j) = c L/c 0 := by
  induction L with
  | zero => simp [ne_of_gt (hc 0)]
  | succ L ih =>
    rw [Finset.prod_range_succ,ih]
    field_simp [ne_of_gt (hc L),ne_of_gt (hc 0)]

lemma relative_product_lower (a : ℕ → ℝ) (L : ℕ) (η : ℝ) (hη0 : 0≤η) (hη1 : η≤1/2)
    (ha : ∀ j<L,(1-η)/(1+η)≤a j) :
    1-2*(L:ℝ)*η ≤ ∏ j ∈ Finset.range L,a j := by
  have hdiv : 1-2*η ≤ (1-η)/(1+η) := by
    rw [le_div_iff₀ (by linarith : 0<1+η)]
    nlinarith [sq_nonneg η]
  have hp : (1-2*η)^L ≤ ∏ j ∈ Finset.range L,a j := by
    have he : (1-2*η)^L = ∏ _j ∈ Finset.range L,(1-2*η) := by simp
    rw [he]
    apply Finset.prod_le_prod
    · intro j _; linarith
    · intro j hj; exact hdiv.trans (ha j (Finset.mem_range.mp hj))
  have hb := one_add_mul_le_pow (a := -2*η) (by linarith) L
  have he : (1+(-2*η))^L=(1-2*η)^L := by congr 1; ring
  rw [he] at hb
  nlinarith

lemma product_accuracy (a : ℕ → ℝ) (ε : ℝ) (L : ℕ) (hε0 : 0<ε) (hε1 : ε<1)
    (ha : ∀ j<L,(1-annealTolerance ε L)/(1+annealTolerance ε L)≤a j ∧
      a j≤(1+annealTolerance ε L)/(1-annealTolerance ε L)) :
    1-ε/4 ≤ ∏ j ∈ Finset.range L,a j ∧ ∏ j ∈ Finset.range L,a j≤1+ε/4 := by
  let η := annealTolerance ε L
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  have hden : 0<32*((L:ℝ)+1) := by positivity
  have hη0 : 0 < η := div_pos hε0 hden
  have hη1 : η < 1/32 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hη2 : 2*(L:ℝ)*η ≤ ε/16 := by
    dsimp only [η,annealTolerance]
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith
  have hlo := relative_product_lower a L η hη0.le (by linarith) (fun j hj => (ha j hj).1)
  have hap : ∀ j<L,0<a j := by
    intro j hj
    have hh := (ha j hj).1
    exact lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hh
  have hainv : ∀ j<L,(1-η)/(1+η) ≤ (a j)⁻¹ := by
    intro j hj
    rw [inv_eq_one_div,le_div_iff₀ (hap j hj)]
    have hu := (le_div_iff₀ (show 0<1-η by linarith)).mp (ha j hj).2
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<1+η)]
    nlinarith
  have hinv := relative_product_lower (fun j => (a j)⁻¹) L η hη0.le (by linarith) hainv
  rw [Finset.prod_inv_distrib] at hinv
  have hp : 0 < ∏ j ∈ Finset.range L,a j := Finset.prod_pos (fun j hj => hap j (Finset.mem_range.mp hj))
  have hlow : 1-ε/16 ≤ (∏ j ∈ Finset.range L,a j)⁻¹ := by linarith
  have hmul := (le_div_iff₀ hp).mp (show 1-ε/16 ≤ 1/(∏ j ∈ Finset.range L,a j) by simpa only [one_div] using hlow)
  constructor
  · linarith
  · nlinarith [mul_nonneg (show 0≤ε by linarith) (show 0≤1-ε by linarith)]

lemma final_estimate_accuracy (ε Z C Zhat : ℝ) (hε0 : 0<ε) (hε1 : ε<1) (hZ : 0≤Z)
    (hC : Z≤C ∧ C≤(1+ε/10)*Z)
    (hhat : (1-ε/4)*C≤Zhat ∧ Zhat≤(1+ε/4)*C) :
    (1-ε)*Z≤Zhat ∧ Zhat≤(1+ε)*Z := by
  have hl := mul_le_mul_of_nonneg_left hC.1 (show 0≤1-ε/4 by linarith)
  have hu := mul_le_mul_of_nonneg_left hC.2 (show 0≤1+ε/4 by linarith)
  have he : (1+ε/4)*(1+ε/10)≤1+ε := by nlinarith [sq_nonneg ε]
  have he' := mul_le_mul_of_nonneg_right he hZ
  constructor <;> nlinarith [mul_nonneg hε0.le hZ]

section Contamination
variable {X : Type*} [Fintype X]
noncomputable def zeroDeficiencyCount (d : X → ℕ) : ℕ := (Finset.univ.filter (fun x => d x=0)).card
lemma partition_contamination (d : X → ℕ) (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
    (zeroDeficiencyCount d:ℝ) ≤ deficiencyPartition d q ∧
      deficiencyPartition d q ≤ (zeroDeficiencyCount d:ℝ)+(Fintype.card X:ℝ)*q := by
  have hcount : (zeroDeficiencyCount d:ℝ) = ∑ x,if d x=0 then (1:ℝ) else 0 := by
    simp [zeroDeficiencyCount,Finset.sum_boole]
  rw [hcount]
  constructor
  · apply Finset.sum_le_sum
    intro x _
    by_cases h : d x=0
    · simp [h]
    · simp [h,pow_nonneg hq0]
  · have hs : ∀ x,q^(d x) ≤ (if d x=0 then 1 else 0)+q := by
      intro x
      by_cases h : d x=0
      · simp [h,hq0]
      · simp only [h,ite_false,zero_add]
        have hd : 1≤d x := Nat.one_le_iff_ne_zero.mpr h
        simpa using pow_le_pow_of_le_one hq0 hq1 hd
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hs x)
    simpa [deficiencyPartition,Finset.sum_add_distrib] using hh
end Contamination

namespace FiniteExperiment
open scoped BigOperators Classical
variable {X : Type*} [sectionInstance89 : Fintype X]

noncomputable def expect (K : List X → X → ℝ) : ℕ → List X → (List X → ℝ) → ℝ
  | 0,h,φ => φ h
  | t+1,h,φ => ∑ x,K h x*expect K t (h++[x]) φ
noncomputable def mass (K : List X → X → ℝ) (t : ℕ) (h : List X) : ℝ :=
  expect K t h (fun _ => 1)
lemma expect_nonneg (K : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x)
    (φ : List X → ℝ) (hφ : ∀ h,0 ≤ φ h) (t : ℕ) (h : List X) :
    0 ≤ expect K t h φ := by
  induction t generalizing h with
  | zero => exact hφ h
  | succ t ih => exact Finset.sum_nonneg (fun x _ => mul_nonneg (hK h x) (ih _))
lemma expect_mono (K : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x)
    (φ ψ : List X → ℝ) (hh : ∀ h,φ h ≤ ψ h) (t : ℕ) (h : List X) :
    expect K t h φ ≤ expect K t h ψ := by
  induction t generalizing h with
  | zero => exact hh h
  | succ t ih => exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih _) (hK h x))
lemma expect_kernel_mono (K P : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x)
    (hKP : ∀ h x,K h x ≤ P h x) (φ : List X → ℝ) (hφ : ∀ h,0 ≤ φ h)
    (t : ℕ) (h : List X) : expect K t h φ ≤ expect P t h φ := by
  have hP : ∀ h x,0 ≤ P h x := fun h x => (hK h x).trans (hKP h x)
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    exact Finset.sum_le_sum (fun x _ => mul_le_mul (hKP h x) (ih _)
      (expect_nonneg K hK φ hφ t _) (hP h x))
lemma mass_nonneg (K : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x) (t : ℕ) (h : List X) :
    0 ≤ mass K t h := expect_nonneg K hK _ (by intros; norm_num) t h
lemma mass_le_one (K : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x)
    (hrow : ∀ h,∑ x,K h x ≤ 1) (t : ℕ) (h : List X) : mass K t h ≤ 1 := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    change (∑ x,K h x*mass K t (h++[x])) ≤ 1
    calc
      _ ≤ ∑ x,K h x*1 := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih _) (hK h x))
      _ ≤ 1 := by simpa using hrow h

theorem adaptive_success (K : List X → X → ℝ) (Good : List X → Prop)
    (hK : ∀ h x,0 ≤ K h x) (hrow : ∀ h,∑ x,K h x ≤ 1)
    (hsupport : ∀ h,Good h → ∀ x,0<K h x → Good (h++[x]))
    (e : ℝ) (he : 0 ≤ e) (hloss : ∀ h,Good h → 1-e ≤ ∑ x,K h x)
    (t : ℕ) (h : List X) (hh : Good h) : 1-(t:ℝ)*e ≤ mass K t h := by
  induction t generalizing h with
  | zero => simp [mass,expect]
  | succ t ih =>
    have hlocal : ∀ x,K h x*(1-(t:ℝ)*e) ≤ K h x*mass K t (h++[x]) := by
      intro x
      by_cases hz : K h x=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (ih _ (hsupport h hh x (lt_of_le_of_ne (hK h x) (Ne.symm hz)))) (hK h x)
    change 1-((t+1:ℕ):ℝ)*e ≤ ∑ x,K h x*mass K t (h++[x])
    have hs := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hlocal x)
    rw [← Finset.sum_mul] at hs
    have hm := hloss h hh
    have hu := hrow h
    have ht : 0 ≤ (t:ℝ)*e := mul_nonneg (Nat.cast_nonneg _) he
    push_cast
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]

noncomputable def restrict (P : List X → X → ℝ) (Good : List X → Prop) (h : List X) (x : X) : ℝ :=
  if Good (h++[x]) then P h x else 0
omit sectionInstance89 in
lemma restrict_nonneg [Fintype X] (P : List X → X → ℝ) (Good : List X → Prop) (hP : ∀ h x,0 ≤ P h x)
    (h : List X) (x : X) : 0 ≤ restrict P Good h x := by
  unfold restrict; split_ifs; exact hP _ _; rfl
omit sectionInstance89 in
lemma restrict_le [Fintype X] (P : List X → X → ℝ) (Good : List X → Prop) (hP : ∀ h x,0 ≤ P h x)
    (h : List X) (x : X) : restrict P Good h x ≤ P h x := by
  unfold restrict; split_ifs; rfl; exact hP _ _
omit sectionInstance89 in
lemma restrict_support [Fintype X] (P : List X → X → ℝ) (Good : List X → Prop)
    (h : List X) (x : X) (hx : 0<restrict P Good h x) : Good (h++[x]) := by
  by_contra hg
  simp [restrict,hg] at hx
lemma mass_le_good_probability (P : List X → X → ℝ) (Good : List X → Prop)
    (hP : ∀ h x,0 ≤ P h x) (t : ℕ) (h : List X) (hh : Good h) :
    mass (restrict P Good) t h ≤ expect P t h (fun l => if Good l then 1 else 0) := by
  induction t generalizing h with
  | zero => simp [mass,expect,hh]
  | succ t ih =>
    change (∑ x,restrict P Good h x*mass (restrict P Good) t (h++[x])) ≤ _
    apply Finset.sum_le_sum
    intro x _
    by_cases hg : Good (h++[x])
    · simpa only [restrict,if_pos hg] using mul_le_mul_of_nonneg_left (ih _ hg) (hP h x)
    · have hr : restrict P Good h x=0 := by simp [restrict,hg]
      rw [hr,zero_mul]
      exact mul_nonneg (hP h x) (expect_nonneg P hP _ (by intro l; split_ifs <;> norm_num) t _)

theorem good_probability (P : List X → X → ℝ) (Good : List X → Prop)
    (hP : ∀ h x,0 ≤ P h x) (hrow : ∀ h,∑ x,P h x ≤ 1)
    (e : ℝ) (he : 0 ≤ e)
    (hstep : ∀ h,Good h → 1-e ≤ ∑ x,restrict P Good h x)
    (t : ℕ) (h : List X) (hh : Good h) :
    1-(t:ℝ)*e ≤ expect P t h (fun l => if Good l then 1 else 0) := by
  have hb := adaptive_success (restrict P Good) Good (restrict_nonneg P Good hP)
    (fun h => (Finset.sum_le_sum (fun x _ => restrict_le P Good hP h x)).trans (hrow h))
    (fun h _ x hx => restrict_support P Good h x hx) e he hstep t h hh
  exact hb.trans (mass_le_good_probability P Good hP t h hh)
end FiniteExperiment
section PairedSlots
open scoped BigOperators Classical
variable {α : Type*} [sectionInstance90 : Fintype α] [sectionInstance91 : DecidableEq α]
def slotPair (i : α) : (α ⊕ α) × (α ⊕ α) := (Sum.inl i,Sum.inr i)
def pairedSlots (n : ℕ) : List ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
  (List.finRange n).map slotPair
omit sectionInstance90 sectionInstance91 in
lemma slotPairList_fresh [Fintype α] [DecidableEq α] (l : List α) (hl : l.Nodup) (B : Set (α ⊕ α))
    (hB : ∀ i ∈ l,Sum.inl i ∉ B ∧ Sum.inr i ∉ B) : SlotsFresh (l.map slotPair) B := by
  induction l generalizing B with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    refine ⟨by simp [slotPair],(hB a (by simp)).1,(hB a (by simp)).2,?_⟩
    apply ih hl
    intro i hi
    have hn : i ≠ a := fun he => ha (he ▸ hi)
    have hb := hB i (by simp [hi])
    simpa [slotPair,hn] using hb
lemma pairedSlots_fresh (n : ℕ) : SlotsFresh (pairedSlots n) ∅ :=
  slotPairList_fresh _ (List.nodup_finRange n) ∅ (by intros; simp)
@[simp] lemma pairedSlots_length (n : ℕ) : (pairedSlots n).length = n := by simp [pairedSlots]
lemma pairedSlots_ne_nil (n : ℕ) (hn : 0<n) : pairedSlots n ≠ [] := by
  intro h; have hh := congrArg List.length h
  simp only [pairedSlots_length,List.length_nil] at hh
  omega
lemma pairedSlots_cover (n : ℕ) : pairSupport (pairedSlots n) = Set.univ := by
  ext x
  simp only [pairSupport,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
  cases x with
  | inl i => exact ⟨slotPair i,by simp [pairedSlots],Or.inl rfl⟩
  | inr i => exact ⟨slotPair i,by simp [pairedSlots],Or.inr rfl⟩
lemma pairedSlots_plain (n : ℕ) (S : Set (Fin n ⊕ Fin n)) :
    PlainState (pairedSlots n) S ↔ ∀ i, (Sum.inl i ∈ S ↔ Sum.inr i ∉ S) := by
  simp only [PlainState,pairedSlots,List.mem_map,forall_exists_index,and_imp]
  constructor
  · intro h i
    have hh := h (slotPair i) i (by simp) rfl
    simp only [PairSingle,slotPair] at hh
    tauto
  · intro h p i hi he
    subst p
    have hh := h i
    simp only [PairSingle,slotPair]
    tauto
lemma transversal_plain (n : ℕ) (A : Set (Fin n)) : PlainState (pairedSlots n) (transversal A) := by
  rw [pairedSlots_plain]
  intro i
  have hl : Sum.inl i ∈ transversal A ↔ i ∈ A := by
    change i ∈ Sum.inl ⁻¹' transversal A ↔ _
    rw [preimage_inl_transversal]
  have hr : Sum.inr i ∈ transversal A ↔ i ∉ A := by
    change i ∈ Sum.inr ⁻¹' transversal A ↔ _
    rw [preimage_inr_transversal]; rfl
  rw [hl,hr,not_not]
lemma plain_eq_transversal (n : ℕ) (S : Set (Fin n ⊕ Fin n)) (hS : PlainState (pairedSlots n) S) :
    S = transversal (Sum.inl ⁻¹' S) := by
  rw [pairedSlots_plain] at hS
  ext x
  cases x with
  | inl i =>
    change i ∈ Sum.inl ⁻¹' S ↔ i ∈ Sum.inl ⁻¹' transversal (Sum.inl ⁻¹' S)
    rw [preimage_inl_transversal]
  | inr i =>
    change Sum.inr i ∈ S ↔ i ∈ Sum.inr ⁻¹' transversal (Sum.inl ⁻¹' S)
    rw [preimage_inr_transversal]
    change Sum.inr i ∈ S ↔ Sum.inl i ∉ S
    have hh := hS i
    tauto
noncomputable def plainEquivSubsets (n : ℕ) :
    {S : Set (Fin n ⊕ Fin n) // PlainState (pairedSlots n) S} ≃ Set (Fin n) where
  toFun S := Sum.inl ⁻¹' S.val
  invFun A := ⟨transversal A,transversal_plain n A⟩
  left_inv S := Subtype.ext (plain_eq_transversal n S.val S.property).symm
  right_inv A := preimage_inl_transversal A
lemma pairedPlain_card (n : ℕ) : Fintype.card {S : Set (Fin n ⊕ Fin n) // PlainState (pairedSlots n) S} = 2^n := by
  rw [Fintype.card_congr (plainEquivSubsets n),Fintype.card_set,Fintype.card_fin]
end PairedSlots
open scoped BigOperators Classical
noncomputable def subsetDeficiency {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (A : Set (Fin n)) : ℕ :=
  n-((pairedMatroid M₁ M₂).eRk (transversal A)).toNat
lemma subsetDeficiency_zero {n : ℕ} (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (A : Set (Fin n)) :
    subsetDeficiency M₁ M₂ A=0 ↔ M₁.IsBase A ∧ M₂.IsBase A := by
  have hR : (pairedMatroid M₁ M₂).eRank=(n:ℕ∞) := by simpa using paired_eRank M₁ M₂ hE₂ hr
  have hk : ((pairedMatroid M₁ M₂).eRk (transversal A)).toNat≤n :=
    ENat.toNat_le_of_le_natCast (by rw [← hR]; exact Matroid.eRk_le_eRank _ _)
  rw [← transversal_isBase_iff M₁ M₂ hE₂ A]
  constructor
  · intro hd
    have hn : ((pairedMatroid M₁ M₂).eRk (transversal A)).toNat=n := by unfold subsetDeficiency at hd; omega
    have he : (pairedMatroid M₁ M₂).eRk (transversal A)=(n:ℕ∞) := by
      calc
        _ = (((pairedMatroid M₁ M₂).eRk (transversal A)).toNat:ℕ∞) :=
          (ENat.natCast_toNat (Matroid.isRkFinite_set _ _).eRk_lt_top.ne).symm
        _ = _ := congrArg (fun k : ℕ => (k:ℕ∞)) hn
    have hi : (pairedMatroid M₁ M₂).Indep (transversal A) := by
      apply (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
      rw [he,transversal_encard,Fintype.card_fin]
    exact hi.isBase_of_eRk_ge (Set.toFinite _) (by rw [he,hR])
  · intro h
    unfold subsetDeficiency
    rw [h.eRk_eq_eRank,hR,ENat.toNat_natCast,Nat.sub_self]

noncomputable def commonSetFinsetEquiv {n : ℕ} (M₁ M₂ : Matroid (Fin n)) :
    {A : Set (Fin n) // M₁.IsBase A ∧ M₂.IsBase A} ≃
    {A : Finset (Fin n) // M₁.IsBase (A:Set (Fin n)) ∧ M₂.IsBase (A:Set (Fin n))} where
  toFun A := ⟨A.val.toFinset,by simpa only [Set.coe_toFinset] using A.property⟩
  invFun A := ⟨(A.val:Set (Fin n)),A.property⟩
  left_inv A := by apply Subtype.ext; exact Set.coe_toFinset _
  right_inv A := by apply Subtype.ext; simp
lemma zeroDeficiency_eq_commonBaseCount {n : ℕ} (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) :
    zeroDeficiencyCount (subsetDeficiency M₁ M₂)=commonBaseCount M₁ M₂ := by
  have hp : (fun A => subsetDeficiency M₁ M₂ A=0) = (fun A => M₁.IsBase A ∧ M₂.IsBase A) :=
    funext (fun A => propext (subsetDeficiency_zero M₁ M₂ hE₂ hr A))
  unfold zeroDeficiencyCount commonBaseCount
  rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
  calc
    _ = Nat.card {A : Set (Fin n) // M₁.IsBase A ∧ M₂.IsBase A} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun A => subsetDeficiency_zero M₁ M₂ hE₂ hr A))
    _ = _ := Nat.card_congr (commonSetFinsetEquiv M₁ M₂)

lemma plainPartition_eq_subsets {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (q : ℝ) :
    slotTotal (pairedSlots n) (matroidWeight (pairedMatroid M₁ M₂) n q) ∅ =
      deficiencyPartition (subsetDeficiency M₁ M₂) q := by
  rw [slotTotal_eq_plain_sum (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n)]
  rw [Finset.sum_subtype (p := PlainState (pairedSlots n)) _ (by intro S; simp)]
  unfold deficiencyPartition
  apply Fintype.sum_equiv (plainEquivSubsets n)
  intro S
  change q^(n-((pairedMatroid M₁ M₂).eRk S.val).toNat)=
    q^(n-((pairedMatroid M₁ M₂).eRk (transversal (Sum.inl ⁻¹' S.val))).toNat)
  rw [← plain_eq_transversal n S.val S.property]

theorem paired_partition_contamination {n : ℕ} (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
    (commonBaseCount M₁ M₂:ℝ) ≤ slotTotal (pairedSlots n) (matroidWeight (pairedMatroid M₁ M₂) n q) ∅ ∧
      slotTotal (pairedSlots n) (matroidWeight (pairedMatroid M₁ M₂) n q) ∅ ≤
        (commonBaseCount M₁ M₂:ℝ)+(2:ℝ)^n*q := by
  have h := partition_contamination (subsetDeficiency M₁ M₂) q hq0 hq1
  rw [zeroDeficiency_eq_commonBaseCount M₁ M₂ hE₂ hr,Fintype.card_set,Fintype.card_fin] at h
  rw [plainPartition_eq_subsets]
  exact_mod_cast h
open scoped BigOperators Classical
lemma annealRho_pow_upper (n : ℕ) (hn : 0<n) : annealRho n^(2*n)≤1/2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr0 : 0≤annealRho n := le_trans (by norm_num) (annealRho_bounds n hn).1
  have he : annealRho n≤Real.exp (-1/(2*(n:ℝ))) := by
    have h := Real.add_one_le_exp (-1/(2*(n:ℝ)))
    unfold annealRho
    convert h using 1 ; ring
  calc
    _ ≤ (Real.exp (-1/(2*(n:ℝ))))^(2*n) := pow_le_pow_left₀ hr0 he _
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    _ ≤ 1/2 := by
      rw [Real.exp_neg]
      have h2 : (2:ℝ)≤Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2
lemma anneal_final_bounds (n b : ℕ) (hn : 0<n) :
    (1/2:ℝ)^annealLength n b≤annealRho n^annealLength n b ∧
      annealRho n^annealLength n b≤(1/2:ℝ)^(n+b) := by
  constructor
  · exact pow_le_pow_left₀ (by norm_num) (annealRho_bounds n hn).1 _
  · unfold annealLength
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (le_trans (by norm_num) (annealRho_bounds n hn).1) _)
      (annealRho_pow_upper n hn) _
lemma anneal_final_contamination (n b : ℕ) (hn : 0<n) (ε : ℝ) (hb : (1/2:ℝ)^b≤ε/10) :
    (2:ℝ)^n*(annealRho n^annealLength n b)≤ε/10 := by
  calc
    _ ≤ (2:ℝ)^n*((1/2:ℝ)^(n+b)) := mul_le_mul_of_nonneg_left (anneal_final_bounds n b hn).2 (by positivity)
    _ = (1/2:ℝ)^b := by rw [pow_add,← mul_assoc,← mul_pow]; norm_num
    _ ≤ _ := hb
lemma partition_le_card {X : Type*} [Fintype X] (d : X → ℕ) (q : ℝ) (hq0 : 0≤q) (hq1 : q≤1) :
    deficiencyPartition d q≤Fintype.card X := by
  calc
    _ ≤ ∑ _ : X,(1:ℝ) := Finset.sum_le_sum (fun x _ => pow_le_one₀ hq0 hq1)
    _ = _ := by simp

lemma anneal_minimum_mass {X : Type*} [Fintype X] [Nonempty X]
    (n L j : ℕ) (hn : 0<n) (hj : j≤L) (hcard : Fintype.card X=2^n)
    (d : X → ℕ) (hd : ∀ x,d x≤n) (x : X) :
    (1/2:ℝ)^(n*(L+1))≤(annealRho n^j)^(d x)/deficiencyPartition d (annealRho n^j) := by
  have hr := annealRho_bounds n hn
  have hr0 : 0<annealRho n := lt_of_lt_of_le (by norm_num) hr.1
  have hq0 : 0<annealRho n^j := pow_pos hr0 _
  have hq1 : annealRho n^j≤1 := pow_le_one₀ hr0.le hr.2.le
  have hf : (1/2:ℝ)^(n*L)≤(annealRho n^j)^(d x) := by
    calc
      _ = ((1/2:ℝ)^L)^n := by simp only [← pow_mul,Nat.mul_comm]
      _ ≤ (annealRho n^L)^n := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by norm_num) hr.1 L) _
      _ ≤ (annealRho n^j)^n := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_of_le_one hr0.le hr.2.le hj) _
      _ ≤ _ := pow_le_pow_of_le_one hq0.le hq1 (hd x)
  have hZ := deficiencyPartition_pos d _ hq0
  calc
    _ = ((1/2:ℝ)^(n*L))/(2:ℝ)^n := by
      rw [Nat.mul_add,Nat.mul_one,pow_add]
      simp [inv_pow,div_eq_mul_inv]
    _ ≤ ((annealRho n^j)^(d x))/(2:ℝ)^n := div_le_div_of_nonneg_right hf (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hZ (by
      have h := partition_le_card d (annealRho n^j) hq0.le hq1
      rw [hcard] at h
      exact_mod_cast h)
namespace FiniteChain
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X)
lemma kernel_power_action (k : ℕ) (f : X → ℝ) (x : X) :
    ∑ y,(C.kernel.power k).P x y*f y=C.iterate k f x := by
  induction k generalizing f with
  | zero => simp [FiniteKernel.power,FiniteKernel.identity]
  | succ k ih =>
    change (∑ y,(∑ z,(C.kernel.power k).P x z*C.P z y)*f y)=_
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ z,(C.kernel.power k).P x z*C.apply f z)=_
    rw [ih]
    exact congrFun (Function.iterate_succ_apply C.apply k f).symm x
lemma kernel_power_density (k : ℕ) (x y : X) :
    (C.kernel.power k).P x y/C.π y=C.iterate k (C.pointDensity y) x := by
  rw [← C.kernel_power_action]
  simp [pointDensity,div_eq_mul_inv]
lemma kernel_point_mixing (K m : ℝ) (hK : 1≤K) (hm : 0 < m) (hπ : ∀ x,m≤C.π x)
    (hp : ∀ f : X → ℝ,C.variance f≤K*C.energy f) (k : ℕ) (x y : X) :
    |(C.kernel.power k).P x y/C.π y-1|≤Real.exp (-(k:ℝ)/K)/m := by
  rw [C.kernel_power_density]
  exact C.point_mixing_exp K m hK hm hπ hp k x y

lemma kernel_power_warm_any (K m e : ℝ) (hK : 1≤K) (hm : 0 < m)
    (hπ : ∀ x,m≤C.π x) (hp : ∀ f : X → ℝ,C.variance f≤K*C.energy f)
    (k : ℕ) (he : Real.exp (-(k:ℝ)/K)/m≤e) (he' : 0≤1+e)
    (ν : X → ℝ) (hν : ∀ x,0≤ν x) (hnorm : ∑ x,ν x≤1) (y : X) :
    (C.kernel.power k).push ν y≤(1+e)*C.π y := by
  have hrow : ∀ x,(C.kernel.power k).P x y≤(1+e)*C.π y := by
    intro x
    have h := (le_abs_self _).trans ((C.kernel_point_mixing K m hK hm hπ hp k x y).trans he)
    apply (div_le_iff₀ (C.positive y)).mp
    linarith
  calc
    _ ≤ ∑ x,ν x*((1+e)*C.π y) := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hrow x) (hν x))
    _ = (∑ x,ν x)*((1+e)*C.π y) := by rw [Finset.sum_mul]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hnorm (mul_nonneg he' (C.positive y).le)
end FiniteChain

namespace Annealing

lemma restart_exponential (n L : ℕ) (hn : 0<n) :
    Real.exp (-((20*n^4*(n*(L+1)+2):ℕ):ℝ)/(18*(n:ℝ)^4)) /
      ((2:ℝ)^(-((n*(L+1):ℕ):ℤ))) ≤ 1/2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have h2 : (2:ℝ)≤Real.exp 1 := by nlinarith [Real.add_one_le_exp (1:ℝ)]
  have hpow : (2:ℝ)^(n*(L+1))≤Real.exp ((n*(L+1):ℕ):ℝ) := by
    calc
      _ ≤ (Real.exp 1)^(n*(L+1)) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul]; simp
  rw [zpow_neg,zpow_natCast,div_inv_eq_mul]
  calc
    _ ≤ Real.exp (-((20*n^4*(n*(L+1)+2):ℕ):ℝ)/(18*(n:ℝ)^4))*
        Real.exp ((n*(L+1):ℕ):ℝ) := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
    _ = Real.exp (-((20*n^4*(n*(L+1)+2):ℕ):ℝ)/(18*(n:ℝ)^4)+((n*(L+1):ℕ):ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.mpr
      have heq : -((20*n^4*(n*(L+1)+2):ℕ):ℝ)/(18*(n:ℝ)^4) =
          -(10/9)*((n:ℝ)*(L+1)+2) := by
        push_cast
        field_simp
        ; ring
      rw [heq]
      push_cast
      nlinarith [show 0≤(n:ℝ)*(L+1) by positivity]
    _ ≤ 1/2 := by rw [Real.exp_neg]; simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) h2
end Annealing
section ActualAnnealing
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance93 : Fintype Γ] [sectionInstance94 : DecidableEq Γ]
lemma slotTotal_mono (ps : List (Γ × Γ)) (f g : Set Γ → ℝ)
    (h : ∀ S,f S ≤ g S) (A : Set Γ) : slotTotal ps f A ≤ slotTotal ps g A := by
  induction ps generalizing A with
  | nil => exact h A
  | cons p ps ih =>
    change coeffDeriv (pairDirection p) (slotTotal ps f) A ≤ coeffDeriv (pairDirection p) (slotTotal ps g) A
    unfold coeffDeriv
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · rfl
    · exact mul_le_mul_of_nonneg_left (ih _) (slotDirection_nonneg _ _)
lemma slotTotal_scale (ps : List (Γ × Γ)) (f : Set Γ → ℝ) (c : ℝ) (A : Set Γ) :
    slotTotal ps (fun S => c*f S) A=c*slotTotal ps f A := coeffDerivs_scale _ _ _ _
noncomputable def annealWeight (M : Matroid Γ) (n j : ℕ) : Set Γ → ℝ :=
  matroidWeight M n (annealRho n^j)
lemma annealWeight_pos (M : Matroid Γ) (n j : ℕ) (hn : 0<n) (S : Set Γ) :
    0<annealWeight M n j S :=
  matroidWeight_pos M n _ (pow_pos (lt_of_lt_of_le (by norm_num) (annealRho_bounds n hn).1) _) S
omit sectionInstance93 sectionInstance94 in
lemma annealWeight_step [Fintype Γ] [DecidableEq Γ] (M : Matroid Γ) (n j : ℕ) (_ : 0<n) (S : Set Γ) :
    annealWeight M n (j+1) S=annealWeight M n j S*annealRho n^(n-(M.eRk S).toNat) := by
  unfold annealWeight matroidWeight
  rw [pow_succ,mul_pow]
lemma annealWeight_drift (M : Matroid Γ) (n j : ℕ) (hn : 0<n) (S : Set Γ) :
    (1/2)*annealWeight M n j S ≤ annealWeight M n (j+1) S ∧
      annealWeight M n (j+1) S ≤ annealWeight M n j S := by
  rw [annealWeight_step M n j hn]
  have h := annealStep_bounds n (n-(M.eRk S).toNat) hn (Nat.sub_le _ _)
  have hp := (annealWeight_pos M n j hn S).le
  constructor
  · nlinarith [mul_nonneg hp (sub_nonneg.mpr h.1)]
  · nlinarith [mul_nonneg hp (sub_nonneg.mpr h.2)]
lemma anneal_slot_drift (ps : List (Γ × Γ)) (M : Matroid Γ) (n j : ℕ) (hn : 0<n) (A : Set Γ) :
    (1/2)*slotTotal ps (annealWeight M n j) A ≤ slotTotal ps (annealWeight M n (j+1)) A ∧
      slotTotal ps (annealWeight M n (j+1)) A ≤ slotTotal ps (annealWeight M n j) A := by
  constructor
  · rw [← slotTotal_scale]
    exact slotTotal_mono _ _ _ (fun S => (annealWeight_drift M n j hn S).1) _
  · exact slotTotal_mono _ _ _ (fun S => (annealWeight_drift M n j hn S).2) _
lemma anneal_ideal_drift (ps : List (Γ × Γ)) (hps : SlotsFresh ps ∅)
    (M : Matroid Γ) (n j : ℕ) (hn : 0<n) (p r : Γ × Γ)
    (hp : p∈ps) (hr : r∈ps) (hpr : p≠r) :
    (slotTotal ps (annealWeight M n j) ∅/slotDefect ps (annealWeight M n j) ∅ p r)/2  ≤
      slotTotal ps (annealWeight M n (j+1)) ∅/slotDefect ps (annealWeight M n (j+1)) ∅ p r ∧
    slotTotal ps (annealWeight M n (j+1)) ∅/slotDefect ps (annealWeight M n (j+1)) ∅ p r  ≤
      2*(slotTotal ps (annealWeight M n j) ∅/slotDefect ps (annealWeight M n j) ∅ p r) := by
  have h0 := slotTotal_pos ps _ (annealWeight_pos M n j hn) ∅ hps
  have h1 := slotTotal_pos ps _ (annealWeight_pos M n (j+1) hn) ∅ hps
  have hd0 := slotDefect_pos ps _ (annealWeight_pos M n j hn) ∅ hps p r hp hr hpr
  have hd1 := slotDefect_pos ps _ (annealWeight_pos M n (j+1) hn) ∅ hps p r hp hr hpr
  have ha := anneal_slot_drift ps M n j hn ∅
  have hb := anneal_slot_drift ((ps.erase p).erase r) M n j hn (insert r.1 (insert r.2 ∅))
  change (1/2)*slotDefect ps (annealWeight M n j) ∅ p r ≤ slotDefect ps (annealWeight M n (j+1)) ∅ p r ∧ slotDefect ps (annealWeight M n (j+1)) ∅ p r ≤ slotDefect ps (annealWeight M n j) ∅ p r at hb
  constructor
  · rw [div_div,div_le_div_iff₀ (mul_pos hd0 (by norm_num)) hd1]
    nlinarith [mul_nonneg h0.le (sub_nonneg.mpr hb.2),mul_nonneg hd0.le (sub_nonneg.mpr ha.1)]
  · rw [← mul_div_assoc,div_le_div_iff₀ hd1 hd0]
    nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr ha.2),mul_nonneg h0.le (sub_nonneg.mpr hb.1)]

structure GoodMultipliers (gs : List (Γ × Γ)) (f : Set Γ → ℝ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) : Prop where
  positive : ∀ p r,0<w p r
  lower : ∀ p∈gs,∀ r∈gs,p≠r → slotTotal gs f ∅/(4*slotDefect gs f ∅ p r) ≤ w p r
  upper : ∀ p∈gs,∀ r∈gs,p≠r → w p r ≤ 4*slotTotal gs f ∅/slotDefect gs f ∅ p r

lemma anneal_ratio_mean (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (M : Matroid Γ) (n j : ℕ) (hn : 0<n)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) :
    chainMean gs w (annealWeight M n j)
      (plainObservable gs (fun S => annealRho n^(n-(M.eRk S).toNat))) =
      slotTotal gs (annealWeight M n (j+1)) ∅/chainTotal gs w (annealWeight M n j) := by
  rw [plainObservable_mean gs hgs hcover]
  congr 2
  funext S
  exact (annealWeight_step M n j hn S).symm
lemma plain_probability_mean (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (f : Set Γ → ℝ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) :
    chainMean gs w f (plainObservable gs (fun _ => 1))=slotTotal gs f ∅/chainTotal gs w f := by
  rw [plainObservable_mean gs hgs hcover]
  simp
lemma weight_mean_identity (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (f : Set Γ → ℝ) (hf : ∀ S,0<f S)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ p r,0<w p r)
    (p r : Γ × Γ) (hp : p∈gs) (hr : r∈gs) (hpr : p≠r) :
    w p r*(chainMean gs w f (plainObservable gs (fun _ => 1))/
      chainMean gs w f (defectIndicator gs p r))=slotTotal gs f ∅/slotDefect gs f ∅ p r := by
  rw [plain_probability_mean gs hgs hcover,defectIndicator_mean gs hgs hcover _ _ p r hp hr hpr]
  field_simp [(chainTotal_pos gs hgs hcover w f hf hw).ne',(hw p r).ne']

lemma plainIndex_card (n : ℕ) : Fintype.card (PlainIndex (pairedSlots n))=2^n := by
  let e : PlainIndex (pairedSlots n) ≃ {S : Set (Fin n ⊕ Fin n) // PlainState (pairedSlots n) S} :=
    { toFun := fun S => ⟨S.val.val,S.property⟩
      invFun := fun S => ⟨⟨S.val,Or.inl S.property⟩,S.property⟩
      left_inv := by intro S; rfl
      right_inv := by intro S; rfl }
  rw [Fintype.card_congr e,pairedPlain_card]
lemma anneal_plainPartition (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (M : Matroid Γ) (n j : ℕ) :
    slotTotal gs (annealWeight M n j) ∅=
      deficiencyPartition (fun S : PlainIndex gs => n-(M.eRk S.val.val).toNat) (annealRho n^j) := by
  rw [slotTotal_eq_plain_sum gs hgs hcover]
  symm
  exact plainIndex_sum gs (annealWeight M n j)
lemma actual_trace_minimum (n L j : ℕ) (hn : 0<n) (hj : j ≤ L) (M : Matroid (Fin n ⊕ Fin n))
    (w : ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
    (hw : ∀ p r,0<w p r) (S : PlainIndex (pairedSlots n)) :
    (1/2:ℝ)^(n*(L+1))  ≤
      (metropolisTrace (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
        w (annealWeight M n j) hw (annealWeight_pos M n j hn)).π S := by
  let := plainIndex_nonempty (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n)
  rw [metropolisTrace_pi,anneal_plainPartition _ (pairedSlots_fresh n) (pairedSlots_cover n)]
  exact anneal_minimum_mass n L j hn hj (plainIndex_card n) (fun S : PlainIndex (pairedSlots n) => n-(M.eRk S.val.val).toNat) (fun _ => Nat.sub_le _ _) S
lemma slotTotal_one (ps : List (Γ × Γ)) (A : Set Γ) (hps : SlotsFresh ps A) :
    slotTotal ps (fun _ => 1) A=(2:ℝ)^ps.length := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
    rw [slotTotal_cons p ps _ A hps.1 hps.2.1 hps.2.2.1]
    have hleft : SlotsFresh ps (insert p.1 A) := hps.2.2.2.mono (by intro i hi; simp only [Set.mem_insert_iff] at hi ⊢; tauto)
    have hright : SlotsFresh ps (insert p.2 A) := hps.2.2.2.mono (by intro i hi; simp only [Set.mem_insert_iff] at hi ⊢; tauto)
    rw [ih _ hleft,ih _ hright,List.length_cons,pow_succ]
    ring
lemma initial_ideal (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (p r : Γ × Γ)
    (hp : p∈gs) (hr : r∈gs) (hpr : p≠r) :
    slotTotal gs (fun _ => 1) ∅/slotDefect gs (fun _ => 1) ∅ p r=4 := by
  have hperm := slots_perm_two hp hr hpr
  have hh := (SlotsFresh.perm hperm ∅).mp hgs
  have hrest : SlotsFresh ((gs.erase p).erase r) (insert r.1 (insert r.2 ∅)) :=
    hh.2.2.2.2.2.2.mono (by intro i hi; simp only [Set.mem_insert_iff] at hi ⊢; tauto)
  have hlen := List.Perm.length_eq hperm
  simp only [List.length_cons] at hlen
  rw [slotTotal_one _ _ hgs,slotDefect,slotTotal_one _ _ hrest,hlen,pow_succ,pow_succ]
  have hp : (2:ℝ)^((gs.erase p).erase r).length≠0 := by positivity
  field_simp
  ; ring
lemma initial_good (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (M : Matroid Γ) (n : ℕ) :
    GoodMultipliers gs (annealWeight M n 0) (fun _ _ => 4) := by
  have he : annealWeight M n 0=(fun _ => 1) := by funext S; simp [annealWeight,matroidWeight]
  rw [he]
  refine ⟨by intros; norm_num,?_,?_⟩
  · intro p hp r hr hpr
    rw [mul_comm (4:ℝ),← div_div,initial_ideal gs hgs p r hp hr hpr]
    norm_num
  · intro p hp r hr hpr
    rw [mul_div_assoc,initial_ideal gs hgs p r hp hr hpr]
    norm_num

noncomputable def empirical (H : Set Γ → ℝ) (l : List (Set Γ)) : ℝ :=
  (l.map H).sum/(l.length:ℝ)
noncomputable def learnedMultipliers (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (l : List (Set Γ)) (p r : Γ × Γ) : ℝ :=
  if p∈gs ∧ r∈gs ∧ p≠r then
    w p r*(empirical (plainObservable gs (fun _ => 1)) l/empirical (defectIndicator gs p r) l)
  else w p r
noncomputable def empiricalRatio (gs : List (Γ × Γ)) (g : Set Γ → ℝ) (l : List (Set Γ)) : ℝ :=
  empirical (plainObservable gs g) l/empirical (plainObservable gs (fun _ => 1)) l

def AccuratePhase (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (η : ℝ) (l : List (Set Γ)) : Prop :=
  ∀ j : PhaseObservables gs,
    |empirical (phaseObservable gs g j) l-chainMean gs w f (phaseObservable gs g j)| ≤
      η*chainMean gs w f (phaseObservable gs g j)
lemma relative_error_bounds (x m η : ℝ) (h : |x-m| ≤ η*m) :
    (1-η)*m ≤ x ∧ x ≤ (1+η)*m := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  constructor <;> nlinarith
lemma accurate_plain (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (η : ℝ) (l : List (Set Γ)) (h : AccuratePhase gs w f g η l) :
    (1-η)*chainMean gs w f (plainObservable gs (fun _ => 1)) ≤ empirical (plainObservable gs (fun _ => 1)) l ∧
    empirical (plainObservable gs (fun _ => 1)) l ≤ (1+η)*chainMean gs w f (plainObservable gs (fun _ => 1)) :=
  relative_error_bounds _ _ _ (h (.inl none))
lemma accurate_defect (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (η : ℝ) (l : List (Set Γ)) (h : AccuratePhase gs w f g η l)
    (p r : Γ × Γ) (hp : p∈gs) (hr : r∈gs) (hpr : p≠r) :
    (1-η)*chainMean gs w f (defectIndicator gs p r) ≤ empirical (defectIndicator gs p r) l ∧
    empirical (defectIndicator gs p r) l ≤ (1+η)*chainMean gs w f (defectIndicator gs p r) :=
  relative_error_bounds _ _ _ (h (.inl (some ⟨(p,r),(mem_defectTypes gs (p,r)).mpr ⟨hp,hr,hpr⟩⟩)))

theorem successful_phase_learns (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (M : Matroid Γ) (n j : ℕ) (hn : 0<n)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ p r,0<w p r)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/3) (l : List (Set Γ))
    (hacc : AccuratePhase gs w (annealWeight M n j)
      (fun S => annealRho n^(n-(M.eRk S).toNat)) η l) :
    GoodMultipliers gs (annealWeight M n (j+1)) (learnedMultipliers gs w l) := by
  let f := annealWeight M n j
  let g := fun S => annealRho n^(n-(M.eRk S).toNat)
  have hf := annealWeight_pos M n j hn
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw
  have hp0 : 0<chainMean gs w f (plainObservable gs (fun _ => 1)) := by
    rw [plain_probability_mean gs hgs hcover]
    exact div_pos (slotTotal_pos gs f hf ∅ hgs) hΛ
  have hp0h := accurate_plain gs w f g η l hacc
  have hp0hp : 0<empirical (plainObservable gs (fun _ => 1)) l :=
    lt_of_lt_of_le (mul_pos (by linarith) hp0) hp0h.1
  have hpt : ∀ p∈gs,∀ r∈gs,p≠r → 0<chainMean gs w f (defectIndicator gs p r) := by
    intro p hp r hr hpr
    rw [defectIndicator_mean gs hgs hcover w f p r hp hr hpr]
    exact div_pos (mul_pos (hw p r) (slotDefect_pos gs f hf ∅ hgs p r hp hr hpr)) hΛ
  have hptp : ∀ p∈gs,∀ r∈gs,p≠r → 0<empirical (defectIndicator gs p r) l := by
    intro p hp r hr hpr
    exact lt_of_lt_of_le (mul_pos (by linarith) (hpt p hp r hr hpr))
      (accurate_defect gs w f g η l hacc p r hp hr hpr).1
  have hb : ∀ p∈gs,∀ r∈gs,p≠r →
      (slotTotal gs (annealWeight M n (j+1)) ∅/slotDefect gs (annealWeight M n (j+1)) ∅ p r)/4 ≤
        learnedMultipliers gs w l p r ∧
      learnedMultipliers gs w l p r ≤ 4*(slotTotal gs (annealWeight M n (j+1)) ∅/slotDefect gs (annealWeight M n (j+1)) ∅ p r) := by
    intro p hp r hr hpr
    rw [learnedMultipliers,if_pos ⟨hp,hr,hpr⟩]
    exact learned_multiplier_good _ _ _ _ _ _ _ η (hw p r) hp0 (hpt p hp r hr hpr)
      (div_pos (slotTotal_pos gs f hf ∅ hgs) (slotDefect_pos gs f hf ∅ hgs p r hp hr hpr))
      (weight_mean_identity gs hgs hcover f hf w hw p r hp hr hpr) hη0 hη1 hp0h
      (accurate_defect gs w f g η l hacc p r hp hr hpr)
      (anneal_ideal_drift gs hgs M n j hn p r hp hr hpr)
  refine ⟨?_,?_,?_⟩
  · intro p r
    unfold learnedMultipliers
    split_ifs with h
    · exact mul_pos (hw p r) (div_pos hp0hp (hptp p h.1 r h.2.1 h.2.2))
    · exact hw p r
  · intro p hp r hr hpr
    simpa only [div_div,mul_comm] using (hb p hp r hr hpr).1
  · intro p hp r hr hpr
    simpa only [mul_div_assoc] using (hb p hp r hr hpr).2

theorem successful_phase_ratio (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (M : Matroid Γ) (n j : ℕ) (hn : 0<n)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ p r,0<w p r)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η<1) (l : List (Set Γ))
    (hacc : AccuratePhase gs w (annealWeight M n j)
      (fun S => annealRho n^(n-(M.eRk S).toNat)) η l) :
    (1-η)/(1+η) ≤ empiricalRatio gs (fun S => annealRho n^(n-(M.eRk S).toNat)) l/
      (slotTotal gs (annealWeight M n (j+1)) ∅/slotTotal gs (annealWeight M n j) ∅) ∧
    empiricalRatio gs (fun S => annealRho n^(n-(M.eRk S).toNat)) l/
      (slotTotal gs (annealWeight M n (j+1)) ∅/slotTotal gs (annealWeight M n j) ∅) ≤ (1+η)/(1-η) := by
  let f := annealWeight M n j
  let g := fun S => annealRho n^(n-(M.eRk S).toNat)
  have hΛ := chainTotal_pos gs hgs hcover w f (annealWeight_pos M n j hn) hw
  have hp0 : 0<chainMean gs w f (plainObservable gs (fun _ => 1)) := by
    rw [plain_probability_mean gs hgs hcover]
    exact div_pos (slotTotal_pos gs f (annealWeight_pos M n j hn) ∅ hgs) hΛ
  have hu : 0<chainMean gs w f (plainObservable gs g) := by
    rw [anneal_ratio_mean gs hgs hcover M n j hn]
    exact div_pos (slotTotal_pos gs _ (annealWeight_pos M n (j+1) hn) ∅ hgs) hΛ
  have he : chainMean gs w f (plainObservable gs g)/chainMean gs w f (plainObservable gs (fun _ => 1)) =
      slotTotal gs (annealWeight M n (j+1)) ∅/slotTotal gs (annealWeight M n j) ∅ := by
    rw [anneal_ratio_mean gs hgs hcover M n j hn,plain_probability_mean gs hgs hcover]
    dsimp only [f] at hΛ ⊢
    field_simp [hΛ.ne']
  have h := estimated_ratio_bounds η _ _ _ _ hη0 hη1 hp0 hu
    (accurate_plain gs w f g η l hacc) (relative_error_bounds _ _ _ (hacc (.inr ())))
  rw [he] at h
  exact h.2
end ActualAnnealing
namespace FiniteChain
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X)
lemma capped_power_submass (K : FiniteKernel X X) (hK : ∀ x y,K.P x y ≤ C.P x y)
    (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) (U e : ℝ) (hwarm : ∀ x,ν x ≤ U*C.π x)
    (hloss : ∀ a : X → ℝ,(∀ x,0 ≤ a x) → (∀ x,a x ≤ U*C.π x) →
      (∑ x,a x*(1-∑ y,K.P x y)) ≤ e) (T : ℕ) :
    (∑ x,ν x)-(∑ x,(K.power T).push ν x) ≤ (T:ℝ)*e := by
  have hdom := fun n x => K.power_domination C.kernel hK n ν hν x
  induction T with
  | zero => simp [FiniteKernel.power,FiniteKernel.push_identity]
  | succ T ih =>
    have h := K.one_step_defect C.kernel C.stochastic
      ((K.power T).push ν) ((C.kernel.power T).push ν)
      ((K.power T).push_nonneg ν hν) (hdom T)
    have hl := hloss ((C.kernel.power T).push ν)
      ((C.kernel.power T).push_nonneg ν hν) (C.power_warm T ν U hwarm)
    have hm := C.power_push_mass T ν
    have hm' := C.power_push_mass (T+1) ν
    rw [FiniteKernel.power_push_succ] at hm'
    rw [FiniteKernel.power_push_succ]
    rw [hm,hm'] at h
    push_cast
    linarith
variable (A : X → Prop) (Q : KilledKernel (Outside A)) (hQ : ∀ x y,Q.Q x y=C.P x.val y.val)
lemma cappedTrace_power_submass [Nonempty (Inside A)] (N T : ℕ) (hN : 0<N)
    (U : ℝ) (ν : Inside A → ℝ) (hν : ∀ x,0 ≤ ν x)
    (hwarm : ∀ x,ν x ≤ U*(C.traceChain A Q hQ).π x) :
    (∑ x,ν x)-(∑ x,((C.cappedTraceKernel A Q hQ N).power T).push ν x) ≤
      (T:ℝ)*(U/C.insideMass A/(N:ℝ)) := by
  apply (C.traceChain A Q hQ).capped_power_submass (C.cappedTraceKernel A Q hQ N)
    (C.cappedTrace_le A Q N) ν hν U _ hwarm
  intro a ha haw
  have h := C.cappedTrace_warm_loss A Q hQ N U a ha haw
  apply (le_div_iff₀ (by exact_mod_cast hN : (0:ℝ)<N)).mpr
  simpa only [cappedTraceKernel,mul_comm] using h
end FiniteChain

section RestartBridge
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
    (hE : M.E=Set.univ) (hR : M.eRank=(n:ℕ∞))
local notation "GS" => pairedSlots n
local notation "W" => (((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
noncomputable def actualTrace (j : ℕ) (w : W) (hw : ∀ p r,0<w p r) : FiniteChain (PlainIndex GS) :=
  metropolisTrace GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    w (annealWeight M n j) hw (annealWeight_pos M n j hn)
include hE hR in
lemma actual_trace_poincare (j : ℕ) (w : W) (hw : GoodMultipliers GS (annealWeight M n j) w)
    (H : PlainIndex GS → ℝ) :
    (actualTrace n hn M j w hw.positive).variance H ≤
      18*(n:ℝ)^4*(actualTrace n hn M j w hw.positive).energy H := by
  have hr := annealRho_bounds n hn
  have hp : 0<annealRho n := lt_of_lt_of_le (by norm_num) hr.1
  have hs := matroidWeight_signature M hE n hR (annealRho n^j) (pow_pos hp j) (pow_le_one₀ hp.le hr.2.le)
  simpa only [actualTrace,pairedSlots_length] using
    metropolisTrace_poincare GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
      w (annealWeight M n j) hw.positive (annealWeight_pos M n j hn) hs hw.lower H
include hE hR in
lemma actual_trace_mixing_warm (L j : ℕ) (hj : j ≤ L) (w : W)
    (hw : GoodMultipliers GS (annealWeight M n j) w)
    (ν : PlainIndex GS → ℝ) (hν : ∀ x,0 ≤ ν x) (hnorm : ∑ x,ν x ≤ 1)
    (y : PlainIndex GS) :
    ((actualTrace n hn M j w hw.positive).kernel.power (20*n^4*(n*(L+1)+2))).push ν y ≤
      (3/2)*(actualTrace n hn M j w hw.positive).π y := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hK : (1:ℝ) ≤ 18*(n:ℝ)^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hn' 4]
  have he := Annealing.restart_exponential n L hn
  have hm : (1/2:ℝ)^(n*(L+1))=(2:ℝ)^(-((n*(L+1):ℕ):ℤ)) := by
    simp only [zpow_neg,zpow_natCast,one_div,inv_pow]
  rw [← hm] at he
  convert (actualTrace n hn M j w hw.positive).kernel_power_warm_any
    (18*(n:ℝ)^4) ((1/2)^(n*(L+1))) (1/2) hK (by positivity)
    (actual_trace_minimum n L j hn hj M w hw.positive)
    (actual_trace_poincare n hn M hE hR j w hw) _ he (by norm_num) ν hν hnorm y using 1 ; norm_num
lemma actual_mu_drift (j : ℕ) (w w' : W) (hw : ∀ p r,0<w p r) (hw' : ∀ p r,0<w' p r)
    (x : PlainIndex GS) :
    (actualTrace n hn M j w hw).π x ≤ 2*(actualTrace n hn M (j+1) w' hw').π x := by
  dsimp only [actualTrace]
  rw [metropolisTrace_pi,metropolisTrace_pi]
  have ha := annealWeight_drift M n j hn x.val.val
  have hb := anneal_slot_drift GS M n j hn ∅
  have hz := slotTotal_pos GS (annealWeight M n j) (annealWeight_pos M n j hn) ∅ (pairedSlots_fresh n)
  have hz' := slotTotal_pos GS (annealWeight M n (j+1)) (annealWeight_pos M n (j+1) hn) ∅ (pairedSlots_fresh n)
  rw [← mul_div_assoc,div_le_div_iff₀ hz hz']
  have hfp := (annealWeight_pos M n j hn x.val.val).le
  nlinarith [mul_nonneg hfp (sub_nonneg.mpr hb.2),mul_nonneg hz.le (sub_nonneg.mpr ha.1)]
end RestartBridge

section ActualRestart
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
local notation "GS" => pairedSlots n
local notation "W" => (((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
noncomputable def actualCappedTrace (j : ℕ) (w : W) (hw : ∀ p r,0<w p r) (cap : ℕ) :
    FiniteKernel (PlainIndex GS) (PlainIndex GS) :=
  (metropolisChain GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    w (annealWeight M n j) hw (annealWeight_pos M n j hn)).cappedTraceKernel (plainPredicate GS)
    (metropolisKilled GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
      w (annealWeight M n j) hw (annealWeight_pos M n j hn)) (by intros; rfl) cap
lemma actualCappedTrace_le (j : ℕ) (w : W) (hw : ∀ p r,0<w p r) (cap : ℕ) (x y : PlainIndex GS) :
    (actualCappedTrace n hn M j w hw cap).P x y ≤ (actualTrace n hn M j w hw).P x y := by
  exact FiniteChain.cappedTrace_le _ _ _ cap x y
lemma actual_capped_mixing (hE : M.E=Set.univ) (hR : M.eRank=(n:ℕ∞))
    (L j : ℕ) (hj : j ≤ L) (w : W) (hw : GoodMultipliers GS (annealWeight M n j) w)
    (cap : ℕ) (ν : PlainIndex GS → ℝ) (hν : ∀ x,0 ≤ ν x) (hnorm : ∑ x,ν x ≤ 1)
    (y : PlainIndex GS) :
    ((actualCappedTrace n hn M j w hw.positive cap).power (20*n^4*(n*(L+1)+2))).push ν y ≤
      (3/2)*(actualTrace n hn M j w hw.positive).π y := by
  exact ((actualCappedTrace n hn M j w hw.positive cap).power_domination
    (actualTrace n hn M j w hw.positive).kernel (actualCappedTrace_le n hn M j w hw.positive cap)
    _ ν hν y).trans (actual_trace_mixing_warm n hn M hE hR L j hj w hw ν hν hnorm y)
lemma actual_capped_loss (j : ℕ) (w : W) (hw : GoodMultipliers GS (annealWeight M n j) w)
    (cap T : ℕ) (hcap : 0<cap) (ν : PlainIndex GS → ℝ) (hν : ∀ x,0 ≤ ν x)
    (hwarm : ∀ x,ν x ≤ 4*(actualTrace n hn M j w hw.positive).π x) :
    (∑ x,ν x)-(∑ x,((actualCappedTrace n hn M j w hw.positive cap).power T).push ν x) ≤
      (T:ℝ)*(20*(n:ℝ)^2/(cap:ℝ)) := by
  let := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
  let C := metropolisChain GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    w (annealWeight M n j) hw.positive (annealWeight_pos M n j hn)
  let Q := metropolisKilled GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    w (annealWeight M n j) hw.positive (annealWeight_pos M n j hn)
  have h := C.cappedTrace_power_submass (plainPredicate GS) Q (by intros; rfl) cap T hcap 4 ν hν hwarm
  change _ ≤ (T:ℝ)*(4/C.insideMass (plainPredicate GS)/(cap:ℝ)) at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hmass := plain_mass_lower GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    w (annealWeight M n j) hw.positive (annealWeight_pos M n j hn) hw.upper
  simp only [pairedSlots_length] at hmass
  have hm' : 1/(5*(n:ℝ)^2) ≤ C.insideMass (plainPredicate GS) := by
    rw [metropolis_insideMass]; exact hmass
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hp : 0<C.insideMass (plainPredicate GS) := (by positivity : (0:ℝ)<1/(5*(n:ℝ)^2)).trans_le hm'
  apply (div_le_iff₀ hp).mpr
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<5*(n:ℝ)^2)).mp hm'
  nlinarith
noncomputable def uniformPlain (_ : PlainIndex GS) : ℝ := by
  exact 1/(2:ℝ)^n
lemma uniformPlain_mass : ∑ x : PlainIndex GS,uniformPlain n x=1 := by
  simp [uniformPlain,plainIndex_card]
lemma uniformPlain_pi (w : W) (hw : ∀ p r,0<w p r) (x : PlainIndex GS) :
    uniformPlain n x=(actualTrace n hn M 0 w hw).π x := by
  rw [actualTrace,metropolisTrace_pi]
  have he : annealWeight M n 0=(fun _ => 1) := by funext S; simp [annealWeight,matroidWeight]
  rw [he,slotTotal_one GS ∅ (pairedSlots_fresh n),pairedSlots_length]
  rfl
noncomputable def restartLaw (L cap : ℕ) (w : ℕ → W) (hw : ∀ j p r,0<w j p r) : ℕ → PlainIndex GS → ℝ
  | 0 => uniformPlain n
  | j+1 => ((actualCappedTrace n hn M (j+1) (w (j+1)) (hw (j+1)) cap).power
      (20*n^4*(n*(L+1)+2))).push (restartLaw L cap w hw j)
lemma restartLaw_nonneg (L cap : ℕ) (w : ℕ → W) (hw : ∀ j p r,0<w j p r)
    (j : ℕ) (x : PlainIndex GS) : 0 ≤ restartLaw n hn M L cap w hw j x := by
  induction j generalizing x with
  | zero => simp only [restartLaw,uniformPlain]; positivity
  | succ j ih => exact FiniteKernel.push_nonneg _ _ ih x
lemma restartLaw_mass_le (L cap : ℕ) (w : ℕ → W) (hw : ∀ j p r,0<w j p r) (j : ℕ) :
    (∑ x,restartLaw n hn M L cap w hw j x) ≤ 1 := by
  induction j with
  | zero => exact (uniformPlain_mass n).le
  | succ j ih => exact (FiniteKernel.push_mass_le _ _ (restartLaw_nonneg n hn M L cap w hw j)).trans ih
lemma restartLaw_warm (hE : M.E=Set.univ) (hR : M.eRank=(n:ℕ∞))
    (L cap : ℕ) (w : ℕ → W) (hw : ∀ j p r,0<w j p r)
    (j : ℕ) (hj : j ≤ L) (hgood : GoodMultipliers GS (annealWeight M n j) (w j))
    (x : PlainIndex GS) :
    restartLaw n hn M L cap w hw j x ≤ 2*(actualTrace n hn M j (w j) (hw j)).π x := by
  cases j with
  | zero =>
    rw [restartLaw,uniformPlain_pi n hn M (w 0) (hw 0)]
    have h := (actualTrace n hn M 0 (w 0) (hw 0)).positive x
    linarith
  | succ j =>
    have h := actual_capped_mixing n hn M hE hR L (j+1) hj (w (j+1)) hgood cap
      (restartLaw n hn M L cap w hw j) (restartLaw_nonneg n hn M L cap w hw j)
      (restartLaw_mass_le n hn M L cap w hw j) x
    change _ ≤ 2*(actualTrace n hn M (j+1) (w (j+1)) (hw (j+1))).π x
    have hp := (actualTrace n hn M (j+1) (w (j+1)) (hw (j+1))).positive x
    exact h.trans (by linarith)
lemma restartLaw_missing_mass (hE : M.E=Set.univ) (hR : M.eRank=(n:ℕ∞))
    (L cap : ℕ) (hcap : 0<cap) (w : ℕ → W) (hw : ∀ j p r,0<w j p r)
    (j : ℕ) (hj : j ≤ L)
    (hgood : ∀ a ≤ j,GoodMultipliers GS (annealWeight M n a) (w a)) :
    1-(∑ x,restartLaw n hn M L cap w hw j x) ≤
      (j:ℝ)*((20*n^4*(n*(L+1)+2):ℕ):ℝ)*(20*(n:ℝ)^2/(cap:ℝ)) := by
  induction j with
  | zero => simp [restartLaw,uniformPlain_mass]
  | succ j ih =>
    have hj' : j ≤ L := by omega
    have hb := ih hj' (fun a ha => hgood a (by omega))
    have hwarm : ∀ x,restartLaw n hn M L cap w hw j x ≤ 4*(actualTrace n hn M (j+1) (w (j+1)) (hw (j+1))).π x := by
      intro x
      have h1 := restartLaw_warm n hn M hE hR L cap w hw j hj' (hgood j (by omega)) x
      have h2 := actual_mu_drift n hn M j (w j) (w (j+1)) (hw j) (hw (j+1)) x
      linarith
    have h := actual_capped_loss n hn M (j+1) (w (j+1)) (hgood (j+1) le_rfl) cap
      (20*n^4*(n*(L+1)+2)) hcap (restartLaw n hn M L cap w hw j)
      (restartLaw_nonneg n hn M L cap w hw j) hwarm
    change 1-(∑ x,(_ : FiniteKernel _ _).push _ x) ≤ _
    simp only [Nat.cast_add,Nat.cast_one]
    nlinarith
end ActualRestart
namespace FiniteChain
open scoped BigOperators Classical
variable {X : Type*} [Fintype X] (C : FiniteChain X)
lemma pathProbability_congr_length (ν : X → ℝ) (N : ℕ) (E F : List X → Prop)
    (h : ∀ l,l.length=N+1 → (E l ↔ F l)) :
    C.pathProbability ν N E=C.pathProbability ν N F := by
  unfold pathProbability
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply C.pathExpectation_congr_length
  intro l hl
  simp only [h l hl]
lemma pathProbability_compl (ν : X → ℝ) (N : ℕ) (E : List X → Prop) :
    C.pathProbability ν N E+C.pathProbability ν N (fun l => ¬E l)=∑ x,ν x := by
  unfold pathProbability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add,← C.pathExpectation_add]
  calc
    _ = ν x*C.pathExpectation N x (fun _ => 1) := by
      congr 1
      apply C.pathExpectation_congr
      intro l
      by_cases h : E l <;> simp [h]
    _ = ν x := by rw [C.pathExpectation_const,mul_one]
lemma pathProbability_le_mass (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) (N : ℕ) (E : List X → Prop) :
    C.pathProbability ν N E ≤ ∑ x,ν x := by
  have h := C.pathProbability_compl ν N E
  have hn := C.pathProbability_nonneg ν hν N (fun l => ¬E l)
  linarith
end FiniteChain
section PhaseBridge
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance97 : Fintype Γ] [sectionInstance98 : DecidableEq Γ]
omit sectionInstance97 sectionInstance98 in
lemma empirical_trajectory [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (H : Set Γ → ℝ) (l : List (ChainIndex gs)) :
    empirical H (l.map Subtype.val)=FiniteChain.pathSum (fun S => H S.val) l/(l.length:ℝ) := by
  simp [empirical,FiniteChain.pathSum,]

theorem accurate_phase_probability (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f g : Set Γ → ℝ) (hw : GoodMultipliers gs f w) (hf : ∀ S,0<f S)
    (hsig : HasSlotSignature f) (hg : ∀ S,PlainState gs S → 1/2 ≤ g S ∧ g S ≤ 1)
    (ν : ChainIndex gs → ℝ) (hν : ∀ S,0 ≤ ν S)
    (hwarm : ∀ S,ν S ≤ (10*(gs.length:ℝ)^2)*chainWeight gs w f S.val/chainTotal gs w f)
    (L N : ℕ) (η : ℝ) (hη : 0<η) (hN : (10:ℝ)^10*(L+1)*gs.length^14/η^2 ≤ N) :
    let C := metropolisChain gs hgs hne hcover w f hw.positive hf
    (∑ S,ν S)-1/(32*(L+1:ℝ)) ≤
      C.pathProbability ν (N-1) (fun l => AccuratePhase gs w f g η (l.map Subtype.val)) := by
  let C := metropolisChain gs hgs hne hcover w f hw.positive hf
  have hn : 0<gs.length := List.length_pos_iff.mpr hne
  have hn' : (0:ℝ)<gs.length := by exact_mod_cast hn
  have hNp : (0:ℝ)<N := lt_of_lt_of_le (by positivity) hN
  have hNp' : 0<N := by exact_mod_cast hNp
  have h := metropolis_phase_failure gs hgs hne hcover w f g hw.positive hf hsig hg
    hw.lower hw.upper ν hν hwarm L N η hη hN
  change C.pathProbability ν (N-1) _ ≤ _ at h
  have he := C.pathProbability_congr_length ν (N-1)
    (fun l => ∃ j : PhaseObservables gs,η*C.mean (fun S => phaseObservable gs g j S.val)<
      |FiniteChain.pathSum (fun S => phaseObservable gs g j S.val) l/(N:ℝ)-C.mean (fun S => phaseObservable gs g j S.val)|)
    (fun l => ¬AccuratePhase gs w f g η (l.map Subtype.val)) (by
      intro l hl
      have hl' : l.length=N := by omega
      simp only [AccuratePhase,empirical_trajectory,hl',not_forall,not_le]
      simp only [C,metropolisChain_mean])
  rw [he] at h
  have hc := C.pathProbability_compl ν (N-1) (fun l => AccuratePhase gs w f g η (l.map Subtype.val))
  dsimp only
  linarith
end PhaseBridge
section EstimatorBridge
open scoped BigOperators Classical
variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
lemma product_ratios_telescope (a : ℕ → ℝ) (ha : ∀ j,a j≠0) (L : ℕ) :
    (∏ j ∈ Finset.range L,a (j+1)/a j)=a L/a 0 := by
  induction L with
  | zero => simp [ha]
  | succ L ih => rw [Finset.prod_range_succ,ih]; field_simp [ha L,ha 0]
lemma accurate_phases_product (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (M : Matroid Γ) (n : ℕ) (hn : 0<n)
    (ε : ℝ) (hε0 : 0<ε) (hε1 : ε<1) (L : ℕ)
    (w : ℕ → (Γ × Γ) → (Γ × Γ) → ℝ) (hw : ∀ j p r,0<w j p r)
    (ls : ℕ → List (Set Γ))
    (hacc : ∀ j<L,AccuratePhase gs (w j) (annealWeight M n j)
      (fun S => annealRho n^(n-(M.eRk S).toNat)) (annealTolerance ε L) (ls j)) :
    let Zhat := (2:ℝ)^gs.length * ∏ j ∈ Finset.range L,
      empiricalRatio gs (fun S => annealRho n^(n-(M.eRk S).toNat)) (ls j)
    (1-ε/4)*slotTotal gs (annealWeight M n L) ∅ ≤ Zhat ∧
      Zhat ≤ (1+ε/4)*slotTotal gs (annealWeight M n L) ∅ := by
  let c := fun j => slotTotal gs (annealWeight M n j) ∅
  let R := fun j => empiricalRatio gs (fun S => annealRho n^(n-(M.eRk S).toNat)) (ls j)
  have hc : ∀ j,0<c j := fun j => slotTotal_pos gs _ (annealWeight_pos M n j hn) ∅ hgs
  have ht := product_ratios_telescope c (fun j => (hc j).ne') L
  have he : c 0=(2:ℝ)^gs.length := by
    have hf : annealWeight M n 0=(fun _ => 1) := by funext S; simp [annealWeight,matroidWeight]
    dsimp only [c]; rw [hf,slotTotal_one gs ∅ hgs]
  have hη : 0<annealTolerance ε L ∧ annealTolerance ε L<1/32 := by
    have hd : 0<32*((L:ℝ)+1) := by positivity
    constructor
    · exact div_pos hε0 hd
    · apply (div_lt_iff₀ hd).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hp := product_accuracy (fun j => R j/(c (j+1)/c j)) ε L hε0 hε1
    (fun j hj => successful_phase_ratio gs hgs hcover M n j hn (w j) (hw j)
      (annealTolerance ε L) hη.1.le (by linarith [hη.2]) (ls j) (hacc j hj))
  have hidentity : (∏ j ∈ Finset.range L,R j/(c (j+1)/c j)) =
      ((2:ℝ)^gs.length*(∏ j ∈ Finset.range L,R j))/c L := by
    rw [Finset.prod_div_distrib,ht,he]
    field_simp
  rw [hidentity] at hp
  constructor
  · exact (le_div_iff₀ (hc L)).mp hp.1
  · exact (div_le_iff₀ (hc L)).mp hp.2

theorem actual_estimator_accuracy {n : ℕ} (hn : 0<n) (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε : ℝ) (hε0 : 0<ε) (hε1 : ε<1) (b : ℕ) (hb : (1/2:ℝ)^b ≤ ε/10)
    (hZ : 0<commonBaseCount M₁ M₂)
    (w : ℕ → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
    (hw : ∀ j p r,0<w j p r) (ls : ℕ → List (Set (Fin n ⊕ Fin n)))
    (hacc : ∀ j<annealLength n b,AccuratePhase (pairedSlots n) (w j) (annealWeight (pairedMatroid M₁ M₂) n j)
      (fun S => annealRho n^(n-((pairedMatroid M₁ M₂).eRk S).toNat))
      (annealTolerance ε (annealLength n b)) (ls j)) :
    let Zhat := (2:ℝ)^n * ∏ j ∈ Finset.range (annealLength n b),
      empiricalRatio (pairedSlots n) (fun S => annealRho n^(n-((pairedMatroid M₁ M₂).eRk S).toNat)) (ls j)
    (1-ε)*(commonBaseCount M₁ M₂:ℝ) ≤ Zhat ∧ Zhat ≤ (1+ε)*(commonBaseCount M₁ M₂:ℝ) := by
  have hp := accurate_phases_product (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n)
    (pairedMatroid M₁ M₂) n hn ε hε0 hε1 (annealLength n b) w hw ls hacc
  simp only [pairedSlots_length] at hp
  have hrho := annealRho_bounds n hn
  have hq0 : 0 ≤ annealRho n^annealLength n b := pow_nonneg (le_trans (by norm_num) hrho.1) _
  have hq1 : annealRho n^annealLength n b ≤ 1 := pow_le_one₀ (le_trans (by norm_num) hrho.1) hrho.2.le
  have hc := paired_partition_contamination M₁ M₂ hE₂ hr _ hq0 hq1
  have hcont := anneal_final_contamination n b hn ε hb
  have hZ' : (1:ℝ) ≤ commonBaseCount M₁ M₂ := by exact_mod_cast hZ
  apply final_estimate_accuracy ε _ _ _ hε0 hε1 (by positivity) ⟨hc.1,?_⟩ hp
  have hm := mul_le_mul_of_nonneg_left hZ' (show 0 ≤ ε/10 by positivity)
  nlinarith [hc.2]
end EstimatorBridge
namespace FiniteChain
open scoped BigOperators Classical
variable {X : Type*} [sectionInstance101 : Fintype X]
universe u

def Sample (X : Type u) : ℕ → Type u
  | 0 => X
  | k+1 => X × Sample X k
instance sampleFintype (k : ℕ) : Fintype (Sample X k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype X)
  | succ k ih =>
    letI : Fintype (Sample X k) := ih
    exact inferInstanceAs (Fintype (X × Sample X k))
def Sample.toList : {k : ℕ} → Sample X k → List X
  | 0,x => [x]
  | _+1,(x,v) => x::v.toList
omit sectionInstance101 in
lemma Sample.toList_length [Fintype X] {k : ℕ} (v : Sample X k) : v.toList.length=k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih v.2)
variable (C : FiniteChain X)
noncomputable def sampleMass (C : FiniteChain X) (ν : X → ℝ) : {k : ℕ} → Sample X k → ℝ
  | 0,x => ν x
  | _+1,(x,v) => ν x*sampleMass C (C.P x) v
lemma sampleMass_nonneg (ν : X → ℝ) (hν : ∀ x,0 ≤ ν x) {k : ℕ} (v : Sample X k) :
    0 ≤ C.sampleMass ν v := by
  induction k generalizing ν with
  | zero => exact hν v
  | succ k ih => exact mul_nonneg (hν _) (ih _ (C.nonnegative _) v.2)
lemma sampleMass_expect (ν : X → ℝ) (k : ℕ) (F : List X → ℝ) :
    (∑ v : Sample X k,C.sampleMass ν v*F v.toList)=
      ∑ x,ν x*C.pathExpectation k x F := by
  induction k generalizing ν F with
  | zero => rfl
  | succ k ih =>
    change (∑ v : X × Sample X k,_)=_
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp only [sampleMass,Sample.toList,mul_assoc,← Finset.mul_sum]
    rw [ih (C.P x) (fun l => F (x::l))]
    rfl
lemma sampleMass_total (ν : X → ℝ) (k : ℕ) :
    (∑ v : Sample X k,C.sampleMass ν v)=∑ x,ν x := by
  have h := C.sampleMass_expect ν k (fun _ => 1)
  simpa only [mul_one,C.pathExpectation_const] using h
lemma sampleMass_event (ν : X → ℝ) (k : ℕ) (E : List X → Prop) :
    (∑ v : Sample X k,if E v.toList then C.sampleMass ν v else 0)=C.pathProbability ν k E := by
  unfold pathProbability
  rw [← C.sampleMass_expect]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp
end FiniteChain
section WarmLift
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance102 : Fintype Γ] [sectionInstance103 : DecidableEq Γ]
noncomputable def plainLift (gs : List (Γ × Γ)) (ν : PlainIndex gs → ℝ) (S : ChainIndex gs) : ℝ :=
  if h : PlainState gs S.val then ν ⟨S,h⟩ else 0
omit sectionInstance102 sectionInstance103 in
lemma plainLift_nonneg [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (ν : PlainIndex gs → ℝ) (hν : ∀ x,0 ≤ ν x) (S : ChainIndex gs) :
    0 ≤ plainLift gs ν S := by unfold plainLift; split_ifs; exact hν _; rfl
omit sectionInstance103 in
lemma plainLift_mass [DecidableEq Γ] (gs : List (Γ × Γ)) (ν : PlainIndex gs → ℝ) :
    (∑ S,plainLift gs ν S)=∑ S : PlainIndex gs,ν S := by
  have h := Fintype.sum_subtype_add_sum_subtype (plainPredicate gs) (fun S => plainLift gs ν S)
  have ht : ∀ S : PlainIndex gs,plainLift gs ν S.val=ν S := by
    intro S; exact dif_pos S.property
  have hf : ∀ S : {S : ChainIndex gs // ¬plainPredicate gs S},plainLift gs ν S.val=0 := by
    intro S; exact dif_neg S.property
  simp_rw [ht,hf,Finset.sum_const_zero,add_zero] at h
  exact h.symm
lemma plainLift_warm (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℝ)
    (f : Set Γ → ℝ) (hf : ∀ S,0<f S) (hw : GoodMultipliers gs f w)
    (ν : PlainIndex gs → ℝ)
    (hν : ∀ S,ν S ≤ 2*(metropolisTrace gs hgs hne hcover w f hw.positive hf).π S)
    (S : ChainIndex gs) :
    plainLift gs ν S ≤ (10*(gs.length:ℝ)^2)*chainWeight gs w f S.val/chainTotal gs w f := by
  have hΛ := chainTotal_pos gs hgs hcover w f hf hw.positive
  unfold plainLift
  split_ifs with hS
  · have hn : (0:ℝ)<gs.length := by exact_mod_cast List.length_pos_iff.mpr hne
    have hz := slotTotal_pos gs f hf ∅ hgs
    have hbound := plain_mass_lower gs hgs hne hcover w f hw.positive hf hw.upper
    have hh := hν ⟨S,hS⟩
    rw [metropolisTrace_pi] at hh
    rw [chainWeight,chainMultiplier_plain gs w S.val hS,one_mul]
    apply hh.trans
    rw [← mul_div_assoc,div_le_div_iff₀ hz hΛ]
    have hm := (div_le_div_iff₀ (by positivity : (0:ℝ)<5*(gs.length:ℝ)^2) hΛ).mp hbound
    nlinarith [mul_nonneg (hf S.val).le (sub_nonneg.mpr (show chainTotal gs w f ≤ 5*(gs.length:ℝ)^2*slotTotal gs f ∅ by nlinarith))]
  · exact div_nonneg (mul_nonneg (by positivity) (chainWeight_pos gs w f hw.positive hf S.val).le) hΛ.le
end WarmLift
namespace FiniteExperiment
open scoped BigOperators Classical
variable {X : Type*} [Fintype X]
theorem adaptive_success_bounded (K : List X → X → ℝ) (Good : List X → Prop)
    (hK : ∀ h x,0 ≤ K h x) (hrow : ∀ h,∑ x,K h x ≤ 1)
    (hsupport : ∀ h,Good h → ∀ x,0<K h x → Good (h++[x]))
    (L : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hloss : ∀ h,Good h → h.length<L → 1-e ≤ ∑ x,K h x)
    (t : ℕ) (h : List X) (hh : Good h) (hsize : h.length+t ≤ L) :
    1-(t:ℝ)*e ≤ mass K t h := by
  induction t generalizing h with
  | zero => simp [mass,expect]
  | succ t ih =>
    have hlocal : ∀ x,K h x*(1-(t:ℝ)*e) ≤ K h x*mass K t (h++[x]) := by
      intro x
      by_cases hz : K h x=0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (ih _ (hsupport h hh x (lt_of_le_of_ne (hK h x) (Ne.symm hz))) (by simp only [List.length_append,List.length_singleton]; omega)) (hK h x)
    change 1-((t+1:ℕ):ℝ)*e ≤ ∑ x,K h x*mass K t (h++[x])
    have hs := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hlocal x)
    rw [← Finset.sum_mul] at hs
    have hm := hloss h hh (by omega)
    have hu := hrow h
    have ht : 0 ≤ (t:ℝ)*e := mul_nonneg (Nat.cast_nonneg _) he
    push_cast
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
theorem good_probability_bounded (P : List X → X → ℝ) (Good : List X → Prop)
    (hP : ∀ h x,0 ≤ P h x) (hrow : ∀ h,∑ x,P h x ≤ 1)
    (L : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hstep : ∀ h,Good h → h.length<L → 1-e ≤ ∑ x,restrict P Good h x) :
    Good [] → 1-(L:ℝ)*e ≤ expect P L [] (fun l => if Good l then 1 else 0) := by
  intro hh
  have hb := adaptive_success_bounded (restrict P Good) Good (restrict_nonneg P Good hP)
    (fun h => (Finset.sum_le_sum (fun x _ => restrict_le P Good hP h x)).trans (hrow h))
    (fun h _ x hx => restrict_support P Good h x hx) L e he hstep L [] hh (by simp)
  exact hb.trans (mass_le_good_probability P Good hP L [] hh)
end FiniteExperiment
section ActualHistory
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance105 : Fintype Γ] [DecidableEq Γ]
variable (gs : List (Γ × Γ))
noncomputable def historyWeights {X : Type*} (sample : X → List (Set Γ)) (h : List X) :
    (Γ × Γ) → (Γ × Γ) → ℝ :=
  h.foldl (fun w x => learnedMultipliers gs w (sample x)) (fun _ _ => 4)
omit sectionInstance105 in
lemma historyWeights_nil [Fintype Γ] {X : Type*} (sample : X → List (Set Γ)) : historyWeights gs sample []=(fun _ _ => 4) := rfl
omit sectionInstance105 in
lemma historyWeights_snoc [Fintype Γ] {X : Type*} (sample : X → List (Set Γ)) (h : List X) (x : X) :
    historyWeights gs sample (h++[x])=learnedMultipliers gs (historyWeights gs sample h) (sample x) := by
  simp [historyWeights,List.foldl_append]
variable (M : Matroid Γ) (n : ℕ) (η : ℝ)
inductive SuccessfulHistory {X : Type*} (sample : X → List (Set Γ)) : List X → Prop
  | nil : SuccessfulHistory sample []
  | snoc (h : List X) (x : X) (hh : SuccessfulHistory sample h)
      (hx : AccuratePhase gs (historyWeights gs sample h) (annealWeight M n h.length)
        (fun S => annealRho n^(n-(M.eRk S).toNat)) η (sample x)) : SuccessfulHistory sample (h++[x])
lemma successfulHistory_take {X : Type*} (sample : X → List (Set Γ)) (h : List X)
    (hh : SuccessfulHistory gs M n η sample h) (a : ℕ) :
    SuccessfulHistory gs M n η sample (h.take a) := by
  induction hh with
  | nil => simpa using SuccessfulHistory.nil (gs := gs) (M := M) (n := n) (η := η) (sample := sample)
  | snoc h x hh hx ih =>
    by_cases ha : a ≤ h.length
    · rw [List.take_append_of_le_length ha]
      exact ih
    · have he : a ≥ (h++[x]).length := by simp; omega
      rw [List.take_of_length_le he]
      exact SuccessfulHistory.snoc h x hh hx
lemma successfulHistory_good {X : Type*} (sample : X → List (Set Γ))
    (hgs : SlotsFresh gs ∅) (hcover : pairSupport gs=Set.univ) (hn : 0<n)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1/3) (h : List X) (hh : SuccessfulHistory gs M n η sample h) :
    GoodMultipliers gs (annealWeight M n h.length) (historyWeights gs sample h) := by
  induction hh with
  | nil => exact initial_good gs hgs M n
  | snoc h x hh hx ih =>
    rw [historyWeights_snoc,List.length_append,List.length_singleton]
    exact successful_phase_learns gs hgs hcover M n h.length hn (historyWeights gs sample h)
      ih.positive η hη0 hη1 (sample x) hx
lemma successfulHistory_snoc_iff {X : Type*} (sample : X → List (Set Γ)) (h : List X) (x : X)
    (hh : SuccessfulHistory gs M n η sample h) :
    SuccessfulHistory gs M n η sample (h++[x]) ↔
      AccuratePhase gs (historyWeights gs sample h) (annealWeight M n h.length)
        (fun S => annealRho n^(n-(M.eRk S).toNat)) η (sample x) := by
  constructor
  · intro hs
    have aux : ∀ l,SuccessfulHistory gs M n η sample l → ∀ h x,l=h++[x] →
        AccuratePhase gs (historyWeights gs sample h) (annealWeight M n h.length)
          (fun S => annealRho n^(n-(M.eRk S).toNat)) η (sample x) := by
      intro l hl h x he
      cases hl with
      | nil => simp at he
      | snoc l y hl hy =>
        have hlen := congrArg List.length he
        simp only [List.length_append,List.length_singleton] at hlen
        have hex := List.append_inj he (by omega : l.length=h.length)
        obtain ⟨rfl,hyx⟩ := hex
        have : y=x := by simpa using hyx
        subst y
        exact hy
    exact aux _ hs h x rfl
  · exact SuccessfulHistory.snoc h x hh
end ActualHistory
section ActualPhase
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
local notation "GS" => pairedSlots n
local notation "W" => (((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
def restartCap (n L : ℕ) : ℕ := 2000*(L+1)^2*n^2*(20*n^4*(n*(L+1)+2))
include hn in
lemma restartCap_pos (L : ℕ) : 0<restartCap n L := by unfold restartCap; positivity
include hn in
lemma restartCap_loss (L j : ℕ) (hj : j ≤ L) :
    (j:ℝ)*((20*n^4*(n*(L+1)+2):ℕ):ℝ)*(20*(n:ℝ)^2/(restartCap n L:ℝ)) ≤
      1/(100*(L+1:ℝ)) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hL : 0<(L:ℝ)+1 := by positivity
  have hτ : (0:ℝ)<20*n^4*(n*(L+1)+2) := by positivity
  have hcap : (restartCap n L:ℝ)=2000*((L:ℝ)+1)^2*(n:ℝ)^2*(20*n^4*(n*(L+1)+2)) := by
    simp only [restartCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have hj' : (j:ℝ) ≤ L := by exact_mod_cast hj
  rw [hcap]
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (n:ℝ)^6 by positivity)]
variable (N : ℕ)
abbrev PhaseSample := FiniteChain.Sample (ChainIndex GS) (N-1)
def observedSets (v : PhaseSample n N) : List (Set (Fin n ⊕ Fin n)) := v.toList.map Subtype.val
noncomputable def storedWeights (h : List (PhaseSample n N)) (j : ℕ) : W :=
  historyWeights GS (observedSets n N) (h.take j)
def HistoryPositive (h : List (PhaseSample n N)) : Prop :=
  ∀ j ≤ h.length,∀ p r,0<storedWeights n N h j p r
lemma storedWeights_current (h : List (PhaseSample n N)) :
    storedWeights n N h h.length=historyWeights GS (observedSets n N) h := by simp [storedWeights]
lemma historyPositive_all (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) (j : ℕ) (p r) :
    0<storedWeights n N h j p r := by
  by_cases hj : j ≤ h.length
  · exact hp j hj p r
  · have he : h.take j=h := List.take_of_length_le (by omega)
    simpa only [storedWeights,he,List.take_length] using hp h.length le_rfl p r
include hn in
lemma successfulHistory_positive (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/3)
    (h : List (PhaseSample n N)) (hh : SuccessfulHistory GS M n η (observedSets n N) h) :
    HistoryPositive n N h := by
  intro j hj
  exact (successfulHistory_good GS M n η (observedSets n N) (pairedSlots_fresh n) (pairedSlots_cover n)
    hn hη0 hη1 (h.take j) (successfulHistory_take GS M n η (observedSets n N) h hh j)).positive
include hn in
lemma successfulHistory_stored_good (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1/3)
    (h : List (PhaseSample n N)) (hh : SuccessfulHistory GS M n η (observedSets n N) h)
    (j : ℕ) (hj : j ≤ h.length) :
    GoodMultipliers GS (annealWeight M n j) (storedWeights n N h j) := by
  have ht := successfulHistory_good GS M n η (observedSets n N) (pairedSlots_fresh n) (pairedSlots_cover n)
    hn hη0 hη1 (h.take j) (successfulHistory_take GS M n η (observedSets n N) h hh j)
  simpa only [List.length_take,Nat.min_eq_left hj,storedWeights] using ht
variable (L : ℕ)
noncomputable def phaseStart (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) : ChainIndex GS → ℝ :=
  plainLift GS (restartLaw n hn M L (restartCap n L) (storedWeights n N h) (historyPositive_all n N h hp) h.length)
noncomputable def phaseChain (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) : FiniteChain (ChainIndex GS) :=
  metropolisChain GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    (storedWeights n N h h.length) (annealWeight M n h.length) (hp h.length le_rfl)
    (annealWeight_pos M n h.length hn)
noncomputable def phaseKernel (h : List (PhaseSample n N)) (v : PhaseSample n N) : ℝ :=
  if hp : HistoryPositive n N h then
    (phaseChain n hn M N h hp).sampleMass (phaseStart n hn M N L h hp) v else 0
lemma phaseStart_nonneg (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) (S : ChainIndex GS) :
    0 ≤ phaseStart n hn M N L h hp S :=
  plainLift_nonneg _ _ (restartLaw_nonneg n hn M L _ _ _ _) S
lemma phaseKernel_nonneg (h : List (PhaseSample n N)) (v : PhaseSample n N) :
    0 ≤ phaseKernel n hn M N L h v := by
  unfold phaseKernel; split_ifs with hp
  · exact FiniteChain.sampleMass_nonneg _ _ (phaseStart_nonneg n hn M N L h hp) v
  · rfl
lemma phaseKernel_mass_le (h : List (PhaseSample n N)) :
    (∑ v,phaseKernel n hn M N L h v) ≤ 1 := by
  by_cases hp : HistoryPositive n N h
  · simp only [phaseKernel,dif_pos hp,FiniteChain.sampleMass_total,phaseStart,plainLift_mass]
    exact restartLaw_mass_le n hn M L _ _ _ _
  · simp [phaseKernel,hp]
end ActualPhase
section PhaseSuccess
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
    (hE : M.E=Set.univ) (hR : M.eRank=(n:ℕ∞))
local notation "GS" => pairedSlots n
variable (N L : ℕ) (η : ℝ) (hη0 : 0<η) (hη1 : η ≤ 1/3)
include hE hR hη0 hη1 in
lemma phaseStart_warm (h : List (PhaseSample n N))
    (hh : SuccessfulHistory GS M n η (observedSets n N) h) (hj : h.length ≤ L) :
    let hp := successfulHistory_positive n hn M N η hη0.le hη1 h hh
    ∀ S,phaseStart n hn M N L h hp S ≤
      (10*(n:ℝ)^2)*chainWeight GS (storedWeights n N h h.length)
        (annealWeight M n h.length) S.val /
        chainTotal GS (storedWeights n N h h.length) (annealWeight M n h.length) := by
  intro hp S
  let good := successfulHistory_stored_good n hn M N η hη0.le hη1 h hh h.length le_rfl
  have hw := restartLaw_warm n hn M hE hR L (restartCap n L) (storedWeights n N h)
    (historyPositive_all n N h hp) h.length hj good
  simpa only [phaseStart,pairedSlots_length] using plainLift_warm GS (pairedSlots_fresh n)
    (pairedSlots_ne_nil n hn) (pairedSlots_cover n) (storedWeights n N h h.length)
    (annealWeight M n h.length) (annealWeight_pos M n h.length hn) good _ hw S
include hE hR hη0 hη1 in
lemma phaseStart_mass_lower (h : List (PhaseSample n N))
    (hh : SuccessfulHistory GS M n η (observedSets n N) h) (hj : h.length ≤ L) :
    let hp := successfulHistory_positive n hn M N η hη0.le hη1 h hh
    1-1/(100*(L+1:ℝ)) ≤ ∑ S,phaseStart n hn M N L h hp S := by
  intro hp
  have hm := restartLaw_missing_mass n hn M hE hR L (restartCap n L) (restartCap_pos n hn L)
    (storedWeights n N h) (historyPositive_all n N h hp) h.length hj
    (fun a ha => successfulHistory_stored_good n hn M N η hη0.le hη1 h hh a ha)
  have he := restartCap_loss n hn L h.length hj
  simp only [phaseStart,plainLift_mass]
  linarith
include hE hR hη0 hη1 in
lemma phaseKernel_good_mass
    (hN : (10:ℝ)^10*(L+1)*n^14/η^2 ≤ N)
    (h : List (PhaseSample n N)) (hh : SuccessfulHistory GS M n η (observedSets n N) h)
    (hj : h.length ≤ L) :
    1-1/(20*(L+1:ℝ)) ≤ ∑ v,FiniteExperiment.restrict (phaseKernel n hn M N L)
      (SuccessfulHistory GS M n η (observedSets n N)) h v := by
  let hp := successfulHistory_positive n hn M N η hη0.le hη1 h hh
  let good := successfulHistory_stored_good n hn M N η hη0.le hη1 h hh h.length le_rfl
  have hrho := annealRho_bounds n hn
  have hρ : 0<annealRho n := lt_of_lt_of_le (by norm_num) hrho.1
  have hsig := matroidWeight_signature M hE n hR (annealRho n^h.length)
    (pow_pos hρ _) (pow_le_one₀ hρ.le hrho.2.le)
  have hg : ∀ S : Set (Fin n ⊕ Fin n), PlainState GS S →
      1/2 ≤ annealRho n^(n-(M.eRk S).toNat) ∧ annealRho n^(n-(M.eRk S).toNat) ≤ 1 := by
    intro S _
    exact annealStep_bounds n (n-(M.eRk S).toNat) hn (Nat.sub_le _ _)
  have ha := accurate_phase_probability GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn)
    (pairedSlots_cover n) (storedWeights n N h h.length) (annealWeight M n h.length)
    (fun S => annealRho n^(n-(M.eRk S).toNat)) good (annealWeight_pos M n h.length hn)
    hsig hg (phaseStart n hn M N L h hp) (phaseStart_nonneg n hn M N L h hp)
    (by simpa only [pairedSlots_length] using phaseStart_warm n hn M hE hR N L η hη0 hη1 h hh hj)
    L N η hη0 (by simpa only [pairedSlots_length] using hN)
  have he : (∑ v,FiniteExperiment.restrict (phaseKernel n hn M N L)
      (SuccessfulHistory GS M n η (observedSets n N)) h v) =
      (phaseChain n hn M N h hp).pathProbability (phaseStart n hn M N L h hp) (N-1)
        (fun l => AccuratePhase GS (storedWeights n N h h.length) (annealWeight M n h.length)
          (fun S => annealRho n^(n-(M.eRk S).toNat)) η (l.map Subtype.val)) := by
    rw [← FiniteChain.sampleMass_event]
    apply Finset.sum_congr rfl
    intro v _
    simp only [FiniteExperiment.restrict,successfulHistory_snoc_iff GS M n η (observedSets n N) h v hh,
      phaseKernel,dif_pos hp,storedWeights_current,observedSets]
  rw [he]
  change (∑ S,phaseStart n hn M N L h hp S)-1/(32*(L+1:ℝ)) ≤
    (phaseChain n hn M N h hp).pathProbability _ _ _ at ha
  have hm := phaseStart_mass_lower n hn M hE hR N L η hη0 hη1 h hh hj
  have he' : 1/(100*(L+1:ℝ))+1/(32*(L+1:ℝ)) ≤ 1/(20*(L+1:ℝ)) := by
    have hl : 0<(L:ℝ)+1 := by positivity
    field_simp
    nlinarith
  linarith
include hE hR hη0 hη1 in

theorem actual_history_success
    (hN : (10:ℝ)^10*(L+1)*n^14/η^2 ≤ N) :
    19/20 ≤ FiniteExperiment.expect (phaseKernel n hn M N L) L []
      (fun h => if SuccessfulHistory GS M n η (observedSets n N) h then 1 else 0) := by
  have h := FiniteExperiment.good_probability_bounded (phaseKernel n hn M N L)
    (SuccessfulHistory GS M n η (observedSets n N)) (phaseKernel_nonneg n hn M N L)
    (phaseKernel_mass_le n hn M N L) L (1/(20*(L+1:ℝ))) (by positivity)
    (fun h hh hj => phaseKernel_good_mass n hn M hE hR N L η hη0 hη1 hN h hh hj.le)
    SuccessfulHistory.nil
  apply le_trans _ h
  have hl : 0<(L:ℝ)+1 := by positivity
  apply (le_sub_iff_add_le).mpr
  field_simp
  nlinarith
end PhaseSuccess
section HistoryEstimate
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance107 : Fintype Γ] [sectionInstance108 : DecidableEq Γ]
variable {X : Type*} (sample : X → List (Set Γ))
def historySample (h : List X) (j : ℕ) : List (Set Γ) := (h[j]?.map sample).getD []
omit sectionInstance107 sectionInstance108 in
lemma historySample_getElem [Fintype Γ] [DecidableEq Γ] (h : List X) (j : ℕ) (hj : j<h.length) :
    historySample sample h j=sample h[j] := by simp [historySample,List.getElem?_eq_getElem hj]
lemma successfulHistory_accurate (gs : List (Γ × Γ)) (M : Matroid Γ) (n : ℕ) (η : ℝ)
    (h : List X) (hh : SuccessfulHistory gs M n η sample h) (j : ℕ) (hj : j<h.length) :
    AccuratePhase gs (historyWeights gs sample (h.take j)) (annealWeight M n j)
      (fun S => annealRho n^(n-(M.eRk S).toNat)) η (historySample sample h j) := by
  have ht := successfulHistory_take gs M n η sample h hh j
  have hs := successfulHistory_take gs M n η sample h hh (j+1)
  rw [List.take_succ_eq_append_getElem hj] at hs
  have ha := (successfulHistory_snoc_iff gs M n η sample (h.take j) h[j] ht).mp hs
  simpa only [List.length_take,Nat.min_eq_left hj.le,historySample_getElem sample h j hj] using ha
end HistoryEstimate
section ActualHistoryEstimate
open scoped BigOperators Classical
variable (n : ℕ) (N L : ℕ) (M : Matroid (Fin n ⊕ Fin n))
noncomputable def historyEstimate (h : List (PhaseSample n N)) : ℝ :=
  (2:ℝ)^n * ∏ j ∈ Finset.range L,
    empiricalRatio (pairedSlots n) (fun S => annealRho n^(n-(M.eRk S).toNat))
      (historySample (observedSets n N) h j)
lemma historyEstimate_accuracy (hn : 0<n) (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε : ℝ) (hε0 : 0<ε) (hε1 : ε<1) (b : ℕ) (hb : (1/2:ℝ)^b ≤ ε/10)
    (hZ : 0<commonBaseCount M₁ M₂) (h : List (PhaseSample n N))
    (hlen : h.length=annealLength n b)
    (hh : SuccessfulHistory (pairedSlots n) (pairedMatroid M₁ M₂) n
      (annealTolerance ε (annealLength n b)) (observedSets n N) h) :
    (1-ε)*(commonBaseCount M₁ M₂:ℝ) ≤ historyEstimate n N (annealLength n b) (pairedMatroid M₁ M₂) h ∧
      historyEstimate n N (annealLength n b) (pairedMatroid M₁ M₂) h ≤ (1+ε)*(commonBaseCount M₁ M₂:ℝ) := by
  have hη0 : 0<annealTolerance ε (annealLength n b) := by unfold annealTolerance; positivity
  have hη1 : annealTolerance ε (annealLength n b) ≤ 1/3 := by
    unfold annealTolerance
    apply (div_le_iff₀ (by positivity : (0:ℝ)<32*((annealLength n b:ℝ)+1))).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) (annealLength n b)]
  have hp := successfulHistory_positive n hn (pairedMatroid M₁ M₂) N _ hη0.le hη1 h hh
  exact actual_estimator_accuracy hn M₁ M₂ hE₂ hr ε hε0 hε1 b hb hZ
    (storedWeights n N h) (historyPositive_all n N h hp) (historySample (observedSets n N) h)
    (fun j hj => successfulHistory_accurate (observedSets n N) (pairedSlots n) (pairedMatroid M₁ M₂)
      n (annealTolerance ε (annealLength n b)) h hh j (by omega))
lemma empirical_nonneg {Γ : Type*} (H : Set Γ → ℝ) (hH : ∀ S,0 ≤ H S) (l : List (Set Γ)) :
    0 ≤ empirical H l := by
  unfold empirical
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact List.sum_nonneg (fun x hx => by obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hx; exact hH S)
lemma empiricalRatio_nonneg {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (gs : List (Γ × Γ)) (g : Set Γ → ℝ) (hg : ∀ S,0 ≤ g S) (l : List (Set Γ)) :
    0 ≤ empiricalRatio gs g l := by
  unfold empiricalRatio
  apply div_nonneg
  · apply empirical_nonneg; intro S; unfold plainObservable; split_ifs; exact hg S; rfl
  · apply empirical_nonneg; intro S; unfold plainObservable; split_ifs <;> norm_num
lemma historyEstimate_nonneg (hn : 0<n) (h : List (PhaseSample n N)) :
    0 ≤ historyEstimate n N L M h := by
  apply mul_nonneg (by positivity)
  apply Finset.prod_nonneg
  intro j _
  exact empiricalRatio_nonneg _ _ (fun S => pow_nonneg (le_trans (by norm_num) (annealRho_bounds n hn).1) _) _
end ActualHistoryEstimate
section WitnessRestart
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n))
local notation "K" => pairedMatroid M₁ M₂
local notation "GS" => pairedSlots n
local notation "W" => (((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℝ)
def Witnessed (x : PlainIndex GS) : Prop := n-((K).eRk x.val.val).toNat=0
lemma witnessed_iff_common_base (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (x : PlainIndex GS) :
    Witnessed n M₁ M₂ x ↔ M₁.IsBase (Sum.inl ⁻¹' x.val.val) ∧ M₂.IsBase (Sum.inl ⁻¹' x.val.val) := by
  unfold Witnessed
  rw [plain_eq_transversal n x.val.val x.property]
  simpa only [preimage_inl_transversal,subsetDeficiency] using subsetDeficiency_zero M₁ M₂ hE₂ hr (Sum.inl ⁻¹' x.val.val)
lemma witnessed_count_pos (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (x : PlainIndex GS)
    (hx : Witnessed n M₁ M₂ x) : 0<commonBaseCount M₁ M₂ := by
  obtain ⟨h₁,h₂⟩ := (witnessed_iff_common_base n M₁ M₂ hE₂ hr x).mp hx
  unfold commonBaseCount
  rw [Nat.card_eq_fintype_card]
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨(Sum.inl ⁻¹' x.val.val).toFinset,by simpa using And.intro h₁ h₂⟩⟩
include hn in
lemma warm_witness_bad_mass (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε : ℝ) (_ : 0<ε) (b : ℕ) (hb : (1/2:ℝ)^b ≤ ε/10)
    (hZ : 0<commonBaseCount M₁ M₂) (w : W) (hw : ∀ p r,0<w p r)
    (ν : PlainIndex GS → ℝ)
    (hwarm : ∀ x,ν x ≤ 2*(actualTrace n hn K (annealLength n b) w hw).π x) :
    (∑ x,if Witnessed n M₁ M₂ x then 0 else ν x) ≤ ε/5 := by
  let q := annealRho n^annealLength n b
  have hρ := annealRho_bounds n hn
  have hq0 : 0 ≤ q := pow_nonneg (le_trans (by norm_num) hρ.1) _
  have hq1 : q ≤ 1 := pow_le_one₀ (le_trans (by norm_num) hρ.1) hρ.2.le
  have hc := (paired_partition_contamination M₁ M₂ hE₂ hr q hq0 hq1).1
  have hz : (1:ℝ) ≤ commonBaseCount M₁ M₂ := by exact_mod_cast hZ
  have hc1 : (1:ℝ) ≤ slotTotal GS (annealWeight K n (annealLength n b)) ∅ := hz.trans hc
  have hlocal : ∀ x : PlainIndex GS,(if Witnessed n M₁ M₂ x then 0 else ν x) ≤ 2*q := by
    intro x
    split_ifs with hx
    · positivity
    · have hd : 1 ≤ n-((K).eRk x.val.val).toNat := by unfold Witnessed at hx; omega
      have hpow : q^(n-((K).eRk x.val.val).toNat) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0 hq1 hd
      have hmu : (actualTrace n hn K (annealLength n b) w hw).π x ≤ q := by
        rw [actualTrace,metropolisTrace_pi]
        exact (div_le_self (pow_nonneg hq0 _) hc1).trans hpow
      exact (hwarm x).trans (by linarith)
  have hs := Finset.sum_le_sum (fun x (_ : x∈Finset.univ) => hlocal x)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,plainIndex_card,Nat.cast_pow,Nat.cast_ofNat] at hs
  have he := anneal_final_contamination n b hn ε hb
  dsimp only [q] at hs
  linarith
variable (N : ℕ)
noncomputable def witnessKernel (L : ℕ) (h : List (PhaseSample n N)) (x : PlainIndex GS) : ℝ :=
  if hp : HistoryPositive n N h then
    restartLaw n hn K L (restartCap n L) (storedWeights n N h) (historyPositive_all n N h hp) h.length x
  else 0
lemma witnessKernel_nonneg (L : ℕ) (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    0 ≤ witnessKernel n hn M₁ M₂ N L h x := by
  unfold witnessKernel
  split_ifs with hp
  · exact restartLaw_nonneg n hn K L _ _ _ _ x
  · rfl
lemma witnessKernel_mass_le (L : ℕ) (h : List (PhaseSample n N)) :
    (∑ x,witnessKernel n hn M₁ M₂ N L h x) ≤ 1 := by
  unfold witnessKernel
  split_ifs with hp
  · exact restartLaw_mass_le n hn K L _ _ _ _
  · simp
include hn in
lemma witnessKernel_good_mass (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε : ℝ) (hε0 : 0<ε) (hε1 : ε<1) (b : ℕ) (hb : (1/2:ℝ)^b ≤ ε/10)
    (hZ : 0<commonBaseCount M₁ M₂) (h : List (PhaseSample n N))
    (hlen : h.length=annealLength n b)
    (hh : SuccessfulHistory GS K n (annealTolerance ε (annealLength n b)) (observedSets n N) h) :
    79/100 ≤ ∑ x,if Witnessed n M₁ M₂ x then witnessKernel n hn M₁ M₂ N (annealLength n b) h x else 0 := by
  let L := annealLength n b
  let η := annealTolerance ε L
  have hη0 : 0<η := by dsimp only [η,annealTolerance]; positivity
  have hη1 : η ≤ 1/3 := by
    dsimp only [η,annealTolerance]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<32*((L:ℝ)+1))).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hE := paired_ground M₁ M₂ hE₁ hE₂
  have hR : (K).eRank=(n:ℕ∞) := by simpa using paired_eRank M₁ M₂ hE₂ hr
  let hp := successfulHistory_positive n hn K N η hη0.le hη1 h hh
  have hg := successfulHistory_stored_good n hn K N η hη0.le hη1 h hh h.length le_rfl
  have hW := restartLaw_warm n hn K hE hR L (restartCap n L) (storedWeights n N h)
    (historyPositive_all n N h hp) h.length (by rw [hlen]) hg
  have hbad := warm_witness_bad_mass n hn M₁ M₂ hE₂ hr ε hε0 b hb hZ
    (storedWeights n N h h.length) (hp h.length le_rfl)
    (witnessKernel n hn M₁ M₂ N L h) (by
      intro x
      simpa only [witnessKernel,dif_pos hp,hlen] using hW x)
  have hm := phaseStart_mass_lower n hn K hE hR N L η hη0 hη1 h hh (by rw [hlen])
  simp only [phaseStart,plainLift_mass] at hm
  have hsplit : (∑ x,if Witnessed n M₁ M₂ x then witnessKernel n hn M₁ M₂ N L h x else 0)+
      (∑ x,if Witnessed n M₁ M₂ x then 0 else witnessKernel n hn M₁ M₂ N L h x)=
      ∑ x,witnessKernel n hn M₁ M₂ N L h x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> simp
  have hsmall : 1/(100*(L+1:ℝ)) ≤ 1/100 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<100*(L+1:ℝ))).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hm' : 99/100 ≤ ∑ x,witnessKernel n hn M₁ M₂ N L h x := by
    simp only [witnessKernel,dif_pos hp]
    linarith
  change 79/100 ≤ ∑ x,if Witnessed n M₁ M₂ x then witnessKernel n hn M₁ M₂ N L h x else 0
  linarith
end WitnessRestart
namespace FiniteExperiment
open scoped BigOperators Classical
variable {X : Type*} [Fintype X]
lemma expect_mul_left (K : List X → X → ℝ) (r : ℝ) (φ : List X → ℝ) (t : ℕ) (h : List X) :
    expect K t h (fun l => r*φ l)=r*expect K t h φ := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    simp only [expect,ih]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
lemma expect_mono_length (K : List X → X → ℝ) (hK : ∀ h x,0 ≤ K h x)
    (φ ψ : List X → ℝ) (t : ℕ) (h : List X)
    (hh : ∀ l,l.length=h.length+t → φ l ≤ ψ l) :
    expect K t h φ ≤ expect K t h ψ := by
  induction t generalizing h with
  | zero => exact hh h (by simp)
  | succ t ih =>
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (hK h x)
    apply ih
    intro l hl
    apply hh l
    simp only [List.length_append,List.length_singleton] at hl
    omega
end FiniteExperiment
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ)
local notation "K" => pairedMatroid M₁ M₂
local notation "GS" => pairedSlots n
noncomputable def guardedEstimate (h : List (PhaseSample n N)) (x : PlainIndex GS) : ℝ :=
  if Witnessed n M₁ M₂ x then historyEstimate n N L K h else 0
include hn in
lemma guardedEstimate_nonneg (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    0 ≤ guardedEstimate n M₁ M₂ N L h x := by
  unfold guardedEstimate
  split_ifs
  · exact historyEstimate_nonneg n N L K hn h
  · rfl
lemma guardedEstimate_zero (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (hZ : commonBaseCount M₁ M₂=0) (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    guardedEstimate n M₁ M₂ N L h x=0 := by
  unfold guardedEstimate
  apply if_neg
  intro hx
  have hp := witnessed_count_pos n M₁ M₂ hE₂ hr x hx
  omega
noncomputable def actualRealSuccess (ε : ℝ) : ℝ :=
  FiniteExperiment.expect (phaseKernel n hn K N L) L [] (fun h =>
    ∑ x,if (1-ε)*(commonBaseCount M₁ M₂:ℝ) ≤ guardedEstimate n M₁ M₂ N L h x ∧
      guardedEstimate n M₁ M₂ N L h x ≤ (1+ε)*(commonBaseCount M₁ M₂:ℝ)
      then witnessKernel n hn M₁ M₂ N L h x else 0)

theorem real_annealing_success (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr : M₁.eRank=M₂.eRank) (ε : ℝ) (hε0 : 0<ε) (hε1 : ε<1)
    (b : ℕ) (hb : (1/2:ℝ)^b ≤ ε/10) (hZ : 0<commonBaseCount M₁ M₂)
    (hN : (10:ℝ)^10*(annealLength n b+1)*n^14/(annealTolerance ε (annealLength n b))^2 ≤ N) :
    3/4 ≤ actualRealSuccess n hn M₁ M₂ N (annealLength n b) ε := by
  let L := annealLength n b
  let η := annealTolerance ε L
  have hη0 : 0<η := by dsimp only [η,annealTolerance]; positivity
  have hη1 : η ≤ 1/3 := by
    dsimp only [η,annealTolerance]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<32*((L:ℝ)+1))).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hE := paired_ground M₁ M₂ hE₁ hE₂
  have hR : (K).eRank=(n:ℕ∞) := by simpa using paired_eRank M₁ M₂ hE₂ hr
  let Good := SuccessfulHistory GS K n η (observedSets n N)
  have hmain := actual_history_success n hn K hE hR N L η hη0 hη1 hN
  have hmono := FiniteExperiment.expect_mono_length (phaseKernel n hn K N L)
    (phaseKernel_nonneg n hn K N L)
    (fun h => (79/100)*(if Good h then 1 else 0))
    (fun h => ∑ x,if (1-ε)*(commonBaseCount M₁ M₂:ℝ) ≤ guardedEstimate n M₁ M₂ N L h x ∧
      guardedEstimate n M₁ M₂ N L h x ≤ (1+ε)*(commonBaseCount M₁ M₂:ℝ)
      then witnessKernel n hn M₁ M₂ N L h x else 0) L [] (by
      intro h hlen
      have hlen' : h.length=L := by simpa using hlen
      by_cases hh : Good h
      · simp only [if_pos hh,mul_one]
        have he := historyEstimate_accuracy n N hn M₁ M₂ hE₂ hr ε hε0 hε1 b hb hZ h hlen' hh
        apply (witnessKernel_good_mass n hn M₁ M₂ N hE₁ hE₂ hr ε hε0 hε1 b hb hZ h hlen' hh).trans
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : Witnessed n M₁ M₂ x
        · simp only [guardedEstimate,if_pos hx]
          rw [if_pos he]
        · simp only [if_neg hx]
          split_ifs
          · exact witnessKernel_nonneg n hn M₁ M₂ N L h x
          · rfl
      · simp only [if_neg hh,mul_zero]
        exact Finset.sum_nonneg (fun x _ => by
          split_ifs
          · exact witnessKernel_nonneg n hn M₁ M₂ N L h x
          · rfl))
  rw [FiniteExperiment.expect_mul_left] at hmono
  change 3/4 ≤ actualRealSuccess n hn M₁ M₂ N L ε
  apply le_trans _ hmono
  have h := mul_le_mul_of_nonneg_left hmain (by norm_num : (0:ℝ) ≤ 79/100)
  norm_num at h ⊢
  exact le_trans (by norm_num) h

end

section

open scoped BigOperators Classical
abbrev BitWord (h : ℕ) := Fin h → Bool

def wordEquiv : (h : ℕ) → BitWord h ≃ Fin (2^h)
  | 0 => { toFun := fun _ => 0
           invFun := fun _ => Fin.elim0
           left_inv := fun _ => Subsingleton.elim _ _
           right_inv := by
             intro i
             apply Fin.ext
             have hi : i.val < 1 := by exact i.isLt
             change 0=i.val
             omega }
  | h+1 => (Fin.consEquiv (fun _ : Fin (h+1) => Bool)).symm |>.trans
      ((Equiv.prodCongr finTwoEquiv.symm (wordEquiv h)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ]; omega : 2*2^h=2^(h+1)))))
noncomputable def uniformAverage {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x,f x)/(Fintype.card X:ℝ)
lemma uniformAverage_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) : uniformAverage (fun x => f (e x))=uniformAverage f := by
  rw [uniformAverage,uniformAverage,e.sum_comp,Fintype.card_congr e]
lemma uniformAverage_const {X : Type*} [Fintype X] [Nonempty X] (r : ℝ) :
    uniformAverage (fun _ : X => r)=r := by
  have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast ne_of_gt (Fintype.card_pos)
  simp [uniformAverage,h]
lemma uniformAverage_add {X : Type*} [Fintype X] (f g : X → ℝ) :
    uniformAverage (fun x => f x+g x)=uniformAverage f+uniformAverage g := by
  simp [uniformAverage,Finset.sum_add_distrib,add_div]
lemma uniformAverage_mul_left {X : Type*} [Fintype X] (r : ℝ) (f : X → ℝ) :
    uniformAverage (fun x => r*f x)=r*uniformAverage f := by
  simp [uniformAverage,← Finset.mul_sum,mul_div_assoc]
lemma uniformAverage_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    uniformAverage f=uniformAverage (fun x => uniformAverage (fun y => f (x,y))) := by
  simp only [uniformAverage,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  rw [← Finset.sum_div]
  ring
lemma uniformAverage_fin_succ {X : Type*} [Fintype X] (D : ℕ)
    (f : (Fin (D+1) → X) → ℝ) :
    uniformAverage f=uniformAverage (fun x => uniformAverage (fun rest => f (Fin.cons x rest))) := by
  rw [← uniformAverage_equiv (Fin.consEquiv (fun _ : Fin (D+1) => X)) f,uniformAverage_prod]
  rfl

def boundedUniform (v h : ℕ) : (D : ℕ) → (Fin D → BitWord h) → Option (Fin v)
  | 0,_ => none
  | D+1,bits =>
      let x := wordEquiv h (bits 0)
      if hx : x.val < v then some ⟨x.val,hx⟩ else boundedUniform v h D (Fin.tail bits)
noncomputable def rejectionRate (v h : ℕ) : ℝ := (2^h-v:ℕ)/(2:ℝ)^h
lemma acceptedCard (v T : ℕ) (hv : v≤T) :
    Fintype.card {x : Fin T // x.val < v}=v := by
  let e : {x : Fin T // x.val < v} ≃ Fin v :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,lt_of_lt_of_le x.isLt hv⟩,x.isLt⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }
  simpa using Fintype.card_congr e
lemma rejectedCard (v T : ℕ) (hv : v≤T) :
    Fintype.card {x : Fin T // ¬x.val < v}=T-v := by
  rw [Fintype.card_subtype_compl,acceptedCard v T hv,Fintype.card_fin]
lemma sum_ite_count {X : Type*} [Fintype X] (p : X → Prop) [DecidablePred p] (r : ℝ) :
    (∑ x,if p x then r else 0)=(Fintype.card {x // p x}:ℝ)*r := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  congr 1
  exact_mod_cast (Fintype.card_subtype p).symm
lemma one_trial_none (v h : ℕ) (hv : v≤2^h) (r : ℝ) :
    uniformAverage (fun bits : BitWord h => if (wordEquiv h bits).val < v then 0 else r)=
      rejectionRate v h*r := by
  rw [uniformAverage_equiv (wordEquiv h) (fun x => if x.val<v then 0 else r)]
  unfold uniformAverage rejectionRate
  have he : (∑ x : Fin (2^h),if x.val<v then (0:ℝ) else r)=(2^h-v:ℕ)*r := by
    calc
      _ = ∑ x : Fin (2^h),if ¬x.val<v then r else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : x.val<v <;> simp [hx]
      _ = _ := by rw [sum_ite_count,rejectedCard _ _ hv]
  rw [he,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  ring
lemma one_trial_some (v h : ℕ) (hv : v≤2^h) (a : Fin v) (r : ℝ) :
    uniformAverage (fun bits : BitWord h =>
      if hx : (wordEquiv h bits).val<v then
        (if (⟨(wordEquiv h bits).val,hx⟩ : Fin v)=a then (1:ℝ) else 0)
      else r) = 1/(2:ℝ)^h+rejectionRate v h*r := by
  let aT : Fin (2^h) := ⟨a.val,lt_of_lt_of_le a.isLt hv⟩
  have he : (fun bits : BitWord h =>
      if hx : (wordEquiv h bits).val<v then
        (if (⟨(wordEquiv h bits).val,hx⟩ : Fin v)=a then (1:ℝ) else 0)
      else r) = fun bits => (if wordEquiv h bits=aT then 1 else 0)+
        (if (wordEquiv h bits).val<v then 0 else r) := by
    funext bits
    by_cases hx : (wordEquiv h bits).val<v
    · have he : (⟨(wordEquiv h bits).val,hx⟩ : Fin v)=a ↔ wordEquiv h bits=aT := by
        simp only [Fin.ext_iff,aT]
      simp [hx,he]
    · have he : wordEquiv h bits≠aT := by
        intro hh
        have ht : (wordEquiv h bits).val=a.val := congrArg Fin.val hh
        exact hx (ht ▸ a.isLt)
      simp [hx,he]
  rw [he,uniformAverage_add,one_trial_none v h hv r]
  congr 1
  rw [uniformAverage_equiv (wordEquiv h) (fun x => if x=aT then 1 else 0)]
  simp [uniformAverage,aT]
lemma boundedUniform_failure (v h D : ℕ) (hv : v≤2^h) :
    uniformAverage (fun bits => if boundedUniform v h D bits=none then (1:ℝ) else 0)=
      rejectionRate v h^D := by
  induction D with
  | zero => simp [boundedUniform,uniformAverage_const]
  | succ D ih =>
    rw [uniformAverage_fin_succ]
    have he : (fun x : BitWord h => uniformAverage (fun rest : Fin D → BitWord h =>
        if boundedUniform v h (D+1) (Fin.cons x rest)=none then (1:ℝ) else 0)) =
        fun x => if (wordEquiv h x).val<v then 0 else rejectionRate v h^D := by
      funext x
      by_cases hx : (wordEquiv h x).val<v
      · simp only [boundedUniform,Fin.cons_zero,dif_pos hx,Option.some_ne_none,ite_false,if_pos hx]
        try simp only [Fin.ext_iff]
        apply uniformAverage_const
      · simpa [boundedUniform,hx] using ih
    rw [he,one_trial_none v h hv,pow_succ']
lemma rejectionRate_bounds (v h : ℕ) (hv : v≤2^h) (hhalf : 2^h≤2*v) :
    0≤rejectionRate v h ∧ rejectionRate v h≤1/2 := by
  have hT : (0:ℝ)<(2:ℝ)^h := by positivity
  have hc : ((2^h-v:ℕ):ℝ)=(2:ℝ)^h-v := by rw [Nat.cast_sub hv,Nat.cast_pow,Nat.cast_ofNat]
  have hh : (2:ℝ)^h≤2*(v:ℝ) := by exact_mod_cast hhalf
  unfold rejectionRate
  constructor
  · positivity
  · rw [hc,div_le_iff₀ hT]; linarith
lemma boundedUniform_failure_bound (v h D : ℕ) (hv : v≤2^h) (hhalf : 2^h≤2*v) :
    uniformAverage (fun bits => if boundedUniform v h D bits=none then (1:ℝ) else 0)≤(1/2:ℝ)^D := by
  rw [boundedUniform_failure v h D hv]
  exact pow_le_pow_left₀ (rejectionRate_bounds v h hv hhalf).1
    (rejectionRate_bounds v h hv hhalf).2 D
lemma clog_trial_size (v : ℕ) (hv : 0<v) : v≤2^Nat.clog 2 v ∧ 2^Nat.clog 2 v≤2*v := by
  refine ⟨Nat.le_pow_clog (by norm_num) v,?_⟩
  by_cases h : v=1
  · subst v; norm_num
  have hv' : 1<v := by omega
  have hh := Nat.pow_pred_clog_lt_self (by norm_num : 1<2) hv'
  have hc := Nat.clog_pos (by norm_num : 1<2) hv'
  have hp : Nat.clog 2 v=(Nat.clog 2 v).pred+1 := by exact (Nat.succ_pred_eq_of_pos hc).symm
  rw [hp,pow_succ]
  omega
lemma boundedUniform_probability (v h D : ℕ) (hv : v ≤ 2^h) (hv0 : 0 < v) (a : Fin v) :
    uniformAverage (fun bits => if boundedUniform v h D bits=some a then (1:ℝ) else 0)=
      (1-rejectionRate v h^D)/(v:ℝ) := by
  have hv' : (v:ℝ)≠0 := by exact_mod_cast ne_of_gt hv0
  have hT : (2:ℝ)^h≠0 := by positivity
  induction D with
  | zero => simp [boundedUniform,uniformAverage_const]
  | succ D ih =>
    rw [uniformAverage_fin_succ]
    have he : (fun x : BitWord h => uniformAverage (fun rest : Fin D → BitWord h =>
        if boundedUniform v h (D+1) (Fin.cons x rest)=some a then (1:ℝ) else 0)) =
        fun x => if hx : (wordEquiv h x).val<v then
          (if (⟨(wordEquiv h x).val,hx⟩ : Fin v)=a then 1 else 0)
          else (1-rejectionRate v h^D)/(v:ℝ) := by
      funext x
      by_cases hx : (wordEquiv h x).val<v
      · simp only [boundedUniform,Fin.cons_zero,dif_pos hx,Option.some.injEq,]
        try simp only [Fin.ext_iff]
        apply uniformAverage_const
      · simpa [boundedUniform,hx] using ih
    rw [he,one_trial_some v h hv]
    have hr : rejectionRate v h=1-(v:ℝ)/(2:ℝ)^h := by
      unfold rejectionRate
      rw [Nat.cast_sub hv,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
    rw [pow_succ]
    calc
      _ = ((v:ℝ)/(2:ℝ)^h+rejectionRate v h-rejectionRate v h^D*rejectionRate v h)/v := by
        field_simp ; ring
      _ = _ := by rw [hr]; ring
lemma uniformAverage_sum {X J : Type*} [Fintype X] [Fintype J] (f : J → X → ℝ) :
    uniformAverage (fun x => ∑ j,f j x)=∑ j,uniformAverage (f j) := by
  unfold uniformAverage
  rw [Finset.sum_comm,Finset.sum_div]

lemma boundedUniform_law (v h D : ℕ) (hv : v ≤ 2^h) (hv0 : 0 < v) (φ : Option (Fin v) → ℝ) :
    uniformAverage (fun bits => φ (boundedUniform v h D bits)) =
      rejectionRate v h^D*φ none + (1-rejectionRate v h^D)*uniformAverage (fun a => φ (some a)) := by
  have he : (fun bits => φ (boundedUniform v h D bits)) = fun bits =>
      φ none*(if boundedUniform v h D bits=none then 1 else 0) +
        ∑ a : Fin v,φ (some a)*(if boundedUniform v h D bits=some a then 1 else 0) := by
    funext bits
    cases e : boundedUniform v h D bits with
    | none => simp
    | some a => simp
  rw [he,uniformAverage_add,uniformAverage_mul_left,boundedUniform_failure v h D hv,
    uniformAverage_sum]
  simp_rw [uniformAverage_mul_left,boundedUniform_probability v h D hv hv0]
  rw [← Finset.sum_mul]
  unfold uniformAverage
  rw [Fintype.card_fin]
  ring

lemma uniformAverage_nonneg {X : Type*} [Fintype X] (f : X → ℝ)
    (hf : ∀ x,0≤f x) : 0≤uniformAverage f := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg _)
lemma uniformAverage_mono {X : Type*} [Fintype X] (f g : X → ℝ)
    (hfg : ∀ x,f x≤g x) : uniformAverage f≤uniformAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hfg x)) (Nat.cast_nonneg _)
lemma uniformAverage_sub_const {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (r : ℝ) :
    uniformAverage (fun x => f x-r)=uniformAverage f-r := by
  unfold uniformAverage
  rw [Finset.sum_sub_distrib,sub_div]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h : (Fintype.card X:ℝ)≠0 := by exact_mod_cast ne_of_gt (Fintype.card_pos)
  field_simp

def bitPrefix (h H : ℕ) (hh : h≤H) (w : BitWord H) : BitWord h :=
  fun i => w ⟨i.val,lt_of_lt_of_le i.isLt hh⟩
lemma uniformAverage_bitPrefix (h H : ℕ) (hh : h≤H) (φ : BitWord h → ℝ) :
    uniformAverage (fun w => φ (bitPrefix h H hh w))=uniformAverage φ := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [← uniformAverage_equiv (Fin.appendEquiv h t) (fun w => φ (bitPrefix h (h+t) hh w)),uniformAverage_prod]
  have he : ∀ a : BitWord h,∀ b : BitWord t,bitPrefix h (h+t) hh ((Fin.appendEquiv h t) (a,b))=a := by
    intro a b
    funext i
    change Fin.append a b (Fin.castAdd t i)=a i
    simp
  simp_rw [he,uniformAverage_const]
lemma uniformAverage_prefixTrials (h H D : ℕ) (hh : h≤H)
    (φ : (Fin D → BitWord h) → ℝ) :
    uniformAverage (fun w : Fin D → BitWord H => φ (fun d => bitPrefix h H hh (w d)))=uniformAverage φ := by
  induction D with
  | zero =>
    have he : ∀ w : Fin 0 → BitWord H,(fun d => bitPrefix h H hh (w d))=(fun d : Fin 0 => Fin.elim0 d) := by
      intro w; funext d; exact Fin.elim0 d
    have hf : ∀ w : Fin 0 → BitWord h,w=(fun d : Fin 0 => Fin.elim0 d) := by
      intro w; funext d; exact Fin.elim0 d
    simp_rw [he]
    rw [uniformAverage_const]
    conv_rhs => arg 1; ext w; rw [hf w]
    rw [uniformAverage_const]
  | succ D ih =>
    rw [uniformAverage_fin_succ,uniformAverage_fin_succ]
    have he : ∀ x : BitWord H,∀ xs : Fin D → BitWord H,
        (fun d : Fin (D+1) => bitPrefix h H hh ((Fin.cons x xs : Fin (D+1) → BitWord H) d))=
        Fin.cons (bitPrefix h H hh x) (fun d => bitPrefix h H hh (xs d)) := by
      intro x xs; funext d; refine Fin.cases ?_ (fun i => ?_) d <;> rfl
    simp_rw [he]
    have hhφ : ∀ x : BitWord H,
        uniformAverage (fun xs : Fin D → BitWord H => φ (Fin.cons (bitPrefix h H hh x) (fun d => bitPrefix h H hh (xs d))))=
        uniformAverage (fun xs : Fin D → BitWord h => φ (Fin.cons (bitPrefix h H hh x) xs)) := by
      intro x
      exact ih (fun xs => φ (Fin.cons (bitPrefix h H hh x) xs))
    simp_rw [hhφ]
    exact uniformAverage_bitPrefix h H hh (fun x => uniformAverage (fun xs => φ (Fin.cons x xs)))

inductive DrawTree (A : Type*) where
  | leaf (a : A)
  | draw (v : ℕ) (next : Fin (v+1) → DrawTree A)
namespace DrawTree

section
open scoped BigOperators Classical
variable {A : Type*}
noncomputable def expectation (φ : A → ℝ) : DrawTree A → ℝ
  | .leaf a => φ a
  | .draw _ k => uniformAverage (fun i => expectation φ (k i))
lemma expectation_nonneg (φ : A → ℝ) (hφ : ∀ a,0≤φ a) (t : DrawTree A) :
    0≤t.expectation φ := by
  induction t with
  | leaf a => exact hφ a
  | draw v k ih => exact uniformAverage_nonneg _ ih
lemma expectation_le_one (φ : A → ℝ) (hφ : ∀ a,φ a≤1) (t : DrawTree A) :
    t.expectation φ≤1 := by
  induction t with
  | leaf a => exact hφ a
  | draw v k ih =>
    have h := uniformAverage_mono _ (fun _ : Fin (v+1) => 1) ih
    simpa only [expectation,uniformAverage_const] using h

def Fits (H : ℕ) : ℕ → DrawTree A → Prop
  | _,.leaf _ => True
  | 0,.draw _ _ => False
  | M+1,.draw v k => Nat.clog 2 (v+1)≤H ∧ ∀ i,Fits H M (k i)

def run (H D : ℕ) : (M : ℕ) → DrawTree A → (Fin M → Fin D → BitWord H) → Option A
  | _,.leaf a,_ => some a
  | 0,.draw _ _,_ => none
  | M+1,.draw v k,bits =>
    if hh : Nat.clog 2 (v+1)≤H then
      match boundedUniform (v+1) (Nat.clog 2 (v+1)) D
        (fun d => bitPrefix _ H hh (bits 0 d)) with
      | none => none
      | some a => run H D M (k a) (Fin.tail bits)
    else none

def optionValue (φ : A → ℝ) : Option A → ℝ
  | none => 0
  | some a => φ a
lemma run_draw_average (H D M v : ℕ) (k : Fin (v+1) → DrawTree A)
    (hh : Nat.clog 2 (v+1)≤H) (φ : A → ℝ) :
    uniformAverage (fun bits => optionValue φ (run H D (M+1) (.draw v k) bits))=
      (1-rejectionRate (v+1) (Nat.clog 2 (v+1))^D)*
        uniformAverage (fun a : Fin (v+1) => uniformAverage
          (fun rest => optionValue φ (run H D M (k a) rest))) := by
  rw [uniformAverage_fin_succ]
  simp only [run,dif_pos hh,Fin.cons_zero,Fin.tail_cons]
  let ψ : Option (Fin (v+1)) → ℝ := fun z => match z with
    | none => 0
    | some a => uniformAverage (fun rest => optionValue φ (run H D M (k a) rest))
  have he : (fun x : Fin D → BitWord H => uniformAverage
      (fun rest : Fin M → Fin D → BitWord H => optionValue φ
        (match boundedUniform (v+1) (Nat.clog 2 (v+1)) D
          (fun d => bitPrefix _ H hh (x d)) with
         | none => none
         | some a => run H D M (k a) rest))) =
      fun x => ψ (boundedUniform (v+1) (Nat.clog 2 (v+1)) D
          (fun d => bitPrefix _ H hh (x d))) := by
    funext x
    cases hz : boundedUniform (v+1) (Nat.clog 2 (v+1)) D
      (fun d => bitPrefix _ H hh (x d)) with
    | none => exact uniformAverage_const 0
    | some a => rfl
  rw [he,uniformAverage_prefixTrials _ _ D hh (fun w => ψ (boundedUniform (v+1) (Nat.clog 2 (v+1)) D w))]
  rw [boundedUniform_law _ _ _ (clog_trial_size _ (by omega)).1 (by omega)]
  simp only [ψ,mul_zero,zero_add]

theorem run_lower (H D M : ℕ) (t : DrawTree A) (ht : Fits H M t)
    (φ : A → ℝ) (_ : ∀ a,0≤φ a) (hφ1 : ∀ a,φ a≤1) :
    t.expectation φ-(M:ℝ)*(1/2:ℝ)^D ≤
      uniformAverage (fun bits => optionValue φ (run H D M t bits)) := by
  induction M generalizing t with
  | zero =>
    cases t with
    | leaf a => simp [run,optionValue,expectation,uniformAverage_const]
    | draw v k => exact False.elim ht
  | succ M ih =>
    cases t with
    | leaf a =>
      simp only [expectation,run,optionValue,uniformAverage_const]
      have h : 0 ≤ ((M+1:ℕ):ℝ)*(1/2:ℝ)^D := by positivity
      linarith
    | draw v k =>
      obtain ⟨hh,hk⟩ := ht
      rw [run_draw_average H D M v k hh φ]
      have hlocal := uniformAverage_mono
        (fun a => (k a).expectation φ-(M:ℝ)*(1/2:ℝ)^D)
        (fun a => uniformAverage (fun bits => optionValue φ (run H D M (k a) bits)))
        (fun a => ih (k a) (hk a))
      rw [uniformAverage_sub_const] at hlocal
      let r := rejectionRate (v+1) (Nat.clog 2 (v+1))^D
      have hb := rejectionRate_bounds (v+1) (Nat.clog 2 (v+1))
        (clog_trial_size _ (by omega)).1 (clog_trial_size _ (by omega)).2
      have hr0 : 0≤r := pow_nonneg hb.1 D
      have hr : r≤(1/2:ℝ)^D := pow_le_pow_left₀ hb.1 hb.2 D
      have hr1 : r≤1 := hr.trans (pow_le_one₀ (by norm_num) (by norm_num))
      have hE : uniformAverage (fun a => (k a).expectation φ)≤1 :=
        expectation_le_one φ hφ1 (.draw v k)
      have hmul := mul_le_mul_of_nonneg_left hlocal (sub_nonneg.mpr hr1)
      have hz : 0≤(M:ℝ)*(1/2:ℝ)^D := by positivity
      change _ ≤ (1-r)*_
      change uniformAverage (fun a => (k a).expectation φ)-((M+1:ℕ):ℝ)*(1/2:ℝ)^D ≤ _
      push_cast
      nlinarith [mul_nonneg hr0 hz,mul_nonneg hr0 (sub_nonneg.mpr hE)]
end
open scoped BigOperators Classical
variable {A B : Type*}
def bind : DrawTree A → (A → DrawTree B) → DrawTree B
  | .leaf a,k => k a
  | .draw v f,k => .draw v (fun i => (f i).bind k)
def map (f : A → B) (t : DrawTree A) : DrawTree B := t.bind (fun a => .leaf (f a))
lemma expectation_bind (t : DrawTree A) (k : A → DrawTree B) (φ : B → ℝ) :
    (t.bind k).expectation φ=t.expectation (fun a => (k a).expectation φ) := by
  induction t with
  | leaf a => rfl
  | draw v f ih => simp only [bind,expectation,ih]
lemma expectation_map (t : DrawTree A) (f : A → B) (φ : B → ℝ) :
    (t.map f).expectation φ=t.expectation (fun a => φ (f a)) := by
  rw [map,expectation_bind]; rfl
lemma fits_mono_steps (H M M' : ℕ) (hM : M≤M') (t : DrawTree A) (ht : Fits H M t) :
    Fits H M' t := by
  induction M generalizing M' t with
  | zero => cases t <;> simp_all [Fits]
  | succ M ih =>
    cases t with
    | leaf a => simp [Fits]
    | draw v f =>
      cases M' with
      | zero => omega
      | succ M' => exact ⟨ht.1,fun i => ih M' (by omega) (f i) (ht.2 i)⟩
lemma fits_bind (H M N : ℕ) (t : DrawTree A) (k : A → DrawTree B)
    (ht : Fits H M t) (hk : ∀ a,Fits H N (k a)) : Fits H (M+N) (t.bind k) := by
  induction M generalizing t with
  | zero => cases t with
    | leaf a => simpa only [bind,Nat.zero_add] using hk a
    | draw v f => exact False.elim ht
  | succ M ih =>
    cases t with
    | leaf a => exact fits_mono_steps H N (M+1+N) (by omega) (k a) (hk a)
    | draw v f =>
      have he : M+1+N=(M+N)+1 := by omega
      rw [he]
      exact ⟨ht.1,fun i => ih (f i) (ht.2 i)⟩

def rationalCoin (a v : ℕ) : DrawTree Bool :=
  .draw v (fun i => .leaf (decide (i.val<a)))
lemma rationalCoin_expectation (a v : ℕ) (ha : a≤v+1) (φ : Bool → ℝ) :
    (rationalCoin a v).expectation φ=
      (a:ℝ)/(v+1:ℕ)*φ true+(1-(a:ℝ)/(v+1:ℕ))*φ false := by
  change uniformAverage (fun i : Fin (v+1) => φ (decide (i.val<a)))=_
  have he : (fun i : Fin (v+1) => φ (decide (i.val<a)))=
      fun i => φ false+if i.val<a then φ true-φ false else 0 := by
    funext i; by_cases h : i.val<a <;> simp [h]
  rw [he,uniformAverage_add,uniformAverage_const]
  unfold uniformAverage
  rw [sum_ite_count,acceptedCard a (v+1) ha,Fintype.card_fin]
  have hv : ((v+1:ℕ):ℝ)≠0 := by positivity
  field_simp
  ; ring
lemma rationalCoin_fits (a v H : ℕ) (hh : Nat.clog 2 (v+1)≤H) :
    Fits H 1 (rationalCoin a v) := ⟨hh,fun _ => trivial⟩
def bernoulli (p : ℚ) : DrawTree Bool := rationalCoin p.num.natAbs (p.den-1)
lemma bernoulli_expectation (p : ℚ) (hp0 : 0≤p) (hp1 : p≤1) (φ : Bool → ℝ) :
    (bernoulli p).expectation φ=(p:ℝ)*φ true+(1-(p:ℝ))*φ false := by
  have hd : p.den-1+1=p.den := by have h := p.den_pos; omega
  have hn : (p.num.natAbs:ℤ)=p.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hp0)
  have hnr : (p.num.natAbs:ℝ)=(p.num:ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℝ)) hn
  have he : (p.num.natAbs:ℝ)/(p.den:ℝ)=(p:ℝ) := by rw [hnr,Rat.cast_def]
  have ha : p.num.natAbs≤p.den := by
    have hd' : (0:ℝ)<p.den := by exact_mod_cast p.den_pos
    have hp1' : (p:ℝ)≤1 := by exact_mod_cast hp1
    have hh' : (p.num.natAbs:ℝ)≤p.den := by
      have h := (div_le_iff₀ hd').mp (he.symm ▸ hp1')
      simpa only [one_mul] using h
    exact_mod_cast hh'
  unfold bernoulli
  rw [rationalCoin_expectation _ _ (by omega),hd,he]
lemma bernoulli_fits (p : ℚ) (H : ℕ) (hh : Nat.clog 2 p.den≤H) :
    Fits H 1 (bernoulli p) := by
  unfold bernoulli
  apply rationalCoin_fits
  have hd : p.den-1+1=p.den := by have h := p.den_pos; omega
  simpa only [hd] using hh
end DrawTree

section MetropolisSampling
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance110 : Fintype Γ] [sectionInstance111 : DecidableEq Γ]
abbrev ExchangeChoice (S : Set Γ) := ↥S × ↥(Sᶜ)
def exchangedSet (S : Set Γ) (a : ExchangeChoice S) : Set Γ := insert a.2.val (S\{a.1.val})
omit sectionInstance110 in
lemma exchangedSet_adjacent [Fintype Γ] (S : Set Γ) (a : ExchangeChoice S) :
    ExchangeAdjacent S (exchangedSet S a) := by
  refine ⟨S\{a.1.val},a.1.val,a.2.val,?_,?_,?_,?_,rfl⟩
  · intro he
    exact a.2.property (he ▸ a.1.property)
  · simp
  · intro hx; exact a.2.property hx.1
  · ext x
    simp only [Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
    constructor
    · intro hx; by_cases he : x=a.1.val
      · exact Or.inl he
      · exact Or.inr ⟨hx,he⟩
    · rintro (rfl|⟨hx,_⟩)
      · exact a.1.property
      · exact hx
omit sectionInstance110 in
lemma exchangedSet_left_difference [Fintype Γ] (S : Set Γ) (a : ExchangeChoice S) :
    S\exchangedSet S a={a.1.val} := by
  ext x
  simp only [exchangedSet,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or,not_and]
  constructor
  · rintro ⟨hx,_,ha⟩
    by_contra hh
    exact ha hx hh
  · intro he
    subst x
    refine ⟨a.1.property,?_,fun _ hn => hn rfl⟩
    intro he
    exact a.2.property (he ▸ a.1.property)
omit sectionInstance110 sectionInstance111 in
lemma exchangedSet_right_difference [Fintype Γ] [DecidableEq Γ] (S : Set Γ) (a : ExchangeChoice S) :
    exchangedSet S a\S={a.2.val} := by
  ext x
  simp only [exchangedSet,Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hh,hn⟩
    exact hh.resolve_right (fun h => hn h.1)
  · intro he; subst x
    exact ⟨Or.inl rfl,a.2.property⟩
lemma exchangedSet_injective (S : Set Γ) : Function.Injective (exchangedSet S) := by
  intro a b he
  apply Prod.ext
  · apply Subtype.ext
    have h := congrArg (fun T => S\T) he
    rw [exchangedSet_left_difference,exchangedSet_left_difference] at h
    exact Set.singleton_injective h
  · apply Subtype.ext
    have h := congrArg (fun T => T\S) he
    rw [exchangedSet_right_difference,exchangedSet_right_difference] at h
    exact Set.singleton_injective h
lemma exchangedSet_exists_iff (S T : Set Γ) :
    (∃ a : ExchangeChoice S,exchangedSet S a=T) ↔ ExchangeAdjacent S T := by
  constructor
  · rintro ⟨a,rfl⟩; exact exchangedSet_adjacent S a
  · intro h
    obtain ⟨a,ha,b,hb,he⟩ := h.move
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),he.symm⟩
lemma sum_exchangedSet_indicator (S T : Set Γ) (r : ℝ) :
    (∑ a : ExchangeChoice S,if exchangedSet S a=T then r else 0)=
      if ExchangeAdjacent S T then r else 0 := by
  by_cases h : ExchangeAdjacent S T
  · obtain ⟨a,ha⟩ := (exchangedSet_exists_iff S T).mpr h
    have he : ∀ b : ExchangeChoice S,exchangedSet S b=T ↔ b=a := by
      intro b; rw [←ha]; exact (exchangedSet_injective S).eq_iff
    simp [he,h]
  · have he : ∀ a : ExchangeChoice S, exchangedSet S a≠T := by
      intro a ha; exact h ((exchangedSet_exists_iff S T).mp ⟨a,ha⟩)
    simp [he,h]
lemma exchangeChoice_card (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hcover : pairSupport gs=Set.univ) (S : ChainIndex gs) :
    Fintype.card (ExchangeChoice S.val)=gs.length^2 := by
  rw [Fintype.card_prod]
  have hs : Fintype.card S.val=S.val.ncard := by rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  have hc : Fintype.card ↥(S.valᶜ)=S.valᶜ.ncard := by rw [Set.ncard_eq_toFinset_card',Set.toFinset_card]
  rw [hs,hc]
  have ht := S.val.ncard_add_ncard_compl
  rw [Nat.card_eq_fintype_card,slots_ground_card gs hgs hcover,S.property.ncard hgs hcover] at ht
  have hh : S.valᶜ.ncard=gs.length := by omega
  rw [S.property.ncard hgs hcover,hh,pow_two]

noncomputable def metropolisAcceptance (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (S T : ChainIndex gs) : ℝ :=
  min 1 (chainWeight gs w f T.val/chainWeight gs w f S.val)
noncomputable def exchangeOffer (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (S : ChainIndex gs)
    (a : ExchangeChoice S.val) (φ : ChainIndex gs → ℝ) : ℝ :=
  if ht : ChainState gs (exchangedSet S.val a) then
    let T : ChainIndex gs := ⟨exchangedSet S.val a,ht⟩
    metropolisAcceptance gs w f S T*φ T+(1-metropolisAcceptance gs w f S T)*φ S
  else φ S
omit sectionInstance111 in
lemma exchangeOffer_expansion [DecidableEq Γ] (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ) (S : ChainIndex gs)
    (a : ExchangeChoice S.val) (φ : ChainIndex gs → ℝ) :
    exchangeOffer gs w f S a φ=φ S+∑ T : ChainIndex gs,
      if exchangedSet S.val a=T.val then metropolisAcceptance gs w f S T*(φ T-φ S) else 0 := by
  unfold exchangeOffer
  split_ifs with ht
  · let T : ChainIndex gs := ⟨exchangedSet S.val a,ht⟩
    have he : ∀ U : ChainIndex gs,exchangedSet S.val a=U.val ↔ U=T := by
      intro U
      constructor
      · intro he; exact Subtype.ext he.symm
      · intro he; subst U; rfl
    simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change _=φ S+metropolisAcceptance gs w f S T*(φ T-φ S)
    ring
  · have he : ∀ T : ChainIndex gs,exchangedSet S.val a≠T.val := by
      intro T he; exact ht (he ▸ T.property)
    simp [he]
lemma metropolisAcceptance_min (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ)
    (hw : ∀ p r,0<w p r) (hf : ∀ S,0<f S) (S T : ChainIndex gs) :
    metropolisAcceptance gs w f S T=
      min (chainWeight gs w f S.val) (chainWeight gs w f T.val)/chainWeight gs w f S.val := by
  have hs := chainWeight_pos gs w f hw hf S.val
  unfold metropolisAcceptance
  rw [←min_div_div_right hs.le,div_self hs.ne']

lemma lazy_exchange_expectation (gs : List (Γ × Γ)) (hgs : SlotsFresh gs ∅)
    (hne : gs≠[]) (hcover : pairSupport gs=Set.univ)
    (w : (Γ × Γ) → (Γ × Γ) → ℝ) (f : Set Γ → ℝ)
    (hw : ∀ p r,0<w p r) (hf : ∀ S,0<f S)
    (S : ChainIndex gs) (φ : ChainIndex gs → ℝ) :
    (φ S+uniformAverage (fun a => exchangeOffer gs w f S a φ))/2=
      (metropolisChain gs hgs hne hcover w f hw hf).apply φ S := by
  have hn : (gs.length:ℝ)≠0 := by exact_mod_cast ne_of_gt (List.length_pos_iff.mpr hne)
  have hc : (Fintype.card (ExchangeChoice S.val):ℝ)=(gs.length:ℝ)^2 := by
    rw [exchangeChoice_card gs hgs hcover S,Nat.cast_pow]
  have hex : uniformAverage (fun a => exchangeOffer gs w f S a φ)=
      φ S+(∑ T : ChainIndex gs,if ExchangeAdjacent S.val T.val then
        metropolisAcceptance gs w f S T*(φ T-φ S) else 0)/(gs.length:ℝ)^2 := by
    simp_rw [exchangeOffer_expansion]
    rw [uniformAverage_add]
    have hnon : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
      rw [exchangeChoice_card gs hgs hcover S]
      exact pow_pos (List.length_pos_iff.mpr hne) _)
    let := hnon
    rw [uniformAverage_const]
    congr 1
    unfold uniformAverage
    rw [hc,Finset.sum_comm]
    simp_rw [sum_exchangedSet_indicator]
  rw [hex]
  change _=∑ T,(metropolisMove gs w f S T+if S=T then 1-∑ U,metropolisMove gs w f S U else 0)*φ T
  simp_rw [add_mul,ite_mul,zero_mul]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have he : (∑ T : ChainIndex gs,if ExchangeAdjacent S.val T.val then
        metropolisAcceptance gs w f S T*(φ T-φ S) else 0)/(gs.length:ℝ)^2/2=
      ∑ T : ChainIndex gs,metropolisMove gs w f S T*(φ T-φ S) := by
    rw [Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro T _
    by_cases ht : ExchangeAdjacent S.val T.val
    · simp only [metropolisMove,if_pos ht,metropolisAcceptance_min gs w f hw hf]
      field_simp

    · simp [metropolisMove,ht]
  have hsum : (∑ T : ChainIndex gs,metropolisMove gs w f S T*(φ T-φ S))=
      (∑ T : ChainIndex gs,metropolisMove gs w f S T*φ T)-
        (∑ T : ChainIndex gs,metropolisMove gs w f S T)*φ S := by
    simp [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul]
  linarith
end MetropolisSampling
section RationalSampling
open scoped BigOperators Classical
variable {Γ : Type*} [sectionInstance112 : Fintype Γ] [sectionInstance113 : DecidableEq Γ]
noncomputable def rationalMultiplier (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (S : Set Γ) : ℚ :=
  if h : ∃ p r,DefectState gs p r S then w h.choose h.choose_spec.choose else 1
noncomputable def rationalWeight (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ) (S : Set Γ) : ℚ :=
  rationalMultiplier gs w S*f S
omit sectionInstance113 in
lemma rationalMultiplier_cast [DecidableEq Γ] (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (S : Set Γ) :
    (rationalMultiplier gs w S:ℝ)=chainMultiplier gs (fun p r => (w p r:ℝ)) S := by
  unfold rationalMultiplier chainMultiplier
  split_ifs <;> simp
lemma rationalWeight_cast (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ) (S : Set Γ) :
    (rationalWeight gs w f S:ℝ)=chainWeight gs (fun p r => (w p r:ℝ)) (fun S => (f S:ℝ)) S := by
  simp [rationalWeight,chainWeight,rationalMultiplier_cast]
noncomputable def rationalEmpirical (H : Set Γ → ℚ) (l : List (Set Γ)) : ℚ :=
  (l.map H).sum/(l.length:ℚ)
omit sectionInstance112 sectionInstance113 in
lemma rationalEmpirical_cast [Fintype Γ] [DecidableEq Γ] (H : Set Γ → ℚ) (l : List (Set Γ)) :
    (rationalEmpirical H l:ℝ)=empirical (fun S => (H S:ℝ)) l := by
  simp [rationalEmpirical,empirical,Rat.cast_list_sum,List.map_map,Function.comp_def]
noncomputable def rationalPlain (gs : List (Γ × Γ)) (g : Set Γ → ℚ) (S : Set Γ) : ℚ :=
  if PlainState gs S then g S else 0
omit sectionInstance112 sectionInstance113 in
lemma rationalPlain_cast [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (g : Set Γ → ℚ) (S : Set Γ) :
    (rationalPlain gs g S:ℝ)=plainObservable gs (fun S => (g S:ℝ)) S := by
  unfold rationalPlain plainObservable; split_ifs <;> simp
noncomputable def rationalDefect (gs : List (Γ × Γ)) (p r : Γ × Γ) (S : Set Γ) : ℚ :=
  if DefectState gs p r S then 1 else 0
omit sectionInstance112 sectionInstance113 in
lemma rationalDefect_cast [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (p r : Γ × Γ) (S : Set Γ) :
    (rationalDefect gs p r S:ℝ)=defectIndicator gs p r S := by
  unfold rationalDefect defectIndicator; split_ifs <;> simp
noncomputable def rationalLearn (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (l : List (Set Γ)) (p r : Γ × Γ) : ℚ :=
  if p∈gs ∧ r∈gs ∧ p≠r then
    w p r*(rationalEmpirical (rationalPlain gs (fun _ => 1)) l/rationalEmpirical (rationalDefect gs p r) l)
  else w p r
lemma rationalLearn_cast (gs : List (Γ × Γ))
    (w : (Γ × Γ) → (Γ × Γ) → ℚ) (l : List (Set Γ)) (p r : Γ × Γ) :
    (rationalLearn gs w l p r:ℝ)=learnedMultipliers gs (fun p r => (w p r:ℝ)) l p r := by
  unfold rationalLearn learnedMultipliers
  split_ifs <;> simp [rationalEmpirical_cast,rationalPlain_cast,rationalDefect_cast]
noncomputable def rationalHistory {X : Type*} (gs : List (Γ × Γ))
    (sample : X → List (Set Γ)) (h : List X) : (Γ × Γ) → (Γ × Γ) → ℚ :=
  h.foldl (fun w x => rationalLearn gs w (sample x)) (fun _ _ => 4)
lemma rationalHistory_cast {X : Type*} (gs : List (Γ × Γ))
    (sample : X → List (Set Γ)) (h : List X) (p r : Γ × Γ) :
    (rationalHistory gs sample h p r:ℝ)=historyWeights gs sample h p r := by
  induction h using List.reverseRecOn generalizing p r with
  | nil => norm_num [rationalHistory,historyWeights]
  | append_singleton h x ih =>
    simp only [rationalHistory,List.foldl_append,List.foldl_cons,List.foldl_nil,historyWeights_snoc]
    rw [rationalLearn_cast]
    have he : (fun p r => ((h.foldl (fun w x => rationalLearn gs w (sample x)) (fun _ _ => 4)) p r:ℝ))=
        historyWeights gs sample h := by funext p r; exact ih p r
    rw [he]

def rationalRho (n : ℕ) : ℚ := 1-1/(2*(n:ℚ))
lemma rationalRho_cast (n : ℕ) : (rationalRho n:ℝ)=annealRho n := by simp [rationalRho,annealRho]
noncomputable def rationalAnneal (M : Matroid Γ) (n j : ℕ) (S : Set Γ) : ℚ :=
  (rationalRho n^j)^(n-(M.eRk S).toNat)
omit sectionInstance112 sectionInstance113 in
lemma rationalAnneal_cast [Fintype Γ] [DecidableEq Γ] (M : Matroid Γ) (n j : ℕ) (S : Set Γ) :
    (rationalAnneal M n j S:ℝ)=annealWeight M n j S := by simp [rationalAnneal,annealWeight,matroidWeight,rationalRho_cast]
noncomputable def rationalRatio (gs : List (Γ × Γ)) (g : Set Γ → ℚ) (l : List (Set Γ)) : ℚ :=
  rationalEmpirical (rationalPlain gs g) l / rationalEmpirical (rationalPlain gs (fun _ => 1)) l
lemma rationalRatio_cast (gs : List (Γ × Γ)) (g : Set Γ → ℚ) (l : List (Set Γ)) :
    (rationalRatio gs g l:ℝ)=empiricalRatio gs (fun S => (g S:ℝ)) l := by
  simp [rationalRatio,empiricalRatio,rationalEmpirical_cast,rationalPlain_cast]
end RationalSampling

namespace DrawTree
open scoped BigOperators Classical
noncomputable def uniformChoice (A : Type*) [Fintype A] [Nonempty A] : DrawTree A :=
  let h : Fintype.card A-1+1=Fintype.card A := by have hh := Fintype.card_pos (α := A); omega
  .draw (Fintype.card A-1) (fun i => .leaf ((Fintype.equivFin A).symm (Fin.cast h i)))
lemma uniformChoice_expectation (A : Type*) [Fintype A] [Nonempty A] (φ : A → ℝ) :
    (uniformChoice A).expectation φ=uniformAverage φ := by
  unfold uniformChoice
  change uniformAverage (fun i => φ ((Fintype.equivFin A).symm (Fin.cast _ i)))=_
  exact uniformAverage_equiv ((finCongr (by have hh := Fintype.card_pos (α := A); omega)).trans (Fintype.equivFin A).symm) φ
lemma uniformChoice_fits (A : Type*) [Fintype A] [Nonempty A] (H : ℕ)
    (h : Nat.clog 2 (Fintype.card A)≤H) : Fits H 1 (uniformChoice A) := by
  unfold uniformChoice
  refine ⟨?_,fun _ => trivial⟩
  have he : Fintype.card A-1+1=Fintype.card A := by have hh := Fintype.card_pos (α := A); omega
  simpa only [he] using h
end DrawTree

section RationalMetropolis
open scoped BigOperators Classical
variable {Γ : Type*} [Fintype Γ] [sectionInstance115 : DecidableEq Γ]
variable (gs : List (Γ × Γ))
noncomputable def rationalAcceptance (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (S T : ChainIndex gs) : ℚ := min 1 (rationalWeight gs w f T.val/rationalWeight gs w f S.val)
lemma rationalAcceptance_cast (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ) (S T : ChainIndex gs) :
    (rationalAcceptance gs w f S T:ℝ)=metropolisAcceptance gs (fun p r => (w p r:ℝ)) (fun S => (f S:ℝ)) S T := by
  simp [rationalAcceptance,metropolisAcceptance,rationalWeight_cast]
omit sectionInstance115 in
lemma rationalAcceptance_bounds [DecidableEq Γ] (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (hw : ∀ p r,0<w p r) (hf : ∀ S,0<f S) (S T : ChainIndex gs) :
    0≤rationalAcceptance gs w f S T ∧ rationalAcceptance gs w f S T≤1 := by
  have hpos : ∀ S,rationalWeight gs w f S>0 := by
    intro S
    unfold rationalWeight rationalMultiplier
    apply mul_pos _ (hf S)
    split_ifs <;> first | exact hw _ _ | norm_num
  exact ⟨le_min (by norm_num) (div_nonneg (hpos _).le (hpos _).le),min_le_left _ _⟩
noncomputable def rationalExchange (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (S : ChainIndex gs) (a : ExchangeChoice S.val) : DrawTree (ChainIndex gs) :=
  if ht : ChainState gs (exchangedSet S.val a) then
    let T : ChainIndex gs := ⟨exchangedSet S.val a,ht⟩
    (DrawTree.bernoulli (rationalAcceptance gs w f S T)).map (fun accept => if accept then T else S)
  else .leaf S
lemma rationalExchange_expectation (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (hw : ∀ p r,0<w p r) (hf : ∀ S,0<f S) (S : ChainIndex gs) (a : ExchangeChoice S.val)
    (φ : ChainIndex gs → ℝ) :
    (rationalExchange gs w f S a).expectation φ=
      exchangeOffer gs (fun p r => (w p r:ℝ)) (fun S => (f S:ℝ)) S a φ := by
  unfold rationalExchange exchangeOffer
  split_ifs with ht
  · rw [DrawTree.expectation_map,DrawTree.bernoulli_expectation _
      (rationalAcceptance_bounds gs w f hw hf S _).1 (rationalAcceptance_bounds gs w f hw hf S _).2]
    simp only [ite_true,Bool.false_eq_true,ite_false,rationalAcceptance_cast]
  · rfl
noncomputable def rationalMetropolis (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (S : ChainIndex gs) : DrawTree (ChainIndex gs) :=
  letI : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card gs hgs hcover S]; exact pow_pos (List.length_pos_iff.mpr hne) _)
  (DrawTree.bernoulli (1/2)).bind (fun lazy => if lazy then .leaf S else
    (DrawTree.uniformChoice (ExchangeChoice S.val)).bind (rationalExchange gs w f S))
lemma rationalMetropolis_expectation (hgs : SlotsFresh gs ∅) (hne : gs≠[])
    (hcover : pairSupport gs=Set.univ) (w : (Γ × Γ) → (Γ × Γ) → ℚ) (f : Set Γ → ℚ)
    (hw : ∀ p r,0<w p r) (hf : ∀ S,0<f S) (S : ChainIndex gs) (φ : ChainIndex gs → ℝ) :
    (rationalMetropolis gs hgs hne hcover w f S).expectation φ=
      (metropolisChain gs hgs hne hcover (fun p r => (w p r:ℝ)) (fun S => (f S:ℝ))
        (by intro p r; exact_mod_cast hw p r) (by intro S; exact_mod_cast hf S)).apply φ S := by
  unfold rationalMetropolis
  rw [DrawTree.expectation_bind,DrawTree.bernoulli_expectation _ (by norm_num) (by norm_num)]
  simp only [ite_true,Bool.false_eq_true,ite_false,DrawTree.expectation,
    DrawTree.expectation_bind,DrawTree.uniformChoice_expectation,
    rationalExchange_expectation gs w f hw hf]
  have he := lazy_exchange_expectation gs hgs hne hcover (fun p r => (w p r:ℝ)) (fun S => (f S:ℝ))
    (by intro p r; exact_mod_cast hw p r) (by intro S; exact_mod_cast hf S) S φ
  rw [←he]
  norm_num
  ring
end RationalMetropolis
namespace DrawTree
open scoped BigOperators Classical
variable {A B D : Type*}
def optionBind (t : DrawTree (Option A)) (k : A → DrawTree (Option B)) : DrawTree (Option B) :=
  t.bind (fun z => match z with | none => .leaf none | some a => k a)
def pureSome (a : A) : DrawTree (Option A) := .leaf (some a)
lemma expectation_zero (t : DrawTree A) : t.expectation (fun _ => (0:ℝ))=0 := by
  induction t with
  | leaf a => rfl
  | draw v f ih => simp only [expectation,ih,uniformAverage_const]
lemma expectation_add (t : DrawTree A) (φ ψ : A → ℝ) :
    t.expectation (fun a => φ a+ψ a)=t.expectation φ+t.expectation ψ := by
  induction t with
  | leaf a => rfl
  | draw v f ih => simp only [expectation,ih,uniformAverage_add]
lemma expectation_mul_left (t : DrawTree A) (c : ℝ) (φ : A → ℝ) :
    t.expectation (fun a => c*φ a)=c*t.expectation φ := by
  induction t with
  | leaf a => rfl
  | draw v f ih => simp only [expectation,ih,uniformAverage_mul_left]
lemma expectation_sum (t : DrawTree A) {J : Type*} (s : Finset J) (φ : J → A → ℝ) :
    t.expectation (fun a => ∑ j ∈ s,φ j a)=∑ j ∈ s,t.expectation (φ j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,expectation_zero]
  | @insert j s hj ih => simp only [Finset.sum_insert hj,expectation_add,ih]
lemma expectation_mono (t : DrawTree A) (φ ψ : A → ℝ) (h : ∀ a,φ a≤ψ a) :
    t.expectation φ≤t.expectation ψ := by
  induction t with
  | leaf a => exact h a
  | draw v f ih => exact uniformAverage_mono _ _ ih
lemma expectation_optionBind (t : DrawTree (Option A)) (k : A → DrawTree (Option B)) (φ : B → ℝ) :
    (t.optionBind k).expectation (optionValue φ)=
      t.expectation (optionValue (fun a => (k a).expectation (optionValue φ))) := by
  rw [optionBind,expectation_bind]
  congr 1; funext a; cases a <;> rfl
lemma optionBind_fits (t : DrawTree (Option A)) (k : A → DrawTree (Option B))
    (H M N : ℕ) (ht : Fits H M t) (hk : ∀ a,Fits H N (k a)) :
    Fits H (M+N) (t.optionBind k) := by
  apply fits_bind H M N t _ ht
  intro a; cases a with
  | none => cases N <;> trivial
  | some a => exact hk a

def Matches [Fintype B] (t : A → DrawTree (Option B)) (P : A → B → ℝ) : Prop :=
  ∀ a φ,(t a).expectation (optionValue φ)=∑ b,P a b*φ b
lemma matches_comp [Fintype A] [Fintype B] [Fintype D]
    (t : A → DrawTree (Option B)) (u : B → DrawTree (Option D))
    (P : A → B → ℝ) (Q : B → D → ℝ) (ht : Matches t P) (hu : Matches u Q) :
    Matches (fun a => (t a).optionBind u) (fun a d => ∑ b,P a b*Q b d) := by
  intro a φ
  rw [expectation_optionBind,ht]
  simp_rw [show ∀ b,(u b).expectation (optionValue φ)=∑ d,Q b d*φ d from fun b => hu b φ]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

def iterate (t : A → DrawTree (Option A)) : ℕ → A → DrawTree (Option A)
  | 0,a => pureSome a
  | k+1,a => (iterate t k a).optionBind t
lemma iterate_matches [Fintype A] (t : A → DrawTree (Option A)) (K : FiniteKernel A A)
    (ht : Matches t K.P) (k : ℕ) : Matches (iterate t k) (K.power k).P := by
  induction k with
  | zero =>
    intro a φ
    change φ a=∑ b,(if a=b then (1:ℝ) else 0)*φ b
    simp
  | succ k ih =>
    have h := matches_comp (iterate t k) t (K.power k).P K.P ih ht
    simpa only [iterate,FiniteKernel.power,FiniteKernel.comp] using h
lemma iterate_fits (t : A → DrawTree (Option A)) (H M k : ℕ)
    (ht : ∀ a,Fits H M (t a)) : ∀ a,Fits H (M*k) (iterate t k a) := by
  induction k with
  | zero => intro a; trivial
  | succ k ih =>
    intro a
    have h := optionBind_fits (iterate t k a) t H (M*k) M (ih a) ht
    simpa only [iterate,Nat.mul_succ] using h
end DrawTree

section DrawHitting
open scoped BigOperators Classical
variable {X : Type*} [sectionInstance116 : Fintype X]
variable (step : X → DrawTree X) (A : X → Prop)
noncomputable def hittingTree : ℕ → X → DrawTree (Option (FiniteChain.Inside A))
  | 0,_ => .leaf none
  | k+1,x => (step x).bind (fun y => if hy : A y then .leaf (some ⟨y,hy⟩) else hittingTree k y)
omit sectionInstance116 in
lemma hittingTree_fits [Fintype X] (H M k : ℕ) (hs : ∀ x,DrawTree.Fits H M (step x)) :
    ∀ x,DrawTree.Fits H (M*k) (hittingTree step A k x) := by
  induction k with
  | zero => intro x; trivial
  | succ k ih =>
    intro x
    unfold hittingTree
    have h := DrawTree.fits_bind H M (M*k) (step x)
      (fun y => if hy : A y then DrawTree.leaf (some (⟨y,hy⟩ : FiniteChain.Inside A)) else hittingTree step A k y)
      (hs x) (by intro y; split_ifs; exacts [by cases M*k <;> trivial,ih y])
    simpa only [Nat.mul_succ,Nat.add_comm] using h
variable (C : FiniteChain X) (Q : KilledKernel (FiniteChain.Outside A))
    (hQ : ∀ x y,Q.Q x y=C.P x.val y.val)
    (hstep : ∀ x φ,(step x).expectation φ=C.apply φ x)
lemma partialGreen_succ_apply (k : ℕ) (f : FiniteChain.Outside A → ℝ) (x : FiniteChain.Outside A) :
    Q.partialGreen (k+1) f x=f x+Q.apply (Q.partialGreen k f) x := by
  unfold KilledKernel.partialGreen
  rw [Finset.sum_range_succ']
  simp only [KilledKernel.iterate_succ,KilledKernel.iterate_zero]
  rw [KilledKernel.apply_sum]
  ring
include hQ hstep in
lemma hittingTree_outside (k : ℕ) (φ : FiniteChain.Inside A → ℝ) (x : FiniteChain.Outside A) :
    (hittingTree step A k x.val).expectation (DrawTree.optionValue φ)=
      Q.partialGreen k (fun z => ∑ y : FiniteChain.Inside A,C.P z.val y.val*φ y) x := by
  induction k generalizing x with
  | zero => simp [hittingTree,DrawTree.expectation,DrawTree.optionValue,KilledKernel.partialGreen]
  | succ k ih =>
    rw [hittingTree,DrawTree.expectation_bind,hstep,FiniteChain.apply]
    rw [←Fintype.sum_subtype_add_sum_subtype A]
    have hin : (∑ y : FiniteChain.Inside A,C.P x.val y.val*
        (if hy : A y.val then DrawTree.leaf (some (⟨y.val,hy⟩ : FiniteChain.Inside A)) else hittingTree step A k y.val).expectation (DrawTree.optionValue φ))=
        ∑ y : FiniteChain.Inside A,C.P x.val y.val*φ y := by
      apply Finset.sum_congr rfl; intro y _
      simp only [dif_pos y.property,DrawTree.expectation,DrawTree.optionValue]
    have hout : (∑ y : FiniteChain.Outside A,C.P x.val y.val*
        (if hy : A y.val then DrawTree.leaf (some (⟨y.val,hy⟩ : FiniteChain.Inside A)) else hittingTree step A k y.val).expectation (DrawTree.optionValue φ))=
        Q.apply (Q.partialGreen k (fun z => ∑ y : FiniteChain.Inside A,C.P z.val y.val*φ y)) x := by
      unfold KilledKernel.apply
      apply Finset.sum_congr rfl; intro y _
      rw [dif_neg y.property,ih,hQ]
    rw [hin,hout,partialGreen_succ_apply]
include hQ hstep in
lemma hittingTree_inside (k : ℕ) (x : FiniteChain.Inside A) (φ : FiniteChain.Inside A → ℝ) :
    (hittingTree step A (k+1) x.val).expectation (DrawTree.optionValue φ)=
      ∑ y : FiniteChain.Inside A,C.cappedTrace A Q k x y*φ y := by
  rw [hittingTree,DrawTree.expectation_bind,hstep,FiniteChain.apply]
  rw [←Fintype.sum_subtype_add_sum_subtype A]
  have hin : (∑ y : FiniteChain.Inside A,C.P x.val y.val*
      (if hy : A y.val then DrawTree.leaf (some (⟨y.val,hy⟩ : FiniteChain.Inside A)) else hittingTree step A k y.val).expectation (DrawTree.optionValue φ))=
      ∑ y : FiniteChain.Inside A,C.P x.val y.val*φ y := by
    apply Finset.sum_congr rfl; intro y _
    simp only [dif_pos y.property,DrawTree.expectation,DrawTree.optionValue]
  have hout : (∑ y : FiniteChain.Outside A,C.P x.val y.val*
      (if hy : A y.val then DrawTree.leaf (some (⟨y.val,hy⟩ : FiniteChain.Inside A)) else hittingTree step A k y.val).expectation (DrawTree.optionValue φ))=
      ∑ z : FiniteChain.Outside A,C.P x.val z.val*
        Q.partialGreen k (fun t => ∑ y : FiniteChain.Inside A,C.P t.val y.val*φ y) z := by
    apply Finset.sum_congr rfl; intro y _
    rw [dif_neg y.property,hittingTree_outside step A C Q hQ hstep]
  rw [hin,hout]
  simp only [FiniteChain.cappedTrace,add_mul,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  simp only [mul_assoc]
  rw [←Finset.mul_sum,KilledKernel.partialGreen_sum]
  congr 1
  apply Finset.sum_congr rfl; intro y _
  unfold KilledKernel.partialGreen
  simp_rw [show (fun t : FiniteChain.Outside A => C.P t.val y.val*φ y)=fun t => φ y*C.P t.val y.val by funext t; ring]
  simp only [KilledKernel.iterate_mul,←Finset.mul_sum]
  ring
end DrawHitting
namespace DrawTree
open scoped BigOperators Classical
variable {X Y : Type*} [sectionInstance117 : Fintype X]
omit sectionInstance117 in
lemma map_fits [Fintype X] (t : DrawTree X) (f : X → Y) (H M : ℕ) (ht : Fits H M t) :
    Fits H M (t.map f) := by
  have h := fits_bind H M 0 t (fun x => .leaf (f x)) ht (fun _ => trivial)
  simpa only [map,Nat.add_zero] using h
def sample (step : X → DrawTree X) : (k : ℕ) → X → DrawTree (FiniteChain.Sample X k)
  | 0,x => .leaf x
  | k+1,x => (step x).bind (fun y => (sample step k y).map (fun v => (x,v)))
lemma sampleMass_delta (C : FiniteChain X) (ν : X → ℝ) (k : ℕ) (v : FiniteChain.Sample X k) :
    (∑ x,ν x*C.sampleMass (fun y => if x=y then 1 else 0) v)=C.sampleMass ν v := by
  cases k with
  | zero =>
    dsimp only [FiniteChain.Sample] at v
    change (∑ x : X,ν x*(if x=v then 1 else 0))=ν v
    simp
  | succ k =>
    change (∑ x,ν x*((if x=v.1 then 1 else 0)*C.sampleMass (C.P v.1) v.2))=_
    change (∑ x : X,ν x*((if x=v.1 then 1 else 0)*C.sampleMass (C.P v.1) v.2))=ν v.1*C.sampleMass (C.P v.1) v.2
    simp
lemma sample_expectation (step : X → DrawTree X) (C : FiniteChain X)
    (hs : ∀ x φ,(step x).expectation φ=C.apply φ x) (k : ℕ) (x : X)
    (F : FiniteChain.Sample X k → ℝ) :
    (sample step k x).expectation F=∑ v : FiniteChain.Sample X k,C.sampleMass (fun y => if x=y then 1 else 0) v*F v := by
  induction k generalizing x with
  | zero =>
    dsimp only [FiniteChain.Sample,FiniteChain.sampleFintype] at F ⊢
    change F x=∑ v : X,(if x=v then (1:ℝ) else 0)*F v
    simp
  | succ k ih =>
    dsimp only [FiniteChain.Sample,FiniteChain.sampleFintype] at F ⊢
    change ((step x).bind (fun y => (sample step k y).map (fun v : FiniteChain.Sample X k => (x,v)))).expectation F=∑ v : X × FiniteChain.Sample X k,_
    rw [expectation_bind]
    simp_rw [expectation_map,ih]
    rw [hs,FiniteChain.apply,Fintype.sum_prod_type]
    simp only [FiniteChain.sampleMass,ite_mul,one_mul,zero_mul]
    simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    simp only [←mul_assoc]
    rw [←Finset.sum_mul,sampleMass_delta]
lemma sample_start_expectation (start : DrawTree (Option X)) (step : X → DrawTree X)
    (ν : X → ℝ) (C : FiniteChain X)
    (hstart : ∀ φ,start.expectation (optionValue φ)=∑ x,ν x*φ x)
    (hs : ∀ x φ,(step x).expectation φ=C.apply φ x) (k : ℕ)
    (F : FiniteChain.Sample X k → ℝ) :
    (start.optionBind (fun x => (sample step k x).map some)).expectation (optionValue F)=
      ∑ v : FiniteChain.Sample X k,C.sampleMass ν v*F v := by
  rw [expectation_optionBind,hstart]
  simp_rw [expectation_map]
  simp only [optionValue]
  simp_rw [sample_expectation step C hs,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  simp only [←mul_assoc]
  rw [←Finset.sum_mul]
  congr 1
  exact sampleMass_delta C ν k v
lemma sample_fits (step : X → DrawTree X) (H M k : ℕ)
    (hs : ∀ x,Fits H M (step x)) (x : X) : Fits H (M*k) (sample step k x) := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    unfold sample
    have h := fits_bind H M (M*k) (step x)
      (fun y => (sample step k y).map (fun v : FiniteChain.Sample X k => (x,v)))
      (hs x) (by intro y; exact map_fits _ _ H (M*k) (ih y))
    simpa only [FiniteChain.Sample,sample,Nat.mul_succ,Nat.add_comm] using h

def history (K : List X → DrawTree (Option X)) : ℕ → List X → DrawTree (Option (List X))
  | 0,h => pureSome h
  | k+1,h => (K h).optionBind (fun x => history K k (h++[x]))
lemma history_expectation (K : List X → DrawTree (Option X)) (P : List X → X → ℝ)
    (hK : Matches K P) (k : ℕ) (h : List X) (F : List X → ℝ) :
    (history K k h).expectation (optionValue F)=FiniteExperiment.expect P k h F := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [history,expectation_optionBind,hK]
    simp_rw [ih]
    rfl
omit sectionInstance117 in
lemma history_fits [Fintype X] (K : List X → DrawTree (Option X)) (H M k : ℕ)
    (hK : ∀ h,Fits H M (K h)) (h : List X) : Fits H (M*k) (history K k h) := by
  induction k generalizing h with
  | zero => trivial
  | succ k ih =>
    unfold history
    have hh := optionBind_fits (K h) (fun x => history K k (h++[x])) H M (M*k) (hK h) (fun x => ih (h++[x]))
    simpa only [FiniteChain.Sample,sample,Nat.mul_succ,Nat.add_comm] using hh
end DrawTree
section DrawActual
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n)) (N L : ℕ)
local notation "GS" => pairedSlots n
noncomputable def rationalStored (h : List (PhaseSample n N)) (j : ℕ) :=
  rationalHistory GS (observedSets n N) (h.take j)
lemma rationalStored_cast (h : List (PhaseSample n N)) (j : ℕ) (p r) :
    (rationalStored n N h j p r:ℝ)=storedWeights n N h j p r := by
  exact rationalHistory_cast GS (observedSets n N) (h.take j) p r
lemma rationalStored_pos (h : List (PhaseSample n N)) (hp : HistoryPositive n N h)
    (j : ℕ) (p r) : 0<rationalStored n N h j p r := by
  have hh := historyPositive_all n N h hp j p r
  rw [←rationalStored_cast] at hh
  exact_mod_cast hh
noncomputable def actualStepTree (h : List (PhaseSample n N)) (j : ℕ) : ChainIndex GS → DrawTree (ChainIndex GS) :=
  rationalMetropolis GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    (rationalStored n N h j) (rationalAnneal M n j)
lemma actualStepTree_expectation (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) (j : ℕ)
    (x : ChainIndex GS) (φ : ChainIndex GS → ℝ) :
    (actualStepTree n hn M N h j x).expectation φ=
      (metropolisChain GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
        (storedWeights n N h j) (annealWeight M n j) (historyPositive_all n N h hp j)
        (annealWeight_pos M n j hn)).apply φ x := by
  unfold actualStepTree
  rw [rationalMetropolis_expectation _ _ _ _ _ _ (rationalStored_pos n N h hp j)
    (by intro S; have hh := annealWeight_pos M n j hn S; rw [←rationalAnneal_cast] at hh; exact_mod_cast hh)]
  simp_rw [rationalStored_cast,rationalAnneal_cast]
noncomputable def actualTraceTree (h : List (PhaseSample n N)) (j cap : ℕ) :
    PlainIndex GS → DrawTree (Option (PlainIndex GS)) :=
  fun x => hittingTree (actualStepTree n hn M N h j) (plainPredicate GS) (cap+1) x.val
lemma actualTraceTree_matches (h : List (PhaseSample n N)) (hp : HistoryPositive n N h) (j cap : ℕ) :
    DrawTree.Matches (actualTraceTree n hn M N h j cap)
      (actualCappedTrace n hn M j (storedWeights n N h j) (historyPositive_all n N h hp j) cap).P := by
  intro x φ
  exact hittingTree_inside (actualStepTree n hn M N h j) (plainPredicate GS)
    (metropolisChain GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
      (storedWeights n N h j) (annealWeight M n j) (historyPositive_all n N h hp j)
      (annealWeight_pos M n j hn))
    (metropolisKilled GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
      (storedWeights n N h j) (annealWeight M n j) (historyPositive_all n N h hp j)
      (annealWeight_pos M n j hn)) (by intros; rfl)
      (actualStepTree_expectation n hn M N h hp j) cap x φ
noncomputable def actualRestartTree (h : List (PhaseSample n N)) (cap : ℕ) : ℕ → DrawTree (Option (PlainIndex GS))
  | 0 =>
    letI := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
    (DrawTree.uniformChoice (PlainIndex GS)).map some
  | j+1 => (actualRestartTree h cap j).optionBind
      (DrawTree.iterate (actualTraceTree n hn M N h (j+1) cap) (20*n^4*(n*(L+1)+2)))
lemma actualRestartTree_expectation (h : List (PhaseSample n N)) (hp : HistoryPositive n N h)
    (cap j : ℕ) (φ : PlainIndex GS → ℝ) :
    (actualRestartTree n hn M N L h cap j).expectation (DrawTree.optionValue φ)=
      ∑ x,restartLaw n hn M L cap (storedWeights n N h) (historyPositive_all n N h hp) j x*φ x := by
  induction j generalizing φ with
  | zero =>
    rw [actualRestartTree,DrawTree.expectation_map,DrawTree.uniformChoice_expectation]
    simp only [DrawTree.optionValue,uniformAverage,restartLaw,uniformPlain,plainIndex_card,Nat.cast_pow,Nat.cast_ofNat]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _; ring
  | succ j ih =>
    rw [actualRestartTree,DrawTree.expectation_optionBind,ih]
    have hi := DrawTree.iterate_matches _ _ (actualTraceTree_matches n hn M N h hp (j+1) cap) (20*n^4*(n*(L+1)+2))
    unfold DrawTree.Matches at hi
    simp_rw [hi]
    simp only [Finset.mul_sum]
    simp only [restartLaw,FiniteKernel.push,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
noncomputable def actualStartTree (h : List (PhaseSample n N)) : DrawTree (Option (ChainIndex GS)) :=
  (actualRestartTree n hn M N L h (restartCap n L) h.length).map (Option.map Subtype.val)
lemma actualStartTree_expectation (h : List (PhaseSample n N)) (hp : HistoryPositive n N h)
    (φ : ChainIndex GS → ℝ) :
    (actualStartTree n hn M N L h).expectation (DrawTree.optionValue φ)=∑ x,phaseStart n hn M N L h hp x*φ x := by
  rw [actualStartTree,DrawTree.expectation_map]
  have hf : (fun a : Option (PlainIndex GS) => DrawTree.optionValue φ (Option.map Subtype.val a))=
      DrawTree.optionValue (fun a => φ a.val) := by funext a; cases a <;> rfl
  rw [hf,actualRestartTree_expectation n hn M N L h hp]
  rw [←Fintype.sum_subtype_add_sum_subtype (plainPredicate GS)]
  simp only [phaseStart,plainLift]
  have hin : (∑ x : PlainIndex GS,(if hx : PlainState GS x.val.val then
      restartLaw n hn M L (restartCap n L) (storedWeights n N h) (historyPositive_all n N h hp) h.length ⟨x.val,hx⟩ else 0)*φ x.val)=
      ∑ x : PlainIndex GS,restartLaw n hn M L (restartCap n L) (storedWeights n N h) (historyPositive_all n N h hp) h.length x*φ x.val := by
    apply Finset.sum_congr rfl; intro x _; rw [dif_pos x.property]
  rw [hin]
  have hout : (∑ x : FiniteChain.Outside (plainPredicate GS),
      (if hx : PlainState GS x.val.val then
       restartLaw n hn M L (restartCap n L) (storedWeights n N h) (historyPositive_all n N h hp) h.length ⟨x.val,hx⟩ else 0)*φ x.val)=0 := by
    apply Finset.sum_eq_zero; intro x _; rw [dif_neg x.property,zero_mul]
  rw [hout,add_zero]
noncomputable def actualPhaseTree (h : List (PhaseSample n N)) : DrawTree (Option (PhaseSample n N)) :=
  if HistoryPositive n N h then
    (actualStartTree n hn M N L h).optionBind
      (fun x => (DrawTree.sample (actualStepTree n hn M N h h.length) (N-1) x).map some)
  else .leaf none
lemma actualPhaseTree_matches : DrawTree.Matches (actualPhaseTree n hn M N L) (phaseKernel n hn M N L) := by
  intro h φ
  unfold actualPhaseTree phaseKernel
  split_ifs with hp
  · exact DrawTree.sample_start_expectation _ _ _ _
      (actualStartTree_expectation n hn M N L h hp)
      (actualStepTree_expectation n hn M N h hp h.length) (N-1) φ
  · simp [DrawTree.expectation,DrawTree.optionValue]
end DrawActual
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ)
local notation "K" => pairedMatroid M₁ M₂
local notation "GS" => pairedSlots n
noncomputable def rationalEstimate (h : List (PhaseSample n N)) : ℚ :=
  (2:ℚ)^n * ∏ j ∈ Finset.range L,
    rationalRatio GS (fun S => rationalRho n^(n-((K).eRk S).toNat))
      (historySample (observedSets n N) h j)
lemma rationalEstimate_cast (h : List (PhaseSample n N)) :
    (rationalEstimate n M₁ M₂ N L h:ℝ)=historyEstimate n N L K h := by
  simp only [rationalEstimate,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_prod,rationalRatio_cast,
    rationalRho_cast,historyEstimate]
noncomputable def rationalGuard (h : List (PhaseSample n N)) (x : PlainIndex GS) : ℚ :=
  if Witnessed n M₁ M₂ x then rationalEstimate n M₁ M₂ N L h else 0
lemma rationalGuard_cast (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    (rationalGuard n M₁ M₂ N L h x:ℝ)=guardedEstimate n M₁ M₂ N L h x := by
  unfold rationalGuard guardedEstimate
  split_ifs <;> simp [rationalEstimate_cast]
include hn in
lemma rationalGuard_nonneg (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    0≤rationalGuard n M₁ M₂ N L h x := by
  have hh := guardedEstimate_nonneg n hn M₁ M₂ N L h x
  rw [←rationalGuard_cast] at hh
  exact_mod_cast hh
lemma rationalGuard_zero (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (hZ : commonBaseCount M₁ M₂=0) (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    rationalGuard n M₁ M₂ N L h x=0 := by
  have hh := guardedEstimate_zero n M₁ M₂ N L hE₂ hr hZ h x
  rw [←rationalGuard_cast] at hh
  exact_mod_cast hh
noncomputable def rationalWitnessTree (h : List (PhaseSample n N)) : DrawTree (Option (PlainIndex GS)) :=
  if HistoryPositive n N h then actualRestartTree n hn K N L h (restartCap n L) h.length else .leaf none
lemma rationalWitnessTree_expectation (h : List (PhaseSample n N)) (φ : PlainIndex GS → ℝ) :
    (rationalWitnessTree n hn M₁ M₂ N L h).expectation (DrawTree.optionValue φ)=
      ∑ x,witnessKernel n hn M₁ M₂ N L h x*φ x := by
  unfold rationalWitnessTree witnessKernel
  split_ifs with hp
  · exact actualRestartTree_expectation n hn K N L h hp (restartCap n L) h.length φ
  · simp [DrawTree.expectation,DrawTree.optionValue]
noncomputable def rationalAlgorithmTree : DrawTree (Option ℚ) :=
  (DrawTree.history (actualPhaseTree n hn K N L) L []).optionBind (fun h =>
    (rationalWitnessTree n hn M₁ M₂ N L h).map (Option.map (rationalGuard n M₁ M₂ N L h)))
lemma rationalAlgorithmTree_expectation (F : ℚ → ℝ) :
    (rationalAlgorithmTree n hn M₁ M₂ N L).expectation (DrawTree.optionValue F)=
      FiniteExperiment.expect (phaseKernel n hn K N L) L []
        (fun h => ∑ x,witnessKernel n hn M₁ M₂ N L h x*F (rationalGuard n M₁ M₂ N L h x)) := by
  rw [rationalAlgorithmTree,DrawTree.expectation_optionBind,DrawTree.history_expectation _ _ (actualPhaseTree_matches n hn K N L)]
  congr 1; funext h
  rw [DrawTree.expectation_map]
  have hf : (fun a : Option (PlainIndex GS) => DrawTree.optionValue F
      (Option.map (rationalGuard n M₁ M₂ N L h) a))=
      DrawTree.optionValue (fun x => F (rationalGuard n M₁ M₂ N L h x)) := by
    funext a; cases a <;> rfl
  rw [hf,rationalWitnessTree_expectation]
lemma rationalAlgorithmTree_success_eq (ε : ℚ) :
    (rationalAlgorithmTree n hn M₁ M₂ N L).expectation
      (DrawTree.optionValue (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then 1 else 0))=
      actualRealSuccess n hn M₁ M₂ N L (ε:ℝ) := by
  rw [rationalAlgorithmTree_expectation]
  unfold actualRealSuccess
  congr 1; funext h
  apply Finset.sum_congr rfl; intro x _
  have he : relativeAccuracy ε (commonBaseCount M₁ M₂) (rationalGuard n M₁ M₂ N L h x) ↔
      (1-(ε:ℝ))*(commonBaseCount M₁ M₂:ℝ)≤guardedEstimate n M₁ M₂ N L h x ∧
      guardedEstimate n M₁ M₂ N L h x≤(1+(ε:ℝ))*(commonBaseCount M₁ M₂:ℝ) := by
    rw [←rationalGuard_cast]
    unfold relativeAccuracy
    constructor <;> intro hh <;> exact_mod_cast hh
  simp only [he,mul_ite,mul_one,mul_zero]
include hn in
theorem rational_algorithm_success (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr : M₁.eRank=M₂.eRank) (ε : ℚ) (hε0 : 0<ε) (hε1 : ε<1)
    (b : ℕ) (hb : (1/2:ℝ)^b ≤ (ε:ℝ)/10) (hZ : 0<commonBaseCount M₁ M₂)
    (hN : (10:ℝ)^10*(annealLength n b+1)*n^14/(annealTolerance (ε:ℝ) (annealLength n b))^2 ≤ N) :
    3/4 ≤ (rationalAlgorithmTree n hn M₁ M₂ N (annealLength n b)).expectation
      (DrawTree.optionValue (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then 1 else 0)) := by
  rw [rationalAlgorithmTree_success_eq]
  exact real_annealing_success n hn M₁ M₂ N hE₁ hE₂ hr (ε:ℝ)
    (by exact_mod_cast hε0) (by exact_mod_cast hε1) b hb hZ hN

end

open scoped BigOperators Classical

def RatBound (q : ℚ) (B : ℕ) : Prop :=
  ∃ a b : ℕ,a≤B ∧ b≤B ∧ 0<b ∧ q=(a:ℚ)/(b:ℚ)
namespace RatBound
variable {q r : ℚ} {B D : ℕ}
lemma nonneg (h : RatBound q B) : 0≤q := by
  obtain ⟨a,b,ha,hb,hpos,rfl⟩ := h; positivity
lemma one_le (h : RatBound q B) : 1≤B := by
  obtain ⟨a,b,ha,hb,hpos,he⟩ := h; omega
lemma mono (h : RatBound q B) (hBD : B≤D) : RatBound q D := by
  obtain ⟨a,b,ha,hb,hpos,he⟩ := h
  exact ⟨a,b,ha.trans hBD,hb.trans hBD,hpos,he⟩
lemma nat (a B : ℕ) (ha : a≤B) (hB : 0<B) : RatBound (a:ℚ) B :=
  ⟨a,1,ha,hB,by omega,by simp⟩
lemma zero (B : ℕ) (hB : 0<B) : RatBound 0 B := by exact_mod_cast nat 0 B (by omega) hB
lemma one (B : ℕ) (hB : 0<B) : RatBound 1 B := by exact_mod_cast nat 1 B hB hB
lemma mul (hq : RatBound q B) (hr : RatBound r D) : RatBound (q*r) (B*D) := by
  obtain ⟨a,b,ha,hb,hpos,rfl⟩ := hq
  obtain ⟨c,d,hc,hd,hdpos,rfl⟩ := hr
  exact ⟨a*c,b*d,Nat.mul_le_mul ha hc,Nat.mul_le_mul hb hd,Nat.mul_pos hpos hdpos,by push_cast; ring⟩
lemma inv (hq : RatBound q B) : RatBound q⁻¹ B := by
  obtain ⟨a,b,ha,hb,hpos,rfl⟩ := hq
  by_cases hz : a=0
  · subst a; simpa using zero B (by omega)
  · exact ⟨b,a,hb,ha,Nat.pos_of_ne_zero hz,by simp [inv_div]⟩
lemma div (hq : RatBound q B) (hr : RatBound r D) : RatBound (q/r) (B*D) := by
  simpa only [div_eq_mul_inv] using hq.mul hr.inv
lemma pow (hq : RatBound q B) (k : ℕ) : RatBound (q^k) (B^k) := by
  induction k with
  | zero => simpa using one 1 (by decide)
  | succ k ih => simpa only [pow_succ] using ih.mul hq
lemma min_one (hq : RatBound q B) : RatBound (min 1 q) B := by
  by_cases h : 1≤q
  · rw [min_eq_left h]; exact one B hq.one_le
  · rw [min_eq_right (le_of_not_ge h)]; exact hq
lemma den_le (hq : RatBound q B) : q.den≤B := by
  obtain ⟨a,b,ha,hb,hpos,rfl⟩ := hq
  have he : ((a:ℚ)/(b:ℚ))=Rat.divInt (a:ℤ) (b:ℤ) := by simp [Rat.divInt_eq_div]
  rw [he]
  have hd := Rat.den_dvd (a:ℤ) (b:ℤ)
  exact (Nat.le_of_dvd hpos (Int.natCast_dvd_natCast.mp hd)).trans hb
lemma num_le (hq : RatBound q B) : q.num.natAbs≤B := by
  obtain ⟨a,b,ha,hb,hpos,rfl⟩ := hq
  have he : ((a:ℚ)/(b:ℚ))=Rat.divInt (a:ℤ) (b:ℤ) := by simp [Rat.divInt_eq_div]
  rw [he,Rat.num_divInt]
  have hs : (b:ℤ).sign=1 := Int.sign_eq_one_of_pos (by exact_mod_cast hpos)
  rw [hs,one_mul]
  rw [Int.natAbs_ediv,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.div_le_self _ _).trans ha
end RatBound

section ActualSize
open scoped BigOperators Classical
lemma RatBound.nat_div (a b B : ℕ) (ha : a≤B) (hb : b≤B) (hB : 0<B) : RatBound ((a:ℚ)/b) B := by
  by_cases hz : b=0
  · subst b; simpa using RatBound.zero B hB
  · exact ⟨a,b,ha,hb,Nat.pos_of_ne_zero hz,rfl⟩
lemma indicator_list_sum {X : Type*} (P : X → Prop) (l : List X) :
    (l.map (fun x => if P x then (1:ℚ) else 0)).sum=(l.countP (fun x => decide (P x)):ℚ) := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : P x <;> simp [hx,ih,add_comm]
variable {Γ : Type*} [sectionInstance118 : Fintype Γ] [sectionInstance119 : DecidableEq Γ]
omit sectionInstance118 sectionInstance119 in
lemma rationalTypeRatio [Fintype Γ] [DecidableEq Γ] (gs : List (Γ × Γ)) (l : List (Set Γ)) (p r : Γ × Γ) :
    rationalEmpirical (rationalPlain gs (fun _ => 1)) l /
      rationalEmpirical (rationalDefect gs p r) l =
      (l.countP (fun S => decide (PlainState gs S)):ℚ)/
        (l.countP (fun S => decide (DefectState gs p r S)):ℚ) := by
  unfold rationalEmpirical rationalPlain rationalDefect
  rw [indicator_list_sum,indicator_list_sum]
  by_cases hz : l.length=0
  · have he : l=[] := List.length_eq_zero_iff.mp hz
    simp [he]
  · exact div_div_div_cancel_right₀ (by exact_mod_cast hz : (l.length:ℚ)≠0) _ _
lemma rationalLearn_bound (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℚ)
    (l : List (Set Γ)) (B N : ℕ) (hN : 0<N) (hlen : l.length≤N)
    (hw : ∀ p r,RatBound (w p r) B) (p r : Γ × Γ) :
    RatBound (rationalLearn gs w l p r) (B*N) := by
  unfold rationalLearn
  split_ifs
  · apply (hw p r).mul
    rw [rationalTypeRatio]
    exact RatBound.nat_div _ _ N ((List.countP_le_length).trans hlen)
      ((List.countP_le_length).trans hlen) hN
  · exact (hw p r).mono (Nat.le_mul_of_pos_right _ hN)
lemma rationalHistory_bound {X : Type*} (gs : List (Γ × Γ)) (sample : X → List (Set Γ))
    (N : ℕ) (hN : 0<N) (hs : ∀ x,(sample x).length≤N) (h : List X) (p r : Γ × Γ) :
    RatBound (rationalHistory gs sample h p r) (4*N^h.length) := by
  induction h using List.reverseRecOn generalizing p r with
  | nil => simpa [rationalHistory] using RatBound.nat 4 4 (by omega) (by omega)
  | append_singleton h x ih =>
    have he : rationalHistory gs sample (h++[x])=rationalLearn gs (rationalHistory gs sample h) (sample x) := by
      funext p r; simp [rationalHistory,List.foldl_append]
    rw [he]
    have hh := rationalLearn_bound gs (rationalHistory gs sample h) (sample x) (4*N^h.length) N hN (hs x) ih p r
    simpa only [List.length_append,List.length_singleton,pow_succ,Nat.mul_assoc] using hh
omit sectionInstance119 in
lemma rationalMultiplier_bound [DecidableEq Γ] (gs : List (Γ × Γ)) (w : (Γ × Γ) → (Γ × Γ) → ℚ)
    (B : ℕ) (hB : 0<B) (hw : ∀ p r,RatBound (w p r) B) (S : Set Γ) :
    RatBound (rationalMultiplier gs w S) B := by
  unfold rationalMultiplier
  split_ifs
  · exact hw _ _
  · exact RatBound.one B hB
lemma rationalRho_bound (n : ℕ) (hn : 0<n) : RatBound (rationalRho n) (2*n) := by
  refine ⟨2*n-1,2*n,by omega,le_rfl,by omega,?_⟩
  have hnn : (n:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : ((2*n-1:ℕ):ℚ)=2*(n:ℚ)-1 := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  rw [he,rationalRho]
  push_cast
  field_simp
omit sectionInstance118 sectionInstance119 in
lemma rationalAnneal_bound [Fintype Γ] [DecidableEq Γ] (M : Matroid Γ) (n j : ℕ) (hn : 0<n) (S : Set Γ) :
    RatBound (rationalAnneal M n j S) ((2*n)^(n*j)) := by
  have hh := ((rationalRho_bound n hn).pow j).pow (n-(M.eRk S).toNat)
  unfold rationalAnneal
  apply hh.mono
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by omega : 0<2*n)
  nlinarith [Nat.sub_le n (M.eRk S).toNat]
end ActualSize

section StoredSize
open scoped BigOperators Classical
variable (n N L : ℕ) (hN : 0<N)
include hN
lemma observedSets_length (x : PhaseSample n N) : (observedSets n N x).length=N := by
  rw [observedSets,List.length_map,FiniteChain.Sample.toList_length]
  omega
lemma rationalStored_bound (h : List (PhaseSample n N)) (hlen : h.length≤L) (j : ℕ) (p r) :
    RatBound (rationalStored n N h j p r) (4*N^L) := by
  have hd := rationalHistory_bound (pairedSlots n) (observedSets n N) N hN
    (fun x => (observedSets_length n N hN x).le) (h.take j) p r
  apply hd.mono
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right hN
  rw [List.length_take]
  exact (Nat.min_le_right _ _).trans hlen
lemma rationalWeight_bound (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
    (h : List (PhaseSample n N)) (hlen : h.length≤L) (j : ℕ) (hj : j≤L) (S : Set (Fin n ⊕ Fin n)) :
    RatBound (rationalWeight (pairedSlots n) (rationalStored n N h j) (rationalAnneal M n j) S)
      (4*N^L*(2*n)^(n*L)) := by
  unfold rationalWeight
  apply RatBound.mul
  · exact rationalMultiplier_bound _ _ _ (by positivity) (rationalStored_bound n N L hN h hlen j) S
  · apply (rationalAnneal_bound M n j hn S).mono
    apply Nat.pow_le_pow_right (by omega : 0<2*n)
    exact Nat.mul_le_mul_left n hj
lemma rationalAcceptance_bound (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n))
    (h : List (PhaseSample n N)) (hlen : h.length≤L) (j : ℕ) (hj : j≤L)
    (S T : ChainIndex (pairedSlots n)) :
    RatBound (rationalAcceptance (pairedSlots n) (rationalStored n N h j) (rationalAnneal M n j) S T)
      ((4*N^L*(2*n)^(n*L))^2) := by
  unfold rationalAcceptance
  have ha := (rationalWeight_bound n N L hN hn M h hlen j hj T.val).div
    (rationalWeight_bound n N L hN hn M h hlen j hj S.val)
  simpa only [pow_two] using ha.min_one
end StoredSize

open scoped BigOperators Classical
def drawWordBound (n N L : ℕ) : ℕ := 2*(2+N*L+(2*n)*(n*L))+n^2+n+4
lemma acceptance_word_bound (n N L : ℕ) :
    (4*N^L*(2*n)^(n*L))^2 ≤ 2^(drawWordBound n N L) := by
  have hN := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=N)).le L
  have hn := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=2*n)).le (n*L)
  have hw : 4*N^L*(2*n)^(n*L)≤2^(2+N*L+(2*n)*(n*L)) := by
    calc
      _ ≤ 4*(2^N)^L*(2^(2*n))^(n*L) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN) hn
      _ = _ := by rw [←pow_mul,←pow_mul]; rw [show (4:ℕ)=2^2 by norm_num,←pow_add,←pow_add]
  calc
    _ ≤ (2^(2+N*L+(2*n)*(n*L)))^2 := Nat.pow_le_pow_left hw 2
    _ = 2^(2*(2+N*L+(2*n)*(n*L))) := by rw [←pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold drawWordBound; omega)
lemma drawWordBound_ge_one (n N L : ℕ) : 1≤drawWordBound n N L := by unfold drawWordBound; omega
lemma drawWordBound_ge_n (n N L : ℕ) : n≤drawWordBound n N L := by unfold drawWordBound; omega
lemma drawWordBound_exchange (n N L : ℕ) : Nat.clog 2 (n^2)≤drawWordBound n N L := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_two_pow_self (n:=n^2)).le.trans (Nat.pow_le_pow_right (by omega) (by unfold drawWordBound; omega))

section ActualFits
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M : Matroid (Fin n ⊕ Fin n)) (N L : ℕ) (hN : 0<N)
local notation "GS" => pairedSlots n
local notation "H" => drawWordBound n N L
include hN in
lemma actualStepTree_fits (h : List (PhaseSample n N)) (hlen : h.length≤L) (j : ℕ) (hj : j≤L)
    (x : ChainIndex GS) : DrawTree.Fits H 3 (actualStepTree n hn M N h j x) := by
  let : Nonempty (ExchangeChoice x.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  unfold actualStepTree rationalMetropolis
  apply DrawTree.fits_bind H 1 2 _ _
  · apply DrawTree.bernoulli_fits
    norm_num
    exact drawWordBound_ge_one n N L
  · intro lazy
    cases lazy with
    | true => trivial
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      apply DrawTree.fits_bind H 1 1 _ _
      · apply DrawTree.uniformChoice_fits
        rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]
        exact drawWordBound_exchange n N L
      · intro a
        unfold rationalExchange
        split_ifs
        · apply DrawTree.map_fits
          apply DrawTree.bernoulli_fits
          apply Nat.clog_le_of_le_pow
          exact (rationalAcceptance_bound n N L hN hn M h hlen j hj x _).den_le.trans
            (acceptance_word_bound n N L)
        · trivial
include hN in
lemma actualTraceTree_fits (h : List (PhaseSample n N)) (hlen : h.length≤L) (j cap : ℕ) (hj : j≤L)
    (x : PlainIndex GS) : DrawTree.Fits H (3*(cap+1)) (actualTraceTree n hn M N h j cap x) := by
  exact hittingTree_fits _ _ H 3 (cap+1) (actualStepTree_fits n hn M N L hN h hlen j hj) x.val
include hN in
lemma actualRestartTree_fits (h : List (PhaseSample n N)) (hlen : h.length≤L) (cap j : ℕ) (hj : j≤L) :
    DrawTree.Fits H (1+3*j*(cap+1)*(20*n^4*(n*(L+1)+2))) (actualRestartTree n hn M N L h cap j) := by
  let := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
  induction j with
  | zero =>
    rw [actualRestartTree]
    simp only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero]
    apply DrawTree.map_fits
    apply DrawTree.uniformChoice_fits
    rw [plainIndex_card,Nat.clog_pow 2 n (by omega)]
    exact drawWordBound_ge_n n N L
  | succ j ih =>
    rw [actualRestartTree]
    have hh := DrawTree.optionBind_fits (actualRestartTree n hn M N L h cap j)
      (DrawTree.iterate (actualTraceTree n hn M N h (j+1) cap) (20*n^4*(n*(L+1)+2))) H
      (1+3*j*(cap+1)*(20*n^4*(n*(L+1)+2))) (3*(cap+1)*(20*n^4*(n*(L+1)+2)))
      (ih (by omega))
      (DrawTree.iterate_fits _ H (3*(cap+1)) _ (actualTraceTree_fits n hn M N L hN h hlen (j+1) cap hj))
    convert hh using 1 ; ring

def phaseDrawBound (n N L : ℕ) : ℕ := 1+3*L*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))+3*N
include hN in
lemma actualPhaseTree_fits (h : List (PhaseSample n N)) (hlen : h.length≤L) :
    DrawTree.Fits H (phaseDrawBound n N L) (actualPhaseTree n hn M N L h) := by
  unfold actualPhaseTree
  split_ifs
  · have hstart : DrawTree.Fits H (1+3*L*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))) (actualStartTree n hn M N L h) := by
      apply DrawTree.map_fits
      apply DrawTree.fits_mono_steps H _ _ _ _
        (actualRestartTree_fits n hn M N L hN h hlen (restartCap n L) h.length hlen)
      gcongr
    apply DrawTree.optionBind_fits _ _ H _ (3*N) hstart
    intro x
    apply DrawTree.map_fits
    apply DrawTree.fits_mono_steps H (3*(N-1)) (3*N) (by omega)
    exact DrawTree.sample_fits _ H 3 (N-1) (actualStepTree_fits n hn M N L hN h hlen h.length hlen) x
  · cases phaseDrawBound n N L <;> trivial
end ActualFits

namespace DrawTree
variable {A B C : Type*}
lemma bind_assoc (t : DrawTree A) (f : A → DrawTree B) (g : B → DrawTree C) :
    (t.bind f).bind g=t.bind (fun a => (f a).bind g) := by
  induction t with
  | leaf a => rfl
  | draw v k ih => simp only [bind,ih]
lemma optionBind_assoc (t : DrawTree (Option A)) (f : A → DrawTree (Option B)) (g : B → DrawTree (Option C)) :
    (t.optionBind f).optionBind g=t.optionBind (fun a => (f a).optionBind g) := by
  simp only [optionBind,bind_assoc]
  congr 1; funext a; cases a <;> rfl
lemma leaf_fits (H M : ℕ) (a : A) : Fits H M (.leaf a) := by cases M <;> trivial
end DrawTree
section AlgorithmFits
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (hN : 0<N)
local notation "K" => pairedMatroid M₁ M₂
local notation "H" => drawWordBound n N L
local notation "B" => phaseDrawBound n N L
include hN in
lemma rationalWitnessTree_fits (h : List (PhaseSample n N)) (hlen : h.length≤L) :
    DrawTree.Fits H B (rationalWitnessTree n hn M₁ M₂ N L h) := by
  unfold rationalWitnessTree
  split_ifs
  · apply DrawTree.fits_mono_steps H _ B _ _
      (actualRestartTree_fits n hn K N L hN h hlen (restartCap n L) h.length hlen)
    unfold phaseDrawBound
    have hh : 3*h.length*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))≤
        3*L*(restartCap n L+1)*(20*n^4*(n*(L+1)+2)) := by gcongr
    omega
  · exact DrawTree.leaf_fits H B none
include hN in
lemma rational_history_finish_fits (h : List (PhaseSample n N)) (k : ℕ) (hlen : h.length+k≤L) :
    DrawTree.Fits H (B*(k+1))
      ((DrawTree.history (actualPhaseTree n hn K N L) k h).optionBind (fun h =>
        (rationalWitnessTree n hn M₁ M₂ N L h).map (Option.map (rationalGuard n M₁ M₂ N L h)))) := by
  induction k generalizing h with
  | zero =>
    simp only [DrawTree.history,DrawTree.pureSome,DrawTree.optionBind,DrawTree.bind,Nat.zero_add,Nat.mul_one]
    exact DrawTree.map_fits _ _ H B (rationalWitnessTree_fits n hn M₁ M₂ N L hN h (by omega))
  | succ k ih =>
    rw [DrawTree.history,DrawTree.optionBind_assoc]
    have hh := DrawTree.optionBind_fits
      (actualPhaseTree n hn K N L h)
      (fun x => (DrawTree.history (actualPhaseTree n hn K N L) k (h++[x])).optionBind (fun h =>
        (rationalWitnessTree n hn M₁ M₂ N L h).map (Option.map (rationalGuard n M₁ M₂ N L h))))
      H B (B*(k+1)) (actualPhaseTree_fits n hn K N L hN h (by omega)) (by
        intro x; apply ih; simp only [List.length_append,List.length_singleton]; omega)
    convert hh using 1 ; ring
def algorithmDrawBound (n N L : ℕ) : ℕ := phaseDrawBound n N L*(L+1)
include hN in
lemma rationalAlgorithmTree_fits : DrawTree.Fits H (algorithmDrawBound n N L) (rationalAlgorithmTree n hn M₁ M₂ N L) :=
  rational_history_finish_fits n hn M₁ M₂ N L hN [] L (by simp)
end AlgorithmFits

namespace DrawTree
variable {A B : Type*}
def All (p : A → Prop) : DrawTree A → Prop
  | .leaf a => p a
  | .draw _ k => ∀ i,All p (k i)
lemma all_bind (t : DrawTree A) (f : A → DrawTree B) (p : B → Prop)
    (hf : ∀ a,All p (f a)) : All p (t.bind f) := by
  induction t with
  | leaf a => exact hf a
  | draw v k ih => exact ih
lemma all_map (t : DrawTree A) (f : A → B) (p : B → Prop) (hf : ∀ a,p (f a)) : All p (t.map f) :=
  all_bind t _ p hf
lemma run_all (H D M : ℕ) (t : DrawTree A) (p : A → Prop) (ht : All p t) (bits) (a : A)
    (ha : run H D M t bits=some a) : p a := by
  induction M generalizing t with
  | zero =>
    cases t with
    | leaf x => simp only [run,Option.some.injEq] at ha; exact ha ▸ ht
    | draw v k => simp [run] at ha
  | succ M ih =>
    cases t with
    | leaf x => simp only [run,Option.some.injEq] at ha; exact ha ▸ ht
    | draw v k =>
      simp only [run] at ha
      split_ifs at ha with h
      · split at ha
        · simp at ha
        · exact ih _ (ht _) _ ha
end DrawTree
section AlgorithmAll
open scoped Classical
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ)
include hn in
lemma rationalAlgorithmTree_all : DrawTree.All
    (fun a : Option ℚ => ∀ z,a=some z → 0≤z ∧
      (M₂.E=Set.univ → M₁.eRank=M₂.eRank → commonBaseCount M₁ M₂=0 → z=0))
    (rationalAlgorithmTree n hn M₁ M₂ N L) := by
  unfold rationalAlgorithmTree DrawTree.optionBind
  apply DrawTree.all_bind
  intro a
  cases a with
  | none => intro z; simp
  | some h =>
    apply DrawTree.all_map
    intro a
    cases a with
    | none => intro z; simp
    | some x =>
      intro z hz
      simp only [Option.map_some,Option.some.injEq] at hz
      subst z
      exact ⟨rationalGuard_nonneg n hn M₁ M₂ N L h x,
        fun hE hr hZ => rationalGuard_zero n M₁ M₂ N L hE hr hZ h x⟩
end AlgorithmAll
open scoped BigOperators Classical
lemma uniformAverage_one_sub {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) :
    uniformAverage (fun x => 1-f x)=1-uniformAverage f := by
  unfold uniformAverage
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [sub_div,div_self (by exact_mod_cast ne_of_gt (Fintype.card_pos))]
lemma rejectionBudget (M : ℕ) : (M:ℝ)*(1/2:ℝ)^(M+6)≤1/64 := by
  have hM : (M:ℝ)≤(2:ℝ)^M := by exact_mod_cast (Nat.lt_two_pow_self (n:=M)).le
  have h := mul_le_mul_of_nonneg_right hM (by positivity : 0≤(1/2:ℝ)^(M+6))
  apply h.trans
  rw [pow_add,←mul_assoc,←mul_pow]
  norm_num
abbrev FairBank (n N L : ℕ) :=
  Fin (algorithmDrawBound n N L) → Fin (algorithmDrawBound n N L+6) → BitWord (drawWordBound n N L)
noncomputable def fairOutput (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (bits : FairBank n N L) : ℚ :=
  ((DrawTree.run (drawWordBound n N L) (algorithmDrawBound n N L+6) (algorithmDrawBound n N L)
    (rationalAlgorithmTree n hn M₁ M₂ N L) bits).join).getD 0
lemma fairOutput_nonneg (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (bits : FairBank n N L) :
    0≤fairOutput n hn M₁ M₂ N L bits := by
  unfold fairOutput
  generalize he : DrawTree.run _ _ _ _ bits=a
  cases a with
  | none => simp
  | some a =>
    cases a with
    | none => simp
    | some z =>
      simp only [Option.join_some,Option.getD_some]
      exact (DrawTree.run_all _ _ _ _ _ (rationalAlgorithmTree_all n hn M₁ M₂ N L) bits (some z) he z rfl).1
lemma fairOutput_zero (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ)
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (hZ : commonBaseCount M₁ M₂=0) (bits : FairBank n N L) :
    fairOutput n hn M₁ M₂ N L bits=0 := by
  unfold fairOutput
  generalize he : DrawTree.run _ _ _ _ bits=a
  cases a with
  | none => simp
  | some a =>
    cases a with
    | none => simp
    | some z =>
      simp only [Option.join_some,Option.getD_some]
      exact (DrawTree.run_all _ _ _ _ _ (rationalAlgorithmTree_all n hn M₁ M₂ N L) bits (some z) he z rfl).2 hE₂ hr hZ

theorem fair_single_success (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N : ℕ)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (b : ℕ) (hb : (1/2:ℝ)^b ≤ (ε:ℝ)/10)
    (hN : (10:ℝ)^10*(annealLength n b+1)*n^14/(annealTolerance (ε:ℝ) (annealLength n b))^2 ≤ N) :
    11/16 ≤ uniformAverage (fun bits : FairBank n N (annealLength n b) =>
      if relativeAccuracy ε (commonBaseCount M₁ M₂) (fairOutput n hn M₁ M₂ N (annealLength n b) bits) then (1:ℝ) else 0) := by
  by_cases hZ : commonBaseCount M₁ M₂=0
  · simp only [fairOutput_zero n hn M₁ M₂ N _ hE₂ hr hZ,hZ,relativeAccuracy,Nat.cast_zero,mul_zero,le_refl,and_self,ite_true,uniformAverage_const]
    norm_num
  have hN0 : 0<N := by
    have h : 0<(10:ℝ)^10*(annealLength n b+1)*n^14/(annealTolerance (ε:ℝ) (annealLength n b))^2 := by
      have hε : (0:ℝ)<ε := by exact_mod_cast hε0
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      unfold annealTolerance
      positivity
    exact_mod_cast lt_of_lt_of_le h hN
  let L := annealLength n b
  let φ : ℚ → ℝ := fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then 1 else 0
  have hs := rational_algorithm_success n hn M₁ M₂ N hE₁ hE₂ hr ε hε0 hε1 b hb (Nat.pos_of_ne_zero hZ) hN
  have hrun := DrawTree.run_lower (drawWordBound n N L) (algorithmDrawBound n N L+6) (algorithmDrawBound n N L)
    (rationalAlgorithmTree n hn M₁ M₂ N L) (rationalAlgorithmTree_fits n hn M₁ M₂ N L hN0)
    (DrawTree.optionValue φ) (by intro a; cases a with
      | none => norm_num [DrawTree.optionValue]
      | some z => dsimp [DrawTree.optionValue,φ]; split_ifs <;> norm_num)
    (by intro a; cases a with
      | none => norm_num [DrawTree.optionValue]
      | some z => dsimp [DrawTree.optionValue,φ]; split_ifs <;> norm_num)
  have hm : uniformAverage (fun bits : FairBank n N L => DrawTree.optionValue (DrawTree.optionValue φ)
      (DrawTree.run (drawWordBound n N L) (algorithmDrawBound n N L+6) (algorithmDrawBound n N L)
        (rationalAlgorithmTree n hn M₁ M₂ N L) bits)) ≤
      uniformAverage (fun bits : FairBank n N L => φ (fairOutput n hn M₁ M₂ N L bits)) := by
    apply uniformAverage_mono
    intro bits
    unfold fairOutput
    generalize DrawTree.run _ _ _ _ bits=a
    cases a with
    | none => dsimp [DrawTree.optionValue,φ]; split_ifs <;> norm_num
    | some a => cases a <;> dsimp [DrawTree.optionValue,φ] <;> split_ifs <;> norm_num
  have hbudget := rejectionBudget (algorithmDrawBound n N L)
  change 11/16≤uniformAverage (fun bits : FairBank n N L => φ (fairOutput n hn M₁ M₂ N L bits))
  change 3/4≤(rationalAlgorithmTree n hn M₁ M₂ N L).expectation (DrawTree.optionValue φ) at hs
  linarith
open scoped BigOperators Classical

def rationalMedian (l : List ℚ) : ℚ := (l.mergeSort (· ≤ ·)).getD (l.length/2) 0

def outsideInterval (a b x : ℚ) : Bool := decide (¬(a≤x ∧ x≤b))
lemma median_bad_count (l : List ℚ) (hl : 0<l.length) (a b : ℚ)
    (hbad : ¬(a≤rationalMedian l ∧ rationalMedian l≤b)) :
    l.length ≤ 2*l.countP (outsideInterval a b) := by
  let s := l.mergeSort (· ≤ ·)
  have hlen : s.length=l.length := List.length_mergeSort _
  have hs : s.SortedLE := List.sortedLE_mergeSort
  have hk : l.length/2<s.length := by rw [hlen]; omega
  have he : rationalMedian l=s[l.length/2] := List.getD_eq_getElem s 0 hk
  rw [he] at hbad
  have hc : s.countP (outsideInterval a b)=l.countP (outsideInterval a b) :=
    List.Perm.countP_eq _ (List.mergeSort_perm _ _)
  by_cases ha : a ≤ s[l.length/2]
  · have hb : b < s[l.length/2] := lt_of_not_ge (fun hh => hbad ⟨ha,hh⟩)
    have htail : (s.drop (l.length/2)).countP (outsideInterval a b)=(s.drop (l.length/2)).length := by
      apply List.countP_eq_length.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop]
      apply decide_eq_true
      intro hh
      have hm := hs.getElem_le_getElem_of_le (i := l.length/2) (j := l.length/2+i) (hi := hk) (hj := by simp only [List.length_drop] at hi; omega) (by omega)
      exact (not_le_of_gt (hb.trans_le hm)) hh.2
    have hdecomp := List.countP_append (p := outsideInterval a b)
      (l₁ := s.take (l.length/2)) (l₂ := s.drop (l.length/2))
    rw [List.take_append_drop,htail,hc,List.length_drop,hlen] at hdecomp
    omega
  · have hfront : (s.take (l.length/2+1)).countP (outsideInterval a b)=(s.take (l.length/2+1)).length := by
      apply List.countP_eq_length.mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_take]
      apply decide_eq_true
      intro hh
      have hi' : i≤l.length/2 := by simp only [List.length_take] at hi; omega
      have hm := hs.getElem_le_getElem_of_le (i := i) (j := l.length/2) (hi := by simp only [List.length_take] at hi; omega) (hj := hk) hi'
      exact ha (hh.1.trans hm)
    have hdecomp := List.countP_append (p := outsideInterval a b)
      (l₁ := s.take (l.length/2+1)) (l₂ := s.drop (l.length/2+1))
    rw [List.take_append_drop,hfront,hc,List.length_take,hlen] at hdecomp
    omega

lemma uniformAverage_mul_const {X : Type*} [Fintype X] (f : X → ℝ) (c : ℝ) :
    uniformAverage (fun x => f x*c)=uniformAverage f*c := by
  unfold uniformAverage
  rw [← Finset.sum_mul]
  ring

lemma countP_ofFn_cons {X : Type*} (p : X → Bool) (x : X) {R : ℕ} (xs : Fin R → X) :
    (List.ofFn (Fin.cons x xs)).countP p=(if p x then 1 else 0)+(List.ofFn xs).countP p := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,List.countP_cons]
  change (List.ofFn xs).countP p+(if p x then 1 else 0)=(if p x then 1 else 0)+(List.ofFn xs).countP p
  omega

lemma independent_bad_moment {X : Type*} [Fintype X] [Nonempty X]
    (bad : X → Bool) (R : ℕ) :
    uniformAverage (fun xs : Fin R → X => (4:ℝ)^((List.ofFn xs).countP bad))=
      (1+3*uniformAverage (fun x => if bad x then (1:ℝ) else 0))^R := by
  induction R with
  | zero => simp [List.ofFn_zero,uniformAverage_const]
  | succ R ih =>
    rw [uniformAverage_fin_succ]
    simp_rw [countP_ofFn_cons,pow_add,uniformAverage_mul_left,ih]
    rw [uniformAverage_mul_const]
    have he : (fun x : X => (4:ℝ)^(if bad x then 1 else 0:ℕ))=
        fun x => 1+3*(if bad x then (1:ℝ) else 0) := by
      funext x; cases bad x <;> norm_num
    rw [he,uniformAverage_add,uniformAverage_const,uniformAverage_mul_left,pow_succ]
    ring

lemma countP_map {X Y : Type*} (l : List X) (f : X → Y) (p : Y → Bool) :
    (l.map f).countP p=l.countP (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.countP_cons,ih]

theorem median_failure_bound {X : Type*} [Fintype X] [Nonempty X]
    (output : X → ℚ) (a b : ℚ) (R : ℕ) (hR : 0<R)
    (hbad : uniformAverage (fun x => if outsideInterval a b (output x) then (1:ℝ) else 0)≤5/16) :
    uniformAverage (fun xs : Fin R → X =>
      if outsideInterval a b (rationalMedian (List.ofFn (fun i => output (xs i))))
      then (1:ℝ) else 0) ≤ (31/32:ℝ)^R := by
  let bad : X → Bool := fun x => outsideInterval a b (output x)
  have hx : ∀ xs : Fin R → X,
      (if outsideInterval a b (rationalMedian (List.ofFn (fun i => output (xs i)))) then (1:ℝ) else 0)
      ≤ (4:ℝ)^((List.ofFn xs).countP bad)/(2:ℝ)^R := by
    intro xs
    by_cases he : outsideInterval a b (rationalMedian (List.ofFn (fun i => output (xs i))))=true
    · rw [if_pos he]
      have hc := median_bad_count (List.ofFn (fun i => output (xs i))) (by simpa using hR) a b (by
        simpa only [outsideInterval,decide_eq_true_eq] using he)
      have hmap : List.ofFn (fun i => output (xs i))=(List.ofFn xs).map output := by rw [List.map_ofFn]; rfl
      rw [hmap,countP_map,List.length_map,List.length_ofFn] at hc
      have hp : (2:ℝ)^R≤4^((List.ofFn xs).countP bad) := by
        calc
          (2:ℝ)^R ≤ 2^(2*((List.ofFn xs).countP bad)) := pow_le_pow_right₀ (by norm_num) hc
          _ = _ := by rw [pow_mul]; norm_num
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using hp)
    · rw [if_neg he]; positivity
  have hm := uniformAverage_mono _ _ hx
  have hrw : uniformAverage (fun xs : Fin R → X => (4:ℝ)^((List.ofFn xs).countP bad)/(2:ℝ)^R)=
      (1+3*uniformAverage (fun x => if bad x then (1:ℝ) else 0))^R/(2:ℝ)^R := by
    simp_rw [div_eq_mul_inv]
    rw [uniformAverage_mul_const,independent_bad_moment]
  rw [hrw] at hm
  apply hm.trans
  rw [←div_pow]
  apply pow_le_pow_left₀ (by
    apply div_nonneg _ (by norm_num)
    have hz := uniformAverage_nonneg (fun x => if bad x then (1:ℝ) else 0) (by intro x; split_ifs <;> norm_num)
    linarith)
  dsimp [bad] at *
  linarith

def repetitionCount (δ : ℚ) : ℕ := 64*(δ.den.bits.length+1)
lemma repetitionCount_pos (δ : ℚ) : 0<repetitionCount δ := by unfold repetitionCount; omega
lemma rational_binary_accuracy (δ : ℚ) (hδ : 0<δ) :
    (1/2:ℝ)^(δ.den.bits.length+1) ≤ (δ:ℝ) := by
  have hd : (0:ℝ)<δ.den := by exact_mod_cast δ.den_pos
  have hn : (1:ℝ)≤(δ.num:ℝ) := by exact_mod_cast (show (1:ℤ)≤δ.num by have h := Rat.num_pos.mpr hδ; omega)
  have hp : (δ.den:ℝ)≤(2:ℝ)^(δ.den.bits.length+1) := by
    exact_mod_cast (Nat.le_of_lt ((Nat.size_le.mp (show δ.den.size≤δ.den.bits.length+1 by rw [Nat.size_eq_bits_len]; omega))))
  rw [one_div,inv_pow,Rat.cast_def]
  apply le_trans (inv_anti₀ hd hp)
  rw [inv_eq_one_div]
  exact div_le_div_of_nonneg_right hn hd.le
lemma confidence_decay (δ : ℚ) (hδ : 0<δ) :
    (31/32:ℝ)^(repetitionCount δ) ≤ (δ:ℝ) := by
  unfold repetitionCount
  rw [pow_mul]
  apply le_trans _ (rational_binary_accuracy δ hδ)
  apply pow_le_pow_left₀ (by positivity)
  norm_num

theorem median_confidence {X : Type*} [Fintype X] [Nonempty X]
    (output : X → ℚ) (a b : ℚ) (δ : ℚ) (hδ : 0<δ)
    (hbad : uniformAverage (fun x => if outsideInterval a b (output x) then (1:ℝ) else 0)≤5/16) :
    1-(δ:ℝ) ≤ uniformAverage (fun xs : Fin (repetitionCount δ) → X =>
      if a≤rationalMedian (List.ofFn (fun i => output (xs i))) ∧
        rationalMedian (List.ofFn (fun i => output (xs i)))≤b then (1:ℝ) else 0) := by
  have h := (median_failure_bound output a b (repetitionCount δ) (repetitionCount_pos δ) hbad).trans
    (confidence_decay δ hδ)
  have he : (fun xs : Fin (repetitionCount δ) → X =>
      if outsideInterval a b (rationalMedian (List.ofFn (fun i => output (xs i)))) then (1:ℝ) else 0)=
    fun xs => 1-(if a≤rationalMedian (List.ofFn (fun i => output (xs i))) ∧
        rationalMedian (List.ofFn (fun i => output (xs i)))≤b then (1:ℝ) else 0) := by
    funext xs
    simp only [outsideInterval,decide_eq_true_eq]
    split_ifs <;> simp_all
  rw [he] at h
  have hei : uniformAverage (fun xs : Fin (repetitionCount δ) → X =>
      1-(if a≤rationalMedian (List.ofFn (fun i => output (xs i))) ∧
        rationalMedian (List.ofFn (fun i => output (xs i)))≤b then (1:ℝ) else 0))=
      1-uniformAverage (fun xs : Fin (repetitionCount δ) → X =>
      if a≤rationalMedian (List.ofFn (fun i => output (xs i))) ∧
        rationalMedian (List.ofFn (fun i => output (xs i)))≤b then (1:ℝ) else 0) := by
    unfold uniformAverage
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [sub_div,div_self (by exact_mod_cast ne_of_gt (Fintype.card_pos))]
  rw [hei] at h
  linarith

open scoped BigOperators Classical
lemma rationalMedian_all (p : ℚ → Prop) (l : List ℚ) (h0 : p 0) (hl : ∀ z∈l,p z) : p (rationalMedian l) := by
  unfold rationalMedian
  by_cases h : l.length/2<(l.mergeSort (· ≤ ·)).length
  · rw [List.getD_eq_getElem _ _ h]
    apply hl
    exact (List.mem_mergeSort).mp (List.getElem_mem h)
  · have hl0 : l.length=0 := by simp only [List.length_mergeSort] at h; omega
    have he : l=[] := List.length_eq_zero_iff.mp hl0
    simpa [he] using h0

def accuracyExponent (ε : ℚ) : ℕ := ε.den.bits.length+5
lemma accuracyExponent_spec (ε : ℚ) (hε : 0<ε) : (1/2:ℝ)^(accuracyExponent ε)≤(ε:ℝ)/10 := by
  have h := rational_binary_accuracy ε hε
  have he : (0:ℝ)<ε := by exact_mod_cast hε
  unfold accuracyExponent
  rw [show ε.den.bits.length+5=(ε.den.bits.length+1)+4 by omega,pow_add]
  norm_num
  nlinarith

def sampleCount (n L : ℕ) (ε : ℚ) : ℕ := 10^14*(L+1)^3*n^14*⌈ε⁻¹⌉₊^2+1
lemma sampleCount_pos (n L : ℕ) (ε : ℚ) : 0<sampleCount n L ε := by unfold sampleCount; omega
lemma sampleCount_spec (n L : ℕ) (ε : ℚ) (hε : 0<ε) :
    (10:ℝ)^10*(L+1)*n^14/(annealTolerance (ε:ℝ) L)^2≤ sampleCount n L ε := by
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  have hi : (ε:ℝ)⁻¹≤(⌈ε⁻¹⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil (ε⁻¹)
  have hex : (10:ℝ)^10*(L+1)*n^14/(annealTolerance (ε:ℝ) L)^2=
      (1024*10^10:ℝ)*(L+1)^3*n^14*((ε:ℝ)⁻¹)^2 := by
    unfold annealTolerance
    field_simp
    ; ring
  rw [hex]
  calc
    _ ≤ (10:ℝ)^14*(L+1)^3*n^14*(⌈ε⁻¹⌉₊:ℝ)^2 := by
      gcongr
      norm_num
    _ ≤ _ := by unfold sampleCount; push_cast; linarith

noncomputable def amplifiedOutput (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (δ : ℚ)
    (bits : Fin (repetitionCount δ) → FairBank n N L) : ℚ :=
  rationalMedian (List.ofFn (fun i => fairOutput n hn M₁ M₂ N L (bits i)))
lemma amplifiedOutput_nonneg (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (δ : ℚ) (bits) :
    0≤amplifiedOutput n hn M₁ M₂ N L δ bits := by
  apply rationalMedian_all (fun z => 0≤z) _ (by norm_num)
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact fairOutput_nonneg n hn M₁ M₂ N L (bits i)
lemma amplifiedOutput_zero (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (δ : ℚ)
    (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank) (hZ : commonBaseCount M₁ M₂=0) (bits) :
    amplifiedOutput n hn M₁ M₂ N L δ bits=0 := by
  apply rationalMedian_all (fun z => z=0) _ rfl
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact fairOutput_zero n hn M₁ M₂ N L hE₂ hr hZ (bits i)

theorem amplified_success (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N : ℕ)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ)
    (b : ℕ) (hb : (1/2:ℝ)^b≤(ε:ℝ)/10)
    (hN : (10:ℝ)^10*(annealLength n b+1)*n^14/(annealTolerance (ε:ℝ) (annealLength n b))^2≤N) :
    1-(δ:ℝ)≤uniformAverage (fun bits : Fin (repetitionCount δ) → FairBank n N (annealLength n b) =>
      if relativeAccuracy ε (commonBaseCount M₁ M₂) (amplifiedOutput n hn M₁ M₂ N (annealLength n b) δ bits)
        then (1:ℝ) else 0) := by
  have hbad : uniformAverage (fun bits : FairBank n N (annealLength n b) =>
      if outsideInterval ((1-ε)*(commonBaseCount M₁ M₂:ℚ)) ((1+ε)*(commonBaseCount M₁ M₂:ℚ))
        (fairOutput n hn M₁ M₂ N (annealLength n b) bits) then (1:ℝ) else 0)≤5/16 := by
    have hs := fair_single_success n hn M₁ M₂ N hE₁ hE₂ hr ε hε0 hε1 b hb hN
    have he : (fun bits : FairBank n N (annealLength n b) =>
        if outsideInterval ((1-ε)*(commonBaseCount M₁ M₂:ℚ)) ((1+ε)*(commonBaseCount M₁ M₂:ℚ))
          (fairOutput n hn M₁ M₂ N (annealLength n b) bits) then (1:ℝ) else 0)=
        fun bits => 1-(if relativeAccuracy ε (commonBaseCount M₁ M₂)
          (fairOutput n hn M₁ M₂ N (annealLength n b) bits) then (1:ℝ) else 0) := by
      funext bits
      by_cases hh : relativeAccuracy ε (commonBaseCount M₁ M₂)
          (fairOutput n hn M₁ M₂ N (annealLength n b) bits)
      · simp only [hh,ite_true,sub_self]
        simp only [relativeAccuracy] at hh
        simp [outsideInterval,hh]
      · simp only [hh,ite_false,sub_zero]
        simp only [relativeAccuracy] at hh
        simp [outsideInterval,hh]
    rw [he,uniformAverage_one_sub]
    linarith
  have hm := median_confidence (fairOutput n hn M₁ M₂ N (annealLength n b))
    ((1-ε)*(commonBaseCount M₁ M₂:ℚ)) ((1+ε)*(commonBaseCount M₁ M₂:ℚ)) δ hδ hbad
  convert hm using 1
  congr 1
  funext bits
  unfold relativeAccuracy amplifiedOutput
  split_ifs <;> rfl

abbrev FPRASBank (n : ℕ) (ε δ : ℚ) := Fin (repetitionCount δ) →
  FairBank n (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε))
noncomputable def boundedFPRASOutput (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (ε δ : ℚ) (bits : FPRASBank n ε δ) : ℚ :=
  amplifiedOutput n hn M₁ M₂ (sampleCount n (annealLength n (accuracyExponent ε)) ε)
    (annealLength n (accuracyExponent ε)) δ bits

theorem bounded_fair_experiment (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n))
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ) (hr : M₁.eRank=M₂.eRank)
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ) :
    (∀ bits : FPRASBank n ε δ,0≤boundedFPRASOutput n hn M₁ M₂ ε δ bits ∧
      (commonBaseCount M₁ M₂=0 → boundedFPRASOutput n hn M₁ M₂ ε δ bits=0)) ∧
    1-(δ:ℝ)≤uniformAverage (fun bits : FPRASBank n ε δ =>
      if relativeAccuracy ε (commonBaseCount M₁ M₂) (boundedFPRASOutput n hn M₁ M₂ ε δ bits) then (1:ℝ) else 0) := by
  constructor
  · intro bits
    exact ⟨amplifiedOutput_nonneg n hn M₁ M₂ _ _ δ bits,
      fun hZ => amplifiedOutput_zero n hn M₁ M₂ _ _ δ hE₂ hr hZ bits⟩
  · exact amplified_success n hn M₁ M₂ _ hE₁ hE₂ hr ε δ hε0 hε1 hδ
      (accuracyExponent ε) (accuracyExponent_spec ε hε0)
      (sampleCount_spec n _ ε hε0)

section GreedyOracle
variable {α : Type*} [sectionInstance120 : DecidableEq α]

def greedyOracle (O : Finset α → Bool) : List α → Finset α
  | [] => ∅
  | a::l => let I := greedyOracle O l
            if O (insert a I) then insert a I else I
lemma greedyOracle_correct (M : Matroid α) (O : Finset α → Bool)
    (hO : ∀ I,O I = true ↔ M.Indep (I : Set α)) (l : List α)
    (hE : ∀ a ∈ l,a ∈ M.E) : M.IsBasis (greedyOracle O l : Set α) (l.toFinset : Set α) := by
  induction l with
  | nil => simp [greedyOracle]
  | cons a l ih =>
    have hi := ih (fun x hx => hE x (by simp [hx]))
    have ha := hE a (by simp)
    simp only [greedyOracle]
    split_ifs with h
    · have hind := (hO _).mp h
      apply hind.isBasis_of_subset_of_subset_closure
      · simpa only [List.toFinset_cons,Finset.coe_insert] using Set.insert_subset_insert hi.subset
      · simp only [List.toFinset_cons,Finset.coe_insert]
        apply Set.insert_subset
        · simpa only [Finset.coe_insert] using M.subset_closure _ hind.subset_ground (Finset.mem_insert_self a _)
        · exact hi.subset_closure.trans (M.closure_mono (by simp))
    · apply hi.indep.isBasis_of_subset_of_subset_closure
      · exact hi.subset.trans (by simp)
      · simp only [List.toFinset_cons,Finset.coe_insert]
        apply Set.insert_subset
        · apply hi.indep.mem_closure_iff'.mpr
          refine ⟨ha,?_⟩
          intro hind
          exfalso
          exact h ((hO _).mpr (by simpa using hind))
        · exact hi.subset_closure

def greedyQueryCount : List α → ℕ
  | [] => 0
  | _::l => greedyQueryCount l+1
omit sectionInstance120 in
lemma greedyQueryCount_eq [DecidableEq α] (l : List α) : greedyQueryCount l = l.length := by
  induction l <;> simp_all [greedyQueryCount]

lemma greedyOracle_rank (M : Matroid α) (O : Finset α → Bool)
    (hO : ∀ I,O I = true ↔ M.Indep (I : Set α)) (l : List α)
    (hE : ∀ a ∈ l,a ∈ M.E) :
    (greedyOracle O l).card = (M.eRk (l.toFinset : Set α)).toNat := by
  have h := (greedyOracle_correct M O hO l hE).encard_eq_eRk
  simpa using congrArg ENat.toNat h
end GreedyOracle

open scoped Classical

def queryFinset {n : ℕ} (O : IndependenceOracle n) (which : Bool) (I : Finset (Fin n)) : Bool :=
  O which (fun i => decide (i ∈ I))
def rankOracle {n : ℕ} (O : IndependenceOracle n) (which : Bool) (S : Finset (Fin n)) : ℕ :=
  (greedyOracle (queryFinset O which) ((List.finRange n).filter (fun i => decide (i ∈ S)))).card
lemma queryFinset_exact {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (which : Bool) (I : Finset (Fin n)) :
    queryFinset O which I = true ↔ (if which then M₂ else M₁).Indep (I : Set (Fin n)) := by
  have h := hO which (fun i => decide (i ∈ I))
  have he : {i : Fin n | decide (i ∈ I) = true} = (I : Set (Fin n)) := by ext i; simp
  rw [he] at h
  exact h
lemma rankOracle_correct {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (which : Bool) (S : Finset (Fin n)) :
    rankOracle O which S = ((if which then M₂ else M₁).eRk (S : Set (Fin n))).toNat := by
  have hE : (if which then M₂ else M₁).E = Set.univ := by cases which <;> simpa
  have h := greedyOracle_rank (if which then M₂ else M₁) (queryFinset O which)
    (queryFinset_exact M₁ M₂ O hO which) ((List.finRange n).filter (fun i => decide (i ∈ S)))
    (by intro i _; simp [hE])
  have hs : (((List.finRange n).filter (fun i => decide (i ∈ S))).toFinset : Set (Fin n)) = S := by
    ext i; simp
  rw [hs] at h
  exact h
lemma rankOracle_query_bound {n : ℕ} (S : Finset (Fin n)) :
    greedyQueryCount ((List.finRange n).filter (fun i => decide (i ∈ S))) ≤ n := by
  rw [greedyQueryCount_eq]
  exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := n))

section SumRank
open Set
variable {α β : Type*} [sectionInstance121 : Fintype α] [sectionInstance122 : Fintype β]
omit sectionInstance121 sectionInstance122 in
lemma sum_eRk [Fintype α] [Fintype β] (M : Matroid α) (N : Matroid β) (S : Set (α ⊕ β)) :
    (M.sum N).eRk S = M.eRk (Sum.inl ⁻¹' S) + N.eRk (Sum.inr ⁻¹' S) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis' (Sum.inl ⁻¹' S)
  obtain ⟨J,hJ⟩ := N.exists_isBasis' (Sum.inr ⁻¹' S)
  have hb : (M.sum N).IsBasis' (Sum.inl '' I ∪ Sum.inr '' J) S := by
    rw [Matroid.isBasis'_iff_isBasis_inter_ground,Matroid.sum_isBasis_iff]
    constructor
    · simpa [Set.preimage_image_eq _ Sum.inl_injective,Set.preimage_image_eq _ Sum.inr_injective]
        using hI.isBasis_inter_ground
    · simpa [Set.preimage_image_eq _ Sum.inl_injective,Set.preimage_image_eq _ Sum.inr_injective]
        using hJ.isBasis_inter_ground
  rw [hb.eRk_eq_encard,Set.encard_union_eq (Set.disjoint_image_inl_image_inr),
    Set.InjOn.encard_image Sum.inl_injective.injOn,
    Set.InjOn.encard_image Sum.inr_injective.injOn,hI.encard_eq_eRk,hJ.encard_eq_eRk]

lemma dual_rank_nat (M : Matroid α) (hE : M.E=Set.univ) (S : Set α) :
    (M✶.eRk S).toNat+M.eRank.toNat = S.ncard+(M.eRk Sᶜ).toNat := by
  have h := M.eRk_dual_add_eRank S (by simp [hE])
  rw [hE,← Set.compl_eq_univ_sdiff] at h
  have hh := congrArg ENat.toNat h
  rw [ENat.toNat_add (M✶.isRkFinite_set S).eRk_lt_top.ne
      ((M.eRank_ne_top_iff).mpr inferInstance),
    ENat.toNat_add (M.isRkFinite_set Sᶜ).eRk_lt_top.ne
      (Set.encard_ne_top_iff.mpr (Set.toFinite S))] at hh
  simpa only [Set.ncard,add_comm] using hh
end SumRank

open scoped Classical

def pairedDeficiencyOracle {n : ℕ} (r : ℕ) (O : IndependenceOracle n)
    (Sx Sy : Finset (Fin n)) : ℕ :=
  n+r-(rankOracle O false Sx+Sy.card+rankOracle O true Syᶜ)
lemma paired_rank_nat {n r : ℕ} (M₁ M₂ : Matroid (Fin n))
    (hE₂ : M₂.E=Set.univ) (hr₂ : M₂.eRank=(r:ℕ∞)) (S : Set (Fin n ⊕ Fin n)) :
    ((pairedMatroid M₁ M₂).eRk S).toNat+r =
      (M₁.eRk (Sum.inl ⁻¹' S)).toNat+(Sum.inr ⁻¹' S).ncard+
        (M₂.eRk (Sum.inr ⁻¹' S)ᶜ).toNat := by
  rw [pairedMatroid,sum_eRk,ENat.toNat_add
    (M₁.isRkFinite_set _).eRk_lt_top.ne (M₂✶.isRkFinite_set _).eRk_lt_top.ne]
  have h := dual_rank_nat M₂ hE₂ (Sum.inr ⁻¹' S)
  rw [hr₂,ENat.toNat_natCast] at h
  omega
lemma pairedDeficiencyOracle_correct {n r : ℕ} (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (_ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) (S : Set (Fin n ⊕ Fin n)) :
    pairedDeficiencyOracle r O (Sum.inl ⁻¹' S).toFinset (Sum.inr ⁻¹' S).toFinset =
      n-((pairedMatroid M₁ M₂).eRk S).toNat := by
  have h := paired_rank_nat M₁ M₂ hE₂ hr₂ S
  unfold pairedDeficiencyOracle
  rw [rankOracle_correct M₁ M₂ O hO hE₁ hE₂,rankOracle_correct M₁ M₂ O hO hE₁ hE₂]
  simp only [Bool.false_eq_true,ite_false,ite_true,Set.coe_toFinset,Finset.coe_compl,
    Set.toFinset_card,Set.fintypeCard_eq_ncard]
  omega

def verifyCommonBase {n : ℕ} (r : ℕ) (O : IndependenceOracle n) (A : Finset (Fin n)) : Bool :=
  decide (A.card=r) && queryFinset O false A && queryFinset O true A
lemma verifyCommonBase_correct {n r : ℕ} (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (hO : ExactOracles M₁ M₂ O)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) (A : Finset (Fin n)) :
    verifyCommonBase r O A = true ↔ M₁.IsBase (A:Set (Fin n)) ∧ M₂.IsBase (A:Set (Fin n)) := by
  simp only [verifyCommonBase,Bool.and_eq_true,decide_eq_true_eq,
    queryFinset_exact M₁ M₂ O hO,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨⟨hc,h₁⟩,h₂⟩
    have he : (A:Set (Fin n)).encard=(r:ℕ∞) := by simp [hc]
    constructor
    · apply h₁.isBase_of_eRk_ge A.finite_toSet
      rw [h₁.eRk_eq_encard,he,hr₁]
    · apply h₂.isBase_of_eRk_ge A.finite_toSet
      rw [h₂.eRk_eq_encard,he,hr₂]
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨?_,h₁.indep⟩,h₂.indep⟩
    have h := h₁.encard_eq_eRank
    rw [hr₁] at h
    simpa using h
lemma verified_count_positive {n r : ℕ} (M₁ M₂ : Matroid (Fin n))
    (O : IndependenceOracle n) (hO : ExactOracles M₁ M₂ O)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) (A : Finset (Fin n))
    (hA : verifyCommonBase r O A=true) : 0<commonBaseCount M₁ M₂ := by
  have h := (verifyCommonBase_correct M₁ M₂ O hO hr₁ hr₂ A).mp hA
  have : Nonempty {A : Finset (Fin n) // M₁.IsBase (A:Set (Fin n)) ∧ M₂.IsBase (A:Set (Fin n))} := ⟨⟨A,h⟩⟩
  exact Nat.card_pos

section

open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n) (N L : ℕ)
local notation "GS" => pairedSlots n
noncomputable def oracleDeficiency (S : Set (Fin n ⊕ Fin n)) : ℕ :=
  pairedDeficiencyOracle r O (Sum.inl ⁻¹' S).toFinset (Sum.inr ⁻¹' S).toFinset
noncomputable def oracleAnneal (j : ℕ) (S : Set (Fin n ⊕ Fin n)) : ℚ :=
  (rationalRho n^j)^(oracleDeficiency n r O S)
def rationalHistoryPositive (h : List (PhaseSample n N)) : Prop :=
  ∀ j ≤ h.length,∀ p q,0<rationalStored n N h j p q
lemma rationalHistoryPositive_iff (h : List (PhaseSample n N)) :
    rationalHistoryPositive n N h ↔ HistoryPositive n N h := by
  unfold rationalHistoryPositive HistoryPositive
  constructor <;> intro hh j hj p q
  · have hs := hh j hj p q
    rw [←rationalStored_cast]
    exact_mod_cast hs
  · have hs := hh j hj p q
    rw [←rationalStored_cast] at hs
    exact_mod_cast hs
noncomputable def oracleStepTree (h : List (PhaseSample n N)) (j : ℕ) : ChainIndex GS → DrawTree (ChainIndex GS) :=
  rationalMetropolis GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n)
    (rationalStored n N h j) (oracleAnneal n r O j)
noncomputable def oracleTraceTree (h : List (PhaseSample n N)) (j cap : ℕ) :
    PlainIndex GS → DrawTree (Option (PlainIndex GS)) :=
  fun x => hittingTree (oracleStepTree n hn r O N h j) (plainPredicate GS) (cap+1) x.val
noncomputable def oracleRestartTree (h : List (PhaseSample n N)) (cap : ℕ) : ℕ → DrawTree (Option (PlainIndex GS))
  | 0 =>
    letI := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
    (DrawTree.uniformChoice (PlainIndex GS)).map some
  | j+1 => (oracleRestartTree h cap j).optionBind
      (DrawTree.iterate (oracleTraceTree n hn r O N h (j+1) cap) (20*n^4*(n*(L+1)+2)))
noncomputable def oracleStartTree (h : List (PhaseSample n N)) : DrawTree (Option (ChainIndex GS)) :=
  (oracleRestartTree n hn r O N L h (restartCap n L) h.length).map (Option.map Subtype.val)
noncomputable def oraclePhaseTree (h : List (PhaseSample n N)) : DrawTree (Option (PhaseSample n N)) :=
  if rationalHistoryPositive n N h then
    (oracleStartTree n hn r O N L h).optionBind
      (fun x => (DrawTree.sample (oracleStepTree n hn r O N h h.length) (N-1) x).map some)
  else .leaf none
noncomputable def oracleEstimate (h : List (PhaseSample n N)) : ℚ :=
  (2:ℚ)^n * ∏ j ∈ Finset.range L,
    rationalRatio GS (fun S => rationalRho n^(oracleDeficiency n r O S))
      (historySample (observedSets n N) h j)
noncomputable def oracleGuard (h : List (PhaseSample n N)) (x : PlainIndex GS) : ℚ :=
  if oracleDeficiency n r O x.val.val=0 then oracleEstimate n r O N L h else 0
noncomputable def oracleWitnessTree (h : List (PhaseSample n N)) : DrawTree (Option (PlainIndex GS)) :=
  if rationalHistoryPositive n N h then oracleRestartTree n hn r O N L h (restartCap n L) h.length else .leaf none

noncomputable def oracleAlgorithmTree : DrawTree (Option ℚ) :=
  (DrawTree.history (oraclePhaseTree n hn r O N L) L []).optionBind (fun h =>
    (oracleWitnessTree n hn r O N L h).map (Option.map (oracleGuard n r O N L h)))
variable (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
variable (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
variable (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
include hO hE₁ hE₂ hr₁ hr₂
lemma oracleDeficiency_eq (S : Set (Fin n ⊕ Fin n)) :
    oracleDeficiency n r O S=n-((pairedMatroid M₁ M₂).eRk S).toNat :=
  pairedDeficiencyOracle_correct M₁ M₂ O hO hE₁ hE₂ hr₁ hr₂ S
lemma oracleAnneal_eq (j : ℕ) : oracleAnneal n r O j = rationalAnneal (pairedMatroid M₁ M₂) n j := by
  funext S
  simp only [oracleAnneal,rationalAnneal,oracleDeficiency_eq n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleStepTree_eq (h : List (PhaseSample n N)) (j : ℕ) :
    oracleStepTree n hn r O N h j=actualStepTree n hn (pairedMatroid M₁ M₂) N h j := by
  unfold oracleStepTree actualStepTree
  rw [oracleAnneal_eq n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleTraceTree_eq (h : List (PhaseSample n N)) (j cap : ℕ) :
    oracleTraceTree n hn r O N h j cap=actualTraceTree n hn (pairedMatroid M₁ M₂) N h j cap := by
  unfold oracleTraceTree actualTraceTree
  rw [oracleStepTree_eq n hn r O N M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleRestartTree_eq (h : List (PhaseSample n N)) (cap j : ℕ) :
    oracleRestartTree n hn r O N L h cap j = actualRestartTree n hn (pairedMatroid M₁ M₂) N L h cap j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [oracleRestartTree,actualRestartTree,ih,
      oracleTraceTree_eq n hn r O N M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleStartTree_eq (h : List (PhaseSample n N)) :
    oracleStartTree n hn r O N L h=actualStartTree n hn (pairedMatroid M₁ M₂) N L h := by
  unfold oracleStartTree actualStartTree
  rw [oracleRestartTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oraclePhaseTree_eq : oraclePhaseTree n hn r O N L=actualPhaseTree n hn (pairedMatroid M₁ M₂) N L := by
  funext h
  simp only [oraclePhaseTree,actualPhaseTree,rationalHistoryPositive_iff,
    oracleStartTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂,
    oracleStepTree_eq n hn r O N M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleEstimate_eq (h : List (PhaseSample n N)) :
    oracleEstimate n r O N L h=rationalEstimate n M₁ M₂ N L h := by
  simp only [oracleEstimate,rationalEstimate,
    oracleDeficiency_eq n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma oracleGuard_eq (h : List (PhaseSample n N)) :
    oracleGuard n r O N L h=rationalGuard n M₁ M₂ N L h := by
  funext x
  simp only [oracleGuard,rationalGuard,Witnessed,
    oracleDeficiency_eq n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂,
    oracleEstimate_eq n r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
  split_ifs <;> simp_all
lemma oracleWitnessTree_eq (h : List (PhaseSample n N)) :
    oracleWitnessTree n hn r O N L h=rationalWitnessTree n hn M₁ M₂ N L h := by
  simp only [oracleWitnessTree,rationalWitnessTree,rationalHistoryPositive_iff,
    oracleRestartTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
theorem oracleAlgorithmTree_eq : oracleAlgorithmTree n hn r O N L=rationalAlgorithmTree n hn M₁ M₂ N L := by
  simp only [oracleAlgorithmTree,rationalAlgorithmTree,
    oraclePhaseTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂,
    oracleWitnessTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂,
    oracleGuard_eq n r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]

end

section
open scoped BigOperators Classical
lemma RatBound.add {q r : ℚ} {B D : ℕ} (hq : RatBound q B) (hr : RatBound r D) :
    RatBound (q+r) (2*B*D) := by
  obtain ⟨a,b,ha,hb,hb0,rfl⟩ := hq
  obtain ⟨c,d,hc,hd,hd0,rfl⟩ := hr
  refine ⟨a*d+c*b,b*d,?_,?_,Nat.mul_pos hb0 hd0,?_⟩
  · nlinarith [Nat.mul_le_mul ha hd,Nat.mul_le_mul hc hb]
  · nlinarith [Nat.mul_le_mul hb hd]
  · push_cast
    have hbq : (b:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hb0
    have hdq : (d:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hd0
    field_simp
lemma RatBound.bits {q : ℚ} {H : ℕ} (hq : RatBound q (2^H)) :
    q.num.natAbs.bits.length ≤ H+1 ∧ q.den.bits.length ≤ H+1 := by
  constructor
  · rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size hq.num_le).trans_eq (Nat.size_pow (n := H))
  · rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_size hq.den_le).trans_eq (Nat.size_pow (n := H))
lemma RatBound.binary_add {q r : ℚ} {H J : ℕ} (hq : RatBound q (2^H)) (hr : RatBound r (2^J)) :
    RatBound (q+r) (2^(H+J+1)) := by
  convert hq.add hr using 1
  simp only [pow_add,pow_one]
  ring
lemma RatBound.binary_mul {q r : ℚ} {H J : ℕ} (hq : RatBound q (2^H)) (hr : RatBound r (2^J)) :
    RatBound (q*r) (2^(H+J)) := by simpa only [pow_add] using hq.mul hr
lemma RatBound.binary_div {q r : ℚ} {H J : ℕ} (hq : RatBound q (2^H)) (hr : RatBound r (2^J)) :
    RatBound (q/r) (2^(H+J)) := by simpa only [pow_add] using hq.div hr
lemma RatBound.binary_list_sum {X : Type*} (f : X → ℚ) (l : List X) (H : ℕ)
    (h : ∀ x∈l,RatBound (f x) (2^H)) :
    RatBound ((l.map f).sum) (2^((H+1)*l.length)) := by
  induction l with
  | nil => simpa using RatBound.zero 1 (by decide)
  | cons x l ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one,
      show H + (H+1)*l.length+1=(H+1)*l.length+(H+1) by omega] using hx.binary_add ht
lemma RatBound.binary_prod {X : Type*} (s : Finset X) (f : X → ℚ) (H : ℕ)
    (h : ∀ x∈s,RatBound (f x) (2^H)) : RatBound (∏ x∈s,f x) (2^(H*s.card)) := by
  induction s using Finset.induction_on with
  | empty => simpa using RatBound.one 1 (by decide)
  | @insert x s hx ih =>
    have hh := (h x (by simp)).binary_mul (ih (fun y hy => h y (by simp [hy])))
    simpa only [Finset.prod_insert hx,Finset.card_insert_of_notMem hx,Nat.mul_add,Nat.mul_one,
      add_comm H (H*s.card)] using hh
lemma rationalEmpirical_binary_bound {Γ : Type*} (f : Set Γ → ℚ) (l : List (Set Γ)) (N H : ℕ)
    (hlen : l.length≤N) (hf : ∀ S∈l,RatBound (f S) (2^H)) :
    RatBound (rationalEmpirical f l) (2^((H+2)*N)) := by
  have hs := RatBound.binary_list_sum f l H hf
  have hnat : RatBound (l.length:ℚ) (2^N) := RatBound.nat _ _
    (hlen.trans (Nat.le_of_lt (Nat.lt_two_pow_self))) (by positivity)
  apply (hs.binary_div hnat).mono
  apply Nat.pow_le_pow_right (by decide : 0<2)
  nlinarith
lemma rho_observable_binary (n : ℕ) (hn : 0<n) (d : ℕ) (hd : d≤n) :
    RatBound (rationalRho n^d) (2^(2*n*n)) := by
  have hr := rationalRho_bound n hn
  have hh : RatBound (rationalRho n) (2^(2*n)) := hr.mono (Nat.le_of_lt Nat.lt_two_pow_self)
  have hp := hh.pow d
  rw [←pow_mul] at hp
  apply hp.mono
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact Nat.mul_le_mul_left _ hd
lemma rationalRatio_binary_bound {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (gs : List (Γ × Γ)) (f : Set Γ → ℚ) (l : List (Set Γ)) (N H : ℕ)
    (hlen : l.length≤N) (hf : ∀ S,RatBound (f S) (2^H)) :
    RatBound (rationalRatio gs f l) (2^((H+5)*N)) := by
  have hf' : ∀ S∈l,RatBound (rationalPlain gs f S) (2^H) := by
    intro S hS; unfold rationalPlain; split_ifs
    · exact hf S
    · exact RatBound.zero _ (by positivity)
  have hi : ∀ S∈l,RatBound (rationalPlain gs (fun _ => 1) S) (2^0) := by
    intro S hS; unfold rationalPlain; split_ifs
    · exact RatBound.one 1 (by decide)
    · exact RatBound.zero 1 (by decide)
  have hh := (rationalEmpirical_binary_bound _ l N H hlen hf').binary_div
    (rationalEmpirical_binary_bound _ l N 0 hlen hi)
  unfold rationalRatio
  apply hh.mono
  apply Nat.pow_le_pow_right (by decide : 0<2)
  nlinarith
variable (n : ℕ) (hn : 0<n) (M₁ M₂ : Matroid (Fin n)) (N L : ℕ) (hN : 0<N)
include hN in
lemma historySample_length_le (h : List (PhaseSample n N)) (j : ℕ) :
    (historySample (observedSets n N) h j).length≤N := by
  unfold historySample
  generalize hget : h[j]?=x
  cases x with
  | none => simp
  | some x => simpa only [Option.map_some,Option.getD_some] using (observedSets_length n N hN x).le

def outputWordBound (n N L : ℕ) : ℕ := n+(2*n*n+5)*N*L
include hn hN in
lemma rationalEstimate_binary_bound (h : List (PhaseSample n N)) :
    RatBound (rationalEstimate n M₁ M₂ N L h) (2^(outputWordBound n N L)) := by
  have hp : RatBound ((2:ℚ)^n) (2^n) := by exact_mod_cast (RatBound.nat (2^n) (2^n) le_rfl (by positivity))
  have hh := RatBound.binary_prod (Finset.range L)
    (fun j => rationalRatio (pairedSlots n)
      (fun S => rationalRho n^(n-((pairedMatroid M₁ M₂).eRk S).toNat))
      (historySample (observedSets n N) h j)) ((2*n*n+5)*N) (by
        intro j hj
        exact rationalRatio_binary_bound _ _ _ N (2*n*n) (historySample_length_le n N hN h j)
          (fun S => rho_observable_binary n hn _ (Nat.sub_le n _)))
  simpa only [rationalEstimate,Finset.card_range,outputWordBound] using hp.binary_mul hh
include hn hN in
lemma rationalGuard_binary_bound (h : List (PhaseSample n N)) (x : PlainIndex (pairedSlots n)) :
    RatBound (rationalGuard n M₁ M₂ N L h x) (2^(outputWordBound n N L)) := by
  unfold rationalGuard
  split_ifs
  · exact rationalEstimate_binary_bound n hn M₁ M₂ N L hN h
  · exact RatBound.zero _ (by positivity)

end

def bitResourceParameter (n : ℕ) (ε δ : ℚ) : ℕ :=
  1+n+ε.den.bits.length+δ.den.bits.length+⌈ε⁻¹⌉₊
def fairBitCount (n : ℕ) (ε δ : ℚ) : ℕ :=
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  repetitionCount δ * drawWordBound n N L * (algorithmDrawBound n N L+6) * algorithmDrawBound n N L
lemma polynomial_recipe_bounds (n e f E T : ℕ) (hT : 0<T)
    (hn : n≤T) (he : e≤T) (hf : f≤T) (hE : E≤T) :
    let L := 2*n*(n+(e+5))
    let N := 10^14*(L+1)^3*n^14*E^2+1
    L≤14*T^2 ∧ N≤10^18*T^22 ∧
    drawWordBound n N L≤10^20*T^24 ∧
    algorithmDrawBound n N L≤10^21*T^24 ∧
    64*(f+1)≤128*T := by
  dsimp only
  let L := 2*n*(n+(e+5))
  let N := 10^14*(L+1)^3*n^14*E^2+1
  have hp (i j : ℕ) (hij : i≤j) : T^i≤T^j := Nat.pow_le_pow_right hT hij
  have hone (j : ℕ) : 1≤T^j := Nat.one_le_pow _ _ hT
  have he' : e+5≤6*T := by omega
  have hL : L≤14*T^2 := by
    dsimp [L]
    calc
      _ ≤ 2*T*(T+6*T) := by gcongr
      _ = _ := by ring
  have hL1 : L+1≤15*T^2 := by have hh := hone 2; omega
  have hN : N≤10^18*T^22 := by
    dsimp [N]
    calc
      _ ≤ 10^14*(15*T^2)^3*T^14*T^2+1 := by gcongr ; norm_num
      _ ≤ _ := by have hh := hone 22; nlinarith
  have htau : 20*n^4*(n*(L+1)+2)≤340*T^7 := by
    calc
      _ ≤ 20*T^4*(T*(15*T^2)+2) := by gcongr
      _ ≤ _ := by have hh := hp 4 7 (by omega); nlinarith
  have hcap : restartCap n L≤10^9*T^13 := by
    unfold restartCap
    calc
      _ ≤ 2000*(15*T^2)^2*T^2*(340*T^7) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (T^13)]
  have hcap1 : restartCap n L+1≤2*10^9*T^13 := by have hh := hone 13; omega
  have hB : phaseDrawBound n N L≤10^19*T^22 := by
    unfold phaseDrawBound
    calc
      _ ≤ 1+3*(14*T^2)*(2*10^9*T^13)*(340*T^7)+3*(10^18*T^22) := by gcongr
      _ ≤ _ := by have hh := hone 22; nlinarith
  have hM : algorithmDrawBound n N L≤10^21*T^24 := by
    unfold algorithmDrawBound
    calc
      _ ≤ (10^19*T^22)*(15*T^2) := by gcongr
      _ ≤ _ := by nlinarith [Nat.zero_le (T^24)]
  have hH : drawWordBound n N L≤10^20*T^24 := by
    unfold drawWordBound
    calc
      _ ≤ 2*(2+(10^18*T^22)*(14*T^2)+(2*T)*(T*(14*T^2)))+T^2+T+4 := by gcongr
      _ ≤ _ := by
        have h1 := hone 24
        have h2 := hp 2 24 (by omega)
        have h4 := hp 4 24 (by omega)
        have h3 := hp 1 24 (by omega)
        simp only [pow_one] at h3
        nlinarith
  exact ⟨hL,hN,hH,hM,by omega⟩

theorem fairBitCount_polynomial (n : ℕ) (ε δ : ℚ) :
    fairBitCount n ε δ≤10^66*(bitResourceParameter n ε δ)^73 := by
  let T := bitResourceParameter n ε δ
  have hT : 0<T := by dsimp [T,bitResourceParameter]; omega
  have hn : n≤T := by dsimp [T,bitResourceParameter]; omega
  have he : ε.den.bits.length≤T := by dsimp [T,bitResourceParameter]; omega
  have hf : δ.den.bits.length≤T := by dsimp [T,bitResourceParameter]; omega
  have hE : ⌈ε⁻¹⌉₊≤T := by dsimp [T,bitResourceParameter]; omega
  have hh := polynomial_recipe_bounds n ε.den.bits.length δ.den.bits.length ⌈ε⁻¹⌉₊ T hT hn he hf hE
  dsimp only at hh
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  have hH : drawWordBound n N L≤10^20*T^24 := hh.2.2.1
  have hM : algorithmDrawBound n N L≤10^21*T^24 := hh.2.2.2.1
  have hR : repetitionCount δ≤128*T := hh.2.2.2.2
  have hD : algorithmDrawBound n N L+6≤10^22*T^24 := by
    have hone : 1≤T^24 := Nat.one_le_pow _ _ hT
    omega
  change repetitionCount δ*drawWordBound n N L*(algorithmDrawBound n N L+6)*algorithmDrawBound n N L≤10^66*T^73
  calc
    _ ≤ (128*T)*(10^20*T^24)*(10^22*T^24)*(10^21*T^24) := by gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (T^73)]

open scoped BigOperators Classical
noncomputable def oracleFairOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (bits : FairBank n N L) : ℚ :=
  ((DrawTree.run (drawWordBound n N L) (algorithmDrawBound n N L+6) (algorithmDrawBound n N L)
    (oracleAlgorithmTree n hn r O N L) bits).join).getD 0
lemma oracleFairOutput_eq (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) :
    oracleFairOutput n hn r O N L=fairOutput n hn M₁ M₂ N L := by
  funext bits
  unfold oracleFairOutput fairOutput
  rw [oracleAlgorithmTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
noncomputable def oracleAmplifiedOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) : ℚ :=
  rationalMedian (List.ofFn (fun i => oracleFairOutput n hn r O N L (bits i)))
noncomputable def oracleBoundedOutput (n r : ℕ) (O : IndependenceOracle n)
    (ε δ : ℚ) (bits : FPRASBank n ε δ) : ℚ :=
  if hn : 0<n then
    oracleAmplifiedOutput n hn r O (sampleCount n (annealLength n (accuracyExponent ε)) ε)
      (annealLength n (accuracyExponent ε)) δ bits
  else 1
lemma oracleBoundedOutput_eq (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞)) (ε δ : ℚ) :
    oracleBoundedOutput n r O ε δ=boundedFPRASOutput n hn M₁ M₂ ε δ := by
  funext bits
  simp only [oracleBoundedOutput,dif_pos hn,oracleAmplifiedOutput,boundedFPRASOutput,amplifiedOutput,
    oracleFairOutput_eq n hn r O _ _ M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
lemma commonBaseCount_empty (M₁ M₂ : Matroid (Fin 0)) : commonBaseCount M₁ M₂=1 := by
  have base (M : Matroid (Fin 0)) : M.IsBase ∅ := by
    obtain ⟨B,hB⟩ := M.exists_isBase
    have he : B=∅ := Set.eq_empty_of_isEmpty B
    simpa only [he] using hB
  let : Nonempty {A : Finset (Fin 0) // M₁.IsBase (A:Set (Fin 0)) ∧ M₂.IsBase (A:Set (Fin 0))} :=
    ⟨⟨∅,by simpa using And.intro (base M₁) (base M₂)⟩⟩
  unfold commonBaseCount
  exact Nat.card_unique

theorem oracle_bounded_fair_experiment (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ) :
    (∀ bits : FPRASBank n ε δ,0≤oracleBoundedOutput n r O ε δ bits ∧
      (commonBaseCount M₁ M₂=0 → oracleBoundedOutput n r O ε δ bits=0)) ∧
    1-(δ:ℝ)≤uniformAverage (fun bits : FPRASBank n ε δ =>
      if relativeAccuracy ε (commonBaseCount M₁ M₂) (oracleBoundedOutput n r O ε δ bits) then (1:ℝ) else 0) := by
  by_cases hn : 0<n
  · simpa only [oracleBoundedOutput_eq n hn r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂] using
      bounded_fair_experiment n hn M₁ M₂ hE₁ hE₂ (hr₁.trans hr₂.symm) ε δ hε0 hε1 hδ
  · have hn0 : n=0 := by omega
    subst n
    have ho : ∀ bits : FPRASBank 0 ε δ,oracleBoundedOutput 0 r O ε δ bits=1 := by intro bits; simp [oracleBoundedOutput]
    constructor
    · intro bits
      rw [ho bits,commonBaseCount_empty]
      norm_num
    · have hac : 1-ε≤(1:ℚ) ∧ (1:ℚ)≤1+ε := by constructor <;> linarith
      simpa only [ho,commonBaseCount_empty,relativeAccuracy,Nat.cast_one,mul_one,if_pos hac,
        uniformAverage_const] using (sub_le_self (1:ℝ) (by exact_mod_cast hδ.le : (0:ℝ)≤δ))

open scoped BigOperators Classical

noncomputable def wordPlainEquiv (n : ℕ) : BitWord n ≃ PlainIndex (pairedSlots n) where
  toFun b := ⟨⟨transversal {i | b i=true},Or.inl (transversal_plain n _)⟩,transversal_plain n _⟩
  invFun S := fun i => decide (Sum.inl i∈S.val.val)
  left_inv b := by
    funext i
    change decide (Sum.inl i∈transversal {i | b i=true})=b i
    change decide (i∈Sum.inl ⁻¹' transversal {i | b i=true})=b i
    rw [preimage_inl_transversal]
    cases h : b i <;> simp [h]
  right_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    change transversal {i | decide (Sum.inl i∈S.val.val)=true}=S.val.val
    have he : {i | decide (Sum.inl i∈S.val.val)=true}=Sum.inl ⁻¹' S.val.val := by
      ext i
      simp
    rw [he]
    exact (plain_eq_transversal n S.val.val S.property).symm

noncomputable def sortedMemberEquiv {Γ : Type*} [Fintype Γ] [LinearOrder Γ] (S : Set Γ) :
    Fin (Fintype.card S) ≃ S := by
  let c : ↥S.toFinset ≃ S :=
    { toFun := fun a => ⟨a.val,Set.mem_toFinset.mp a.property⟩
      invFun := fun a => ⟨a.val,Set.mem_toFinset.mpr a.property⟩
      left_inv := by intro a; rfl
      right_inv := by intro a; rfl }
  let e := (S.toFinset.orderIsoOfFin rfl).toEquiv.trans c
  have he : Fintype.card S=S.toFinset.card := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  exact (finCongr he).trans e
noncomputable def canonicalPlainEnumeration (n : ℕ) :
    Fin (Fintype.card (PlainIndex (pairedSlots n))) ≃ PlainIndex (pairedSlots n) :=
  (finCongr (plainIndex_card n)).trans ((wordEquiv n).symm.trans (wordPlainEquiv n))
noncomputable def canonicalExchangeEnumeration (n : ℕ) (S : Set (Fin n ⊕ Fin n)) :
    Fin (Fintype.card (ExchangeChoice S)) ≃ ExchangeChoice S := by
  letI : LinearOrder (Fin n ⊕ Fin n) := LinearOrder.lift' (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n+n)) (Equiv.injective _)
  let e := finProdFinEquiv.symm.trans ((sortedMemberEquiv S).prodCongr (sortedMemberEquiv Sᶜ))
  have he : Fintype.card (ExchangeChoice S)=_ := (Fintype.card_congr e).symm
  exact (finCongr (by simpa only [Fintype.card_fin] using he)).trans e

section
namespace DrawTree
open scoped BigOperators Classical
variable {A B : Type*}

inductive Reindexed : DrawTree A → DrawTree A → Prop
  | leaf (a : A) : Reindexed (.leaf a) (.leaf a)
  | draw (v : ℕ) (k l : Fin (v+1) → DrawTree A) (e : Fin (v+1) ≃ Fin (v+1))
      (h : ∀ i,Reindexed (k i) (l (e i))) : Reindexed (.draw v k) (.draw v l)
lemma Reindexed.refl (t : DrawTree A) : Reindexed t t := by
  induction t with
  | leaf a => exact .leaf a
  | draw v k ih => exact .draw v k k (Equiv.refl _) ih
lemma Reindexed.symm {t u : DrawTree A} (h : Reindexed t u) : Reindexed u t := by
  induction h with
  | leaf a => exact .leaf a
  | draw v k l e h ih =>
    apply Reindexed.draw v l k e.symm
    intro i
    simpa using ih (e.symm i)
lemma Reindexed.bind {t u : DrawTree A} {k l : A → DrawTree B}
    (ht : Reindexed t u) (hk : ∀ a,Reindexed (k a) (l a)) :
    Reindexed (t.bind k) (u.bind l) := by
  induction ht with
  | leaf a => exact hk a
  | draw v a b e h ih => exact .draw v _ _ e ih
lemma Reindexed.map {t u : DrawTree A} (h : Reindexed t u) (f : A → B) :
    Reindexed (t.map f) (u.map f) := h.bind (fun a => .leaf (f a))
lemma Reindexed.expectation {t u : DrawTree A} (h : Reindexed t u) (φ : A → ℝ) :
    t.expectation φ=u.expectation φ := by
  induction h with
  | leaf a => rfl
  | draw v k l e h ih =>
    change uniformAverage (fun i => (k i).expectation φ)=uniformAverage (fun i => (l i).expectation φ)
    simp_rw [ih]
    exact uniformAverage_equiv e (fun i => (l i).expectation φ)
noncomputable def uniformVia (A : Type*) [Fintype A] [Nonempty A]
    (e : Fin (Fintype.card A) ≃ A) : DrawTree A :=
  let h : Fintype.card A-1+1=Fintype.card A := by have hh := Fintype.card_pos (α := A); omega
  .draw (Fintype.card A-1) (fun i => .leaf (e (Fin.cast h i)))
lemma uniformVia_reindexed (A : Type*) [Fintype A] [Nonempty A]
    (e : Fin (Fintype.card A) ≃ A) : Reindexed (uniformVia A e) (uniformChoice A) := by
  let h : Fintype.card A-1+1=Fintype.card A := by have hh := Fintype.card_pos (α := A); omega
  let c := finCongr h
  let p := c.trans (e.trans ((Fintype.equivFin A).trans c.symm))
  apply Reindexed.draw _ _ _ p
  intro i
  have he : (Fintype.equivFin A).symm (Fin.cast h (p i))=e (Fin.cast h i) := by simp [p,c]
  simpa only [he] using Reindexed.leaf (e (Fin.cast h i))
lemma Reindexed.fits {t u : DrawTree A} (h : Reindexed t u) (H M : ℕ)
    (ht : Fits H M t) : Fits H M u := by
  induction h generalizing M with
  | leaf a => trivial
  | draw v k l e h ih =>
    cases M with
    | zero => exact False.elim ht
    | succ M =>
      refine ⟨ht.1,fun i => ?_⟩
      simpa using ih (e.symm i) M (ht.2 (e.symm i))
lemma Reindexed.all {t u : DrawTree A} (h : Reindexed t u) (P : A → Prop)
    (ht : All P t) : All P u := by
  induction h with
  | leaf a => exact ht
  | draw v k l e h ih =>
    intro i
    simpa using ih (e.symm i) (ht (e.symm i))
lemma Reindexed.run_expectation {t u : DrawTree A} (h : Reindexed t u) (H D M : ℕ)
    (ht : Fits H M t) (φ : A → ℝ) :
    uniformAverage (fun bits => optionValue φ (run H D M t bits))=
      uniformAverage (fun bits => optionValue φ (run H D M u bits)) := by
  induction h generalizing M with
  | leaf a => rfl
  | draw v k l e h ih =>
    cases M with
    | zero => exact False.elim ht
    | succ M =>
      rw [run_draw_average H D M v k ht.1 φ,run_draw_average H D M v l ht.1 φ]
      congr 1
      have he : ∀ i,uniformAverage (fun bits => optionValue φ (run H D M (k i) bits))=
          uniformAverage (fun bits => optionValue φ (run H D M (l (e i)) bits)) :=
        fun i => ih i M (ht.2 i)
      simp_rw [he]
      exact uniformAverage_equiv e (fun i => uniformAverage (fun bits => optionValue φ (run H D M (l i) bits)))
lemma Reindexed.run_observable {t u : DrawTree A} (h : Reindexed t u) (H D M : ℕ)
    (ht : Fits H M t) (φ : Option A → ℝ) :
    uniformAverage (fun bits => φ (run H D M t bits))=
      uniformAverage (fun bits => φ (run H D M u bits)) := by
  have hf : ∀ x : Option A,φ x=optionValue (fun a => φ (some a)-φ none) x+φ none := by
    intro x; cases x <;> simp [optionValue]
  have he (v : DrawTree A) :
      (fun bits => φ (run H D M v bits))=
        (fun bits => optionValue (fun a => φ (some a)-φ none) (run H D M v bits)+φ none) :=
    funext (fun bits => hf _)
  rw [he t,he u,uniformAverage_add,uniformAverage_add,h.run_expectation H D M ht]
lemma Reindexed.optionBind {t u : DrawTree (Option A)} {k l : A → DrawTree (Option B)}
    (ht : Reindexed t u) (hk : ∀ a,Reindexed (k a) (l a)) :
    Reindexed (t.optionBind k) (u.optionBind l) := by
  apply ht.bind
  intro a; cases a with
  | none => exact .leaf none
  | some a => exact hk a
lemma Reindexed.iterate {t u : A → DrawTree (Option A)} (h : ∀ a,Reindexed (t a) (u a))
    (k : ℕ) (a : A) : Reindexed (iterate t k a) (iterate u k a) := by
  induction k with
  | zero => exact .leaf (some a)
  | succ k ih => exact ih.optionBind h
lemma Reindexed.sample [Fintype A] {t u : A → DrawTree A} (h : ∀ a,Reindexed (t a) (u a))
    (k : ℕ) (a : A) : Reindexed (sample t k a) (sample u k a) := by
  induction k generalizing a with
  | zero => exact .leaf a
  | succ k ih => exact (h a).bind (fun x => (ih x).map (fun v => (a,v)))
lemma Reindexed.history {K L : List A → DrawTree (Option A)}
    (h : ∀ a,Reindexed (K a) (L a)) (k : ℕ) (a : List A) :
    Reindexed (history K k a) (history L k a) := by
  induction k generalizing a with
  | zero => exact .leaf (some a)
  | succ k ih => exact (h a).optionBind (fun x => ih (a++[x]))
end DrawTree
lemma hittingTree_reindexed {X : Type*} [Fintype X] {t u : X → DrawTree X}
    (h : ∀ x,DrawTree.Reindexed (t x) (u x)) (A : X → Prop) (k : ℕ) (x : X) :
    DrawTree.Reindexed (hittingTree t A k x) (hittingTree u A k x) := by
  classical
  induction k generalizing x with
  | zero => exact .leaf none
  | succ k ih =>
    apply (h x).bind
    intro y
    by_cases hy : A y
    · simp only [dif_pos hy]; exact .leaf _
    · simp only [dif_neg hy]; exact ih y

open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n) (N L : ℕ)
local notation "GS" => pairedSlots n
noncomputable def canonicalMetropolis (w : ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) →
    ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℚ) (f : Set (Fin n ⊕ Fin n) → ℚ)
    (S : ChainIndex GS) : DrawTree (ChainIndex GS) :=
  letI : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  (DrawTree.bernoulli (1/2)).bind (fun lazy => if lazy then .leaf S else
    (DrawTree.uniformVia (ExchangeChoice S.val) (canonicalExchangeEnumeration n S.val)).bind
      (rationalExchange GS w f S))
lemma canonicalMetropolis_reindexed (w : ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) →
    ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℚ) (f : Set (Fin n ⊕ Fin n) → ℚ)
    (S : ChainIndex GS) : DrawTree.Reindexed (canonicalMetropolis n hn w f S)
      (rationalMetropolis GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n) w f S) := by
  let : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  apply (DrawTree.Reindexed.refl (DrawTree.bernoulli (1/2))).bind
  intro lazy
  cases lazy with
  | true => exact .leaf S
  | false =>
    apply (DrawTree.uniformVia_reindexed _ (canonicalExchangeEnumeration n S.val)).bind
    intro a; exact .refl _
noncomputable def canonicalStepTree (h : List (PhaseSample n N)) (j : ℕ) : ChainIndex GS → DrawTree (ChainIndex GS) :=
  canonicalMetropolis n hn (rationalStored n N h j) (oracleAnneal n r O j)
noncomputable def canonicalTraceTree (h : List (PhaseSample n N)) (j cap : ℕ) :
    PlainIndex GS → DrawTree (Option (PlainIndex GS)) :=
  fun x => hittingTree (canonicalStepTree n hn r O N h j) (plainPredicate GS) (cap+1) x.val
noncomputable def canonicalRestartTree (h : List (PhaseSample n N)) (cap : ℕ) : ℕ → DrawTree (Option (PlainIndex GS))
  | 0 =>
    letI := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
    (DrawTree.uniformVia (PlainIndex GS) (canonicalPlainEnumeration n)).map some
  | j+1 => (canonicalRestartTree h cap j).optionBind
      (DrawTree.iterate (canonicalTraceTree n hn r O N h (j+1) cap) (20*n^4*(n*(L+1)+2)))
noncomputable def canonicalStartTree (h : List (PhaseSample n N)) : DrawTree (Option (ChainIndex GS)) :=
  (canonicalRestartTree n hn r O N L h (restartCap n L) h.length).map (Option.map Subtype.val)
noncomputable def canonicalPhaseTree (h : List (PhaseSample n N)) : DrawTree (Option (PhaseSample n N)) :=
  if rationalHistoryPositive n N h then
    (canonicalStartTree n hn r O N L h).optionBind
      (fun x => (DrawTree.sample (canonicalStepTree n hn r O N h h.length) (N-1) x).map some)
  else .leaf none
noncomputable def canonicalWitnessTree (h : List (PhaseSample n N)) : DrawTree (Option (PlainIndex GS)) :=
  if rationalHistoryPositive n N h then canonicalRestartTree n hn r O N L h (restartCap n L) h.length else .leaf none
noncomputable def canonicalAlgorithmTree : DrawTree (Option ℚ) :=
  (DrawTree.history (canonicalPhaseTree n hn r O N L) L []).optionBind (fun h =>
    (canonicalWitnessTree n hn r O N L h).map (Option.map (oracleGuard n r O N L h)))
lemma canonicalStepTree_reindexed (h : List (PhaseSample n N)) (j : ℕ) (S : ChainIndex GS) :
    DrawTree.Reindexed (canonicalStepTree n hn r O N h j S) (oracleStepTree n hn r O N h j S) :=
  canonicalMetropolis_reindexed n hn _ _ S
lemma canonicalTraceTree_reindexed (h : List (PhaseSample n N)) (j cap : ℕ) (S : PlainIndex GS) :
    DrawTree.Reindexed (canonicalTraceTree n hn r O N h j cap S) (oracleTraceTree n hn r O N h j cap S) :=
  hittingTree_reindexed (canonicalStepTree_reindexed n hn r O N h j) _ _ _
lemma canonicalRestartTree_reindexed (h : List (PhaseSample n N)) (cap j : ℕ) :
    DrawTree.Reindexed (canonicalRestartTree n hn r O N L h cap j) (oracleRestartTree n hn r O N L h cap j) := by
  let := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
  induction j with
  | zero => exact (DrawTree.uniformVia_reindexed _ (canonicalPlainEnumeration n)).map some
  | succ j ih => exact ih.optionBind (fun S => DrawTree.Reindexed.iterate (canonicalTraceTree_reindexed n hn r O N h (j+1) cap) _ S)
lemma canonicalStartTree_reindexed (h : List (PhaseSample n N)) :
    DrawTree.Reindexed (canonicalStartTree n hn r O N L h) (oracleStartTree n hn r O N L h) :=
  (canonicalRestartTree_reindexed n hn r O N L h _ _).map _
lemma canonicalPhaseTree_reindexed (h : List (PhaseSample n N)) :
    DrawTree.Reindexed (canonicalPhaseTree n hn r O N L h) (oraclePhaseTree n hn r O N L h) := by
  unfold canonicalPhaseTree oraclePhaseTree
  split_ifs
  · exact (canonicalStartTree_reindexed n hn r O N L h).optionBind (fun S =>
      (DrawTree.Reindexed.sample (canonicalStepTree_reindexed n hn r O N h h.length) _ S).map some)
  · exact .leaf none
lemma canonicalWitnessTree_reindexed (h : List (PhaseSample n N)) :
    DrawTree.Reindexed (canonicalWitnessTree n hn r O N L h) (oracleWitnessTree n hn r O N L h) := by
  unfold canonicalWitnessTree oracleWitnessTree
  split_ifs
  · exact canonicalRestartTree_reindexed n hn r O N L h _ _
  · exact .leaf none
lemma canonicalAlgorithmTree_reindexed :
    DrawTree.Reindexed (canonicalAlgorithmTree n hn r O N L) (oracleAlgorithmTree n hn r O N L) :=
  (DrawTree.Reindexed.history (canonicalPhaseTree_reindexed n hn r O N L) L []).optionBind
    (fun h => (canonicalWitnessTree_reindexed n hn r O N L h).map _)

end

section CanonicalFair
open scoped BigOperators Classical
lemma uniformAverage_independent_eq {X Y Z : Type*} [Fintype X] [Fintype Y]
    (f : X → Z) (g : Y → Z)
    (h : ∀ φ : Z → ℝ,uniformAverage (fun x => φ (f x))=uniformAverage (fun y => φ (g y)))
    (k : ℕ) (F : (Fin k → Z) → ℝ) :
    uniformAverage (fun xs : Fin k → X => F (fun i => f (xs i)))=
      uniformAverage (fun ys : Fin k → Y => F (fun i => g (ys i))) := by
  induction k with
  | zero =>
    have hf : ∀ xs : Fin 0 → X,(fun i => f (xs i))=(fun i : Fin 0 => Fin.elim0 i) := by
      intro xs; funext i; exact Fin.elim0 i
    have hg : ∀ ys : Fin 0 → Y,(fun i => g (ys i))=(fun i : Fin 0 => Fin.elim0 i) := by
      intro ys; funext i; exact Fin.elim0 i
    simp_rw [hf,hg,uniformAverage_const]
  | succ k ih =>
    have hf (x : X) (xs : Fin k → X) :
        (fun i : Fin (k+1) => f ((Fin.cons x xs : Fin (k+1) → X) i))=Fin.cons (f x) (fun i => f (xs i)) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hg (y : Y) (ys : Fin k → Y) :
        (fun i : Fin (k+1) => g ((Fin.cons y ys : Fin (k+1) → Y) i))=Fin.cons (g y) (fun i => g (ys i)) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [uniformAverage_fin_succ,uniformAverage_fin_succ]
    simp_rw [hf,hg]
    have hi (x : X) := ih (fun zs => F (Fin.cons (f x) zs))
    simp_rw [hi]
    exact h (fun z => uniformAverage (fun ys : Fin k → Y => F (Fin.cons z (fun i => g (ys i)))))
noncomputable def canonicalFairOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (bits : FairBank n N L) : ℚ :=
  ((DrawTree.run (drawWordBound n N L) (algorithmDrawBound n N L+6) (algorithmDrawBound n N L)
    (canonicalAlgorithmTree n hn r O N L) bits).join).getD 0
noncomputable def canonicalAmplifiedOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) : ℚ :=
  rationalMedian (List.ofFn (fun i => canonicalFairOutput n hn r O N L (bits i)))
noncomputable def canonicalBoundedOutput (n r : ℕ) (O : IndependenceOracle n)
    (ε δ : ℚ) (bits : FPRASBank n ε δ) : ℚ :=
  if hn : 0<n then
    canonicalAmplifiedOutput n hn r O (sampleCount n (annealLength n (accuracyExponent ε)) ε)
      (annealLength n (accuracyExponent ε)) δ bits
  else 1
variable (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n) (N L : ℕ)
variable (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
variable (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
variable (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalAlgorithmTree_to_rational :
    DrawTree.Reindexed (canonicalAlgorithmTree n hn r O N L) (rationalAlgorithmTree n hn M₁ M₂ N L) := by
  rw [←oracleAlgorithmTree_eq n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂]
  exact canonicalAlgorithmTree_reindexed n hn r O N L
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalAlgorithmTree_fits (hN : 0<N) :
    DrawTree.Fits (drawWordBound n N L) (algorithmDrawBound n N L) (canonicalAlgorithmTree n hn r O N L) :=
  (canonicalAlgorithmTree_to_rational n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂).symm.fits _ _
    (rationalAlgorithmTree_fits n hn M₁ M₂ N L hN)
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalFairOutput_all (bits : FairBank n N L) :
    0≤canonicalFairOutput n hn r O N L bits ∧
      (commonBaseCount M₁ M₂=0 → canonicalFairOutput n hn r O N L bits=0) := by
  have ht := (canonicalAlgorithmTree_to_rational n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂).symm.all _
    (rationalAlgorithmTree_all n hn M₁ M₂ N L)
  unfold canonicalFairOutput
  generalize he : DrawTree.run _ _ _ _ bits=a
  cases a with
  | none => simp
  | some a =>
    cases a with
    | none => simp
    | some z =>
      simp only [Option.join_some,Option.getD_some]
      have hz := DrawTree.run_all _ _ _ _ _ ht bits (some z) he z rfl
      exact ⟨hz.1,hz.2 hE₂ (hr₁.trans hr₂.symm)⟩
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalFairOutput_law (hN : 0<N) (φ : ℚ → ℝ) :
    uniformAverage (fun bits : FairBank n N L => φ (canonicalFairOutput n hn r O N L bits))=
      uniformAverage (fun bits : FairBank n N L => φ (fairOutput n hn M₁ M₂ N L bits)) :=
  (canonicalAlgorithmTree_to_rational n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂).run_observable _ _ _
    (canonicalAlgorithmTree_fits n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ hN)
    (fun a : Option (Option ℚ) => φ (a.join.getD 0))
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalAmplifiedOutput_law (hN : 0<N) (δ : ℚ) (φ : ℚ → ℝ) :
    uniformAverage (fun bits => φ (canonicalAmplifiedOutput n hn r O N L δ bits))=
      uniformAverage (fun bits => φ (amplifiedOutput n hn M₁ M₂ N L δ bits)) :=
  uniformAverage_independent_eq (canonicalFairOutput n hn r O N L) (fairOutput n hn M₁ M₂ N L)
    (canonicalFairOutput_law n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ hN) _
    (fun z => φ (rationalMedian (List.ofFn z)))
include hO hE₁ hE₂ hr₁ hr₂ in
lemma canonicalAmplifiedOutput_all (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) :
    0≤canonicalAmplifiedOutput n hn r O N L δ bits ∧
      (commonBaseCount M₁ M₂=0 → canonicalAmplifiedOutput n hn r O N L δ bits=0) := by
  constructor
  · apply rationalMedian_all (fun z => 0≤z) _ (by norm_num)
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (canonicalFairOutput_all n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ (bits i)).1
  · intro hZ
    apply rationalMedian_all (fun z => z=0) _ rfl
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact (canonicalFairOutput_all n hn r O N L M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ (bits i)).2 hZ
end CanonicalFair

open scoped BigOperators Classical

theorem canonical_bounded_fair_experiment (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ) :
    (∀ bits : FPRASBank n ε δ,0≤canonicalBoundedOutput n r O ε δ bits ∧
      (commonBaseCount M₁ M₂=0 → canonicalBoundedOutput n r O ε δ bits=0)) ∧
    1-(δ:ℝ)≤uniformAverage (fun bits : FPRASBank n ε δ =>
      if relativeAccuracy ε (commonBaseCount M₁ M₂) (canonicalBoundedOutput n r O ε δ bits) then (1:ℝ) else 0) := by
  by_cases hn : 0<n
  · constructor
    · intro bits
      simp only [canonicalBoundedOutput,dif_pos hn]
      exact canonicalAmplifiedOutput_all n hn r O _ _ M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ δ bits
    · simp only [canonicalBoundedOutput,dif_pos hn]
      have hlaw := canonicalAmplifiedOutput_law n hn r O
        (sampleCount n (annealLength n (accuracyExponent ε)) ε)
        (annealLength n (accuracyExponent ε)) M₁ M₂ hO hE₁ hE₂ hr₁ hr₂
        (by unfold sampleCount; omega) δ
        (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then (1:ℝ) else 0)
      rw [hlaw]
      exact (bounded_fair_experiment n hn M₁ M₂ hE₁ hE₂ (hr₁.trans hr₂.symm) ε δ hε0 hε1 hδ).2
  · have hn0 : n=0 := by omega
    subst n
    have ho : ∀ bits : FPRASBank 0 ε δ,canonicalBoundedOutput 0 r O ε δ bits=1 := by intro bits; simp [canonicalBoundedOutput]
    constructor
    · intro bits
      rw [ho bits,commonBaseCount_empty]
      norm_num
    · have hac : 1-ε≤(1:ℚ) ∧ (1:ℚ)≤1+ε := by constructor <;> linarith
      simpa only [ho,commonBaseCount_empty,relativeAccuracy,Nat.cast_one,mul_one,if_pos hac,
        uniformAverage_const] using (sub_le_self (1:ℝ) (by exact_mod_cast hδ.le : (0:ℝ)≤δ))

open scoped BigOperators Classical

def bitMatrixEquiv (a b : ℕ) : BitWord (a*b) ≃ (Fin a → BitWord b) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry (Fin a) (Fin b) Bool)
def fourBitEquiv (a b c d : ℕ) : BitWord (a*(b*(c*d))) ≃
    (Fin a → Fin b → Fin c → BitWord d) :=
  (bitMatrixEquiv a (b*(c*d))).trans
    (Equiv.piCongrRight (fun _ => (bitMatrixEquiv b (c*d)).trans
      (Equiv.piCongrRight (fun _ => bitMatrixEquiv c d))))
def bankWordEquiv (n : ℕ) (ε δ : ℚ) : BitWord (fairBitCount n ε δ) ≃ FPRASBank n ε δ := by
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  let M := algorithmDrawBound n N L
  let H := drawWordBound n N L
  let R := repetitionCount δ
  have h : fairBitCount n ε δ=R*(M*((M+6)*H)) := by
    dsimp [fairBitCount,R,M,H,N,L]; ring
  exact (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).trans
    (fourBitEquiv R M (M+6) H)
noncomputable def flatFPRASOutput (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (bits : BitWord (fairBitCount n ε δ)) : ℚ :=
  canonicalBoundedOutput n r O ε δ (bankWordEquiv n ε δ bits)
noncomputable def paddedFPRASOutput (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) (bits : BitWord B) : ℚ :=
  flatFPRASOutput n r O ε δ (bitPrefix _ B hB bits)
lemma paddedFPRASOutput_law (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) (φ : ℚ → ℝ) :
    uniformAverage (fun bits => φ (paddedFPRASOutput n r O ε δ B hB bits))=
      uniformAverage (fun bits => φ (canonicalBoundedOutput n r O ε δ bits)) := by
  unfold paddedFPRASOutput
  rw [uniformAverage_bitPrefix _ B hB (fun w => φ (flatFPRASOutput n r O ε δ w))]
  unfold flatFPRASOutput
  exact uniformAverage_equiv (bankWordEquiv n ε δ)
    (fun w : FPRASBank n ε δ => φ (canonicalBoundedOutput n r O ε δ w))
lemma uniformAverage_indicator_card {X : Type*} [Fintype X] (P : X → Prop) :
    uniformAverage (fun x => if P x then (1:ℝ) else 0)=
      (Nat.card {x // P x}:ℝ)/(Fintype.card X:ℝ) := by
  simp [uniformAverage,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem padded_fair_experiment (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) :
    (∀ bits : BitWord B,0≤paddedFPRASOutput n r O ε δ B hB bits ∧
      (commonBaseCount M₁ M₂=0 → paddedFPRASOutput n r O ε δ B hB bits=0)) ∧
    (1-δ)*(2:ℚ)^B≤(Nat.card {bits : BitWord B //
      relativeAccuracy ε (commonBaseCount M₁ M₂) (paddedFPRASOutput n r O ε δ B hB bits)}:ℚ) := by
  have hfull := canonical_bounded_fair_experiment n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ ε δ hε0 hε1 hδ
  constructor
  · intro bits
    exact hfull.1 _
  · have h := hfull.2
    rw [←paddedFPRASOutput_law n r O ε δ B hB
      (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then (1:ℝ) else 0)] at h
    rw [uniformAverage_indicator_card] at h
    have hcard : Fintype.card (BitWord B)=2^B := by simp [BitWord]
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2^B)).mp h
    exact_mod_cast hh

section

inductive OracleDraw (n : ℕ) (A : Type) where
  | pure : A → OracleDraw n A
  | query : Bool → (Fin n → Bool) → (Bool → OracleDraw n A) → OracleDraw n A
  | draw : (v : ℕ) → (Fin (v+1) → OracleDraw n A) → OracleDraw n A
namespace OracleDraw
variable {n : ℕ} {A B : Type}
def bind : OracleDraw n A → (A → OracleDraw n B) → OracleDraw n B
  | .pure a,f => f a
  | .query w S k,f => .query w S (fun b => (k b).bind f)
  | .draw v k,f => .draw v (fun i => (k i).bind f)
def map (t : OracleDraw n A) (f : A → B) : OracleDraw n B := t.bind (fun a => .pure (f a))
def lift : DrawTree A → OracleDraw n A
  | .leaf a => .pure a
  | .draw v k => .draw v (fun i => lift (k i))
def resolve (O : IndependenceOracle n) : OracleDraw n A → DrawTree A
  | .pure a => .leaf a
  | .query w S k => resolve O (k (O w S))
  | .draw v k => .draw v (fun i => resolve O (k i))
lemma resolve_bind (O : IndependenceOracle n) (t : OracleDraw n A) (f : A → OracleDraw n B) :
    resolve O (t.bind f)=(resolve O t).bind (fun a => resolve O (f a)) := by
  induction t with
  | pure a => rfl
  | query w S k ih => exact ih (O w S)
  | draw v k ih => simp only [bind,resolve,DrawTree.bind]; congr; funext i; exact ih i
lemma resolve_map (O : IndependenceOracle n) (t : OracleDraw n A) (f : A → B) :
    resolve O (t.map f)=(resolve O t).map f := resolve_bind O t _
lemma resolve_lift (O : IndependenceOracle n) (t : DrawTree A) : resolve O (lift t)=t := by
  induction t with
  | leaf a => rfl
  | draw v k ih => simp only [lift,resolve]; congr; funext i; exact ih i

def Queries : ℕ → OracleDraw n A → Prop
  | _,.pure _ => True
  | Q,.query _ _ k => 0<Q ∧ ∀ b,Queries (Q-1) (k b)
  | Q,.draw _ k => ∀ i,Queries Q (k i)
lemma queries_mono (t : OracleDraw n A) {Q R : ℕ} (h : Queries Q t) (hle : Q≤R) : Queries R t := by
  induction t generalizing Q R with
  | pure a => trivial
  | query w S k ih =>
    have hq := h.1
    exact ⟨by omega,fun b => ih b (h.2 b) (by omega)⟩
  | draw v k ih => exact fun i => ih i (h i) hle
lemma queries_bind (t : OracleDraw n A) (f : A → OracleDraw n B) (Q R : ℕ)
    (ht : Queries Q t) (hf : ∀ a,Queries R (f a)) : Queries (Q+R) (t.bind f) := by
  induction t generalizing Q with
  | pure a => exact queries_mono (f a) (hf a) (by omega)
  | query w S k ih =>
    have hq := ht.1
    refine ⟨by omega,?_⟩
    intro b
    have he : Q+R-1=(Q-1)+R := by have hq := ht.1; omega
    rw [he]; exact ih b (Q-1) (ht.2 b)
  | draw v k ih => exact fun i => ih i Q (ht i)
lemma queries_map (t : OracleDraw n A) (f : A → B) (Q : ℕ) (ht : Queries Q t) : Queries Q (t.map f) := by
  exact queries_bind t (fun a => .pure (f a)) Q 0 ht (fun _ => trivial)
lemma queries_lift (t : DrawTree A) : Queries 0 (lift t : OracleDraw n A) := by
  induction t with
  | leaf a => trivial
  | draw v k ih => exact ih

def run (O : IndependenceOracle n) (H D : ℕ) :
    OracleDraw n A → (M : ℕ) → (Fin M → Fin D → BitWord H) → Option A × ℕ
  | .pure a,_,_ => (some a,0)
  | .query w S k,M,bits =>
    let out := run O H D (k (O w S)) M bits
    (out.1,out.2+1)
  | .draw _ _,0,_ => (none,0)
  | .draw v k,M+1,bits =>
    if hh : Nat.clog 2 (v+1)≤H then
      match boundedUniform (v+1) (Nat.clog 2 (v+1)) D (fun d => bitPrefix _ H hh (bits 0 d)) with
      | none => (none,0)
      | some i => run O H D (k i) M (Fin.tail bits)
    else (none,0)
lemma run_resolve (O : IndependenceOracle n) (H D : ℕ) (t : OracleDraw n A)
    (M : ℕ) (bits : Fin M → Fin D → BitWord H) :
    (run O H D t M bits).1=DrawTree.run H D M (resolve O t) bits := by
  induction t generalizing M with
  | pure a => simp [run,resolve,DrawTree.run]
  | query w S k ih => exact ih (O w S) M bits
  | draw v k ih =>
    cases M with
    | zero => rfl
    | succ M =>
      simp only [run,resolve,DrawTree.run]
      split_ifs
      · split <;> rename_i he
        · simp only []
        · simpa only [he] using ih _ M (Fin.tail bits)
      · rfl
lemma run_queries (O : IndependenceOracle n) (H D : ℕ) (t : OracleDraw n A)
    (Q M : ℕ) (ht : Queries Q t) (bits : Fin M → Fin D → BitWord H) :
    (run O H D t M bits).2≤Q := by
  induction t generalizing Q M with
  | pure a => simp [run]
  | query w S k ih =>
    have hq := ht.1
    have h := ih (O w S) (Q-1) M (ht.2 _) bits
    change (run O H D (k (O w S)) M bits).2+1≤Q
    omega
  | draw v k ih =>
    cases M with
    | zero => simp [run]
    | succ M =>
      simp only [run]
      split_ifs
      · split
        · simp
        · exact ih _ Q M (ht _) _
      · simp
end OracleDraw
open scoped Classical
variable {n : ℕ}
def greedyEffect (which : Bool) : List (Fin n) → OracleDraw n (Finset (Fin n))
  | [] => .pure ∅
  | a::l => (greedyEffect which l).bind (fun I =>
      .query which (fun i => decide (i ∈ insert a I)) (fun b => .pure (if b then insert a I else I)))
lemma greedyEffect_resolve (O : IndependenceOracle n) (which : Bool) (l : List (Fin n)) :
    OracleDraw.resolve O (greedyEffect which l)=.leaf (greedyOracle (queryFinset O which) l) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [greedyEffect,OracleDraw.resolve_bind,ih,DrawTree.bind,OracleDraw.resolve,greedyOracle,queryFinset]
lemma greedyEffect_queries (which : Bool) (l : List (Fin n)) :
    OracleDraw.Queries l.length (greedyEffect which l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact OracleDraw.queries_bind _ _ l.length 1 ih (fun I => ⟨by omega,fun b => trivial⟩)
def rankEffect (which : Bool) (S : Finset (Fin n)) : OracleDraw n ℕ :=
  (greedyEffect which ((List.finRange n).filter (fun i => decide (i ∈ S)))).map Finset.card
lemma rankEffect_resolve (O : IndependenceOracle n) (which : Bool) (S : Finset (Fin n)) :
    OracleDraw.resolve O (rankEffect which S)=.leaf (rankOracle O which S) := by
  simp [rankEffect,OracleDraw.resolve_map,greedyEffect_resolve,DrawTree.map,DrawTree.bind,rankOracle]
lemma rankEffect_queries (which : Bool) (S : Finset (Fin n)) :
    OracleDraw.Queries n (rankEffect which S) := by
  apply OracleDraw.queries_mono _ (OracleDraw.queries_map _ _ _ (greedyEffect_queries which _))
  exact (List.length_filter_le _ _).trans_eq (List.length_finRange (n := n))
noncomputable def deficiencyEffect (r : ℕ) (S : Set (Fin n ⊕ Fin n)) : OracleDraw n ℕ :=
  (rankEffect false (Sum.inl ⁻¹' S).toFinset).bind (fun rx =>
    (rankEffect true (Sum.inr ⁻¹' S).toFinsetᶜ).map (fun rc => n+r-(rx+(Sum.inr ⁻¹' S).toFinset.card+rc)))
lemma deficiencyEffect_resolve (O : IndependenceOracle n) (r : ℕ) (S : Set (Fin n ⊕ Fin n)) :
    OracleDraw.resolve O (deficiencyEffect r S)=.leaf (oracleDeficiency n r O S) := by
  simp [deficiencyEffect,OracleDraw.resolve_bind,OracleDraw.resolve_map,rankEffect_resolve,
    DrawTree.map,DrawTree.bind,oracleDeficiency,pairedDeficiencyOracle]
lemma deficiencyEffect_queries (r : ℕ) (S : Set (Fin n ⊕ Fin n)) :
    OracleDraw.Queries (2*n) (deficiencyEffect r S) := by
  simpa only [two_mul,deficiencyEffect] using OracleDraw.queries_bind _ _ n n (rankEffect_queries false _)
    (fun rx => OracleDraw.queries_map _ _ n (rankEffect_queries true _))

end

section
namespace OracleDraw
open scoped Classical
variable {n : ℕ} {A B : Type}
def optionBind (t : OracleDraw n (Option A)) (f : A → OracleDraw n (Option B)) : OracleDraw n (Option B) :=
  t.bind (fun a => match a with | none => .pure none | some a => f a)
lemma resolve_optionBind (O : IndependenceOracle n) (t : OracleDraw n (Option A)) (f : A → OracleDraw n (Option B)) :
    resolve O (t.optionBind f)=(resolve O t).optionBind (fun a => resolve O (f a)) := by
  rw [optionBind,resolve_bind,DrawTree.optionBind]; congr; funext a; cases a <;> rfl
lemma queries_optionBind (t : OracleDraw n (Option A)) (f : A → OracleDraw n (Option B))
    (Q R : ℕ) (ht : Queries Q t) (hf : ∀ a,Queries R (f a)) : Queries (Q+R) (t.optionBind f) := by
  apply queries_bind _ _ Q R ht
  intro a; cases a with
  | none => trivial
  | some a => exact hf a
def iterate (t : A → OracleDraw n (Option A)) : ℕ → A → OracleDraw n (Option A)
  | 0,a => .pure (some a)
  | k+1,a => (iterate t k a).optionBind t
lemma resolve_iterate (O : IndependenceOracle n) (t : A → OracleDraw n (Option A)) (k : ℕ) (a : A) :
    resolve O (iterate t k a)=DrawTree.iterate (fun a => resolve O (t a)) k a := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterate,resolve_optionBind,ih,DrawTree.iterate]
lemma queries_iterate (t : A → OracleDraw n (Option A)) (Q k : ℕ) (ht : ∀ a,Queries Q (t a)) (a : A) :
    Queries (Q*k) (iterate t k a) := by
  induction k with
  | zero => trivial
  | succ k ih => simpa only [iterate,Nat.mul_succ] using queries_optionBind _ t (Q*k) Q ih ht
def sample (step : A → OracleDraw n A) : (k : ℕ) → A → OracleDraw n (FiniteChain.Sample A k)
  | 0,a => .pure a
  | k+1,a => (step a).bind (fun b => (sample step k b).map (fun v => (a,v)))
lemma resolve_sample (O : IndependenceOracle n) (step : A → OracleDraw n A) (k : ℕ) (a : A) :
    resolve O (sample step k a)=DrawTree.sample (fun a => resolve O (step a)) k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [sample,resolve_bind,DrawTree.sample]
    congr; funext b
    exact (resolve_map O (sample step k b) (fun v => (a,v))).trans (by rw [ih]; rfl)
lemma queries_sample (step : A → OracleDraw n A) (Q k : ℕ) (hs : ∀ a,Queries Q (step a)) (a : A) :
    Queries (Q*k) (sample step k a) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    simpa only [sample,Nat.mul_succ,Nat.add_comm] using queries_bind (step a) _ Q (Q*k) (hs a)
      (fun b => queries_map _ _ _ (ih b))
noncomputable def hitting (step : A → OracleDraw n A) (p : A → Prop) : ℕ → A → OracleDraw n (Option {a // p a})
  | 0,_ => .pure none
  | k+1,a => (step a).bind (fun b => if hb : p b then .pure (some ⟨b,hb⟩) else hitting step p k b)
lemma resolve_hitting [Fintype A] (O : IndependenceOracle n) (step : A → OracleDraw n A) (p : A → Prop) (k : ℕ) (a : A) :
    resolve O (hitting step p k a)=hittingTree (fun a => resolve O (step a)) p k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [hitting,resolve_bind,hittingTree]
    congr; funext b; split_ifs <;> first | rfl | exact ih b
lemma queries_hitting (step : A → OracleDraw n A) (p : A → Prop) (Q k : ℕ)
    (hs : ∀ a,Queries Q (step a)) (a : A) : Queries (Q*k) (hitting step p k a) := by
  induction k generalizing a with
  | zero => trivial
  | succ k ih =>
    have h := queries_bind (step a) (fun b => if hb : p b then .pure (some ⟨b,hb⟩) else hitting step p k b)
      Q (Q*k) (hs a) (by intro b; split_ifs; exacts [trivial,ih b])
    simpa only [hitting,Nat.mul_succ,Nat.add_comm] using h
noncomputable def traverse (f : A → OracleDraw n B) : List A → OracleDraw n (List B)
  | [] => .pure []
  | a::l => (f a).bind (fun b => (traverse f l).map (fun xs => b::xs))
lemma traverse_resolve (O : IndependenceOracle n) (f : A → OracleDraw n B) (g : A → B)
    (hf : ∀ a,resolve O (f a)=.leaf (g a)) (l : List A) : resolve O (traverse f l)=.leaf (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [traverse,resolve_bind,resolve_map,hf,ih,DrawTree.bind,DrawTree.map]
lemma traverse_queries (f : A → OracleDraw n B) (Q : ℕ) (hf : ∀ a,Queries Q (f a)) (l : List A) :
    Queries (Q*l.length) (traverse f l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simpa only [traverse,List.length_cons,Nat.mul_succ,Nat.add_comm] using queries_bind (f a) _ Q (Q*l.length) (hf a)
      (fun b => queries_map _ _ _ ih)
end OracleDraw
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (r : ℕ) (N L : ℕ)
local notation "GS" => pairedSlots n
noncomputable def exchangeEffect (w : ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) →
    ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) → ℚ) (j : ℕ)
    (S : ChainIndex GS) (a : ExchangeChoice S.val) : OracleDraw n (ChainIndex GS) :=
  if ht : ChainState GS (exchangedSet S.val a) then
    let T : ChainIndex GS := ⟨exchangedSet S.val a,ht⟩
    (deficiencyEffect r S.val).bind (fun ds => (deficiencyEffect r T.val).bind (fun dt =>
      OracleDraw.lift ((DrawTree.bernoulli (min 1
        ((rationalMultiplier GS w T.val*(rationalRho n^j)^dt)/
          (rationalMultiplier GS w S.val*(rationalRho n^j)^ds)))).map (fun accept => if accept then T else S))))
  else .pure S
lemma exchangeEffect_resolve (O : IndependenceOracle n) (w) (j : ℕ) (S : ChainIndex GS) (a : ExchangeChoice S.val) :
    OracleDraw.resolve O (exchangeEffect n r w j S a)=rationalExchange GS w (oracleAnneal n r O j) S a := by
  unfold exchangeEffect rationalExchange
  split_ifs
  · simp only [OracleDraw.resolve_bind,deficiencyEffect_resolve,DrawTree.bind,OracleDraw.resolve_lift]
    rfl
  · rfl
lemma exchangeEffect_queries (w) (j : ℕ) (S : ChainIndex GS) (a : ExchangeChoice S.val) :
    OracleDraw.Queries (4*n) (exchangeEffect n r w j S a) := by
  unfold exchangeEffect
  split_ifs
  · rw [show 4*n=2*n+2*n by omega]
    apply OracleDraw.queries_bind _ _ (2*n) (2*n) (deficiencyEffect_queries r _)
    intro ds
    exact OracleDraw.queries_bind _ _ (2*n) 0 (deficiencyEffect_queries r _)
      (fun dt => OracleDraw.queries_lift _)
  · trivial
noncomputable def stepEffect (h : List (PhaseSample n N)) (j : ℕ) (S : ChainIndex GS) : OracleDraw n (ChainIndex GS) :=
  letI : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  (OracleDraw.lift (DrawTree.bernoulli (1/2))).bind (fun lazy => if lazy then .pure S else
    (OracleDraw.lift (DrawTree.uniformVia (ExchangeChoice S.val) (canonicalExchangeEnumeration n S.val))).bind
      (exchangeEffect n r (rationalStored n N h j) j S))
lemma stepEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (j : ℕ) (S : ChainIndex GS) :
    OracleDraw.resolve O (stepEffect n hn r N h j S)=canonicalStepTree n hn r O N h j S := by
  unfold stepEffect canonicalStepTree canonicalMetropolis
  simp only [OracleDraw.resolve_bind,OracleDraw.resolve_lift]
  congr; funext a; cases a
  · simp only [Bool.false_eq_true,ite_false,OracleDraw.resolve_bind,OracleDraw.resolve_lift]
    congr; funext b; exact exchangeEffect_resolve n r O _ _ _ _
  · rfl
lemma stepEffect_queries (h : List (PhaseSample n N)) (j : ℕ) (S : ChainIndex GS) :
    OracleDraw.Queries (4*n) (stepEffect n hn r N h j S) := by
  let : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  have hp : OracleDraw.Queries (0+4*n) (stepEffect n hn r N h j S) := by
    unfold stepEffect
    apply OracleDraw.queries_bind _ _ 0 (4*n) (OracleDraw.queries_lift _)
    intro a; cases a
    · simp only [Bool.false_eq_true,ite_false]
      have hq : OracleDraw.Queries (0+4*n)
          ((OracleDraw.lift (DrawTree.uniformVia (ExchangeChoice S.val)
            (canonicalExchangeEnumeration n S.val))).bind
            (exchangeEffect n r (rationalStored n N h j) j S)) :=
        OracleDraw.queries_bind _ _ 0 (4*n) (OracleDraw.queries_lift _)
          (fun b => exchangeEffect_queries n r _ _ _ b)
      simpa only [Nat.zero_add] using hq
    · trivial
  simpa only [Nat.zero_add] using hp
noncomputable def traceEffect (h : List (PhaseSample n N)) (j cap : ℕ) (x : PlainIndex GS) :
    OracleDraw n (Option (PlainIndex GS)) :=
  OracleDraw.hitting (stepEffect n hn r N h j) (plainPredicate GS) (cap+1) x.val
lemma traceEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (j cap : ℕ) (x : PlainIndex GS) :
    OracleDraw.resolve O (traceEffect n hn r N h j cap x)=canonicalTraceTree n hn r O N h j cap x := by
  simp only [traceEffect,OracleDraw.resolve_hitting,stepEffect_resolve,canonicalTraceTree]
lemma traceEffect_queries (h : List (PhaseSample n N)) (j cap : ℕ) (x : PlainIndex GS) :
    OracleDraw.Queries (4*n*(cap+1)) (traceEffect n hn r N h j cap x) :=
  OracleDraw.queries_hitting _ _ _ _ (stepEffect_queries n hn r N h j) _
noncomputable def restartEffect (h : List (PhaseSample n N)) (cap : ℕ) : ℕ → OracleDraw n (Option (PlainIndex GS))
  | 0 =>
    letI := plainIndex_nonempty GS (pairedSlots_fresh n) (pairedSlots_cover n)
    OracleDraw.lift ((DrawTree.uniformVia (PlainIndex GS) (canonicalPlainEnumeration n)).map some)
  | j+1 => (restartEffect h cap j).optionBind
      (OracleDraw.iterate (traceEffect n hn r N h (j+1) cap) (20*n^4*(n*(L+1)+2)))
lemma restartEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (cap j : ℕ) :
    OracleDraw.resolve O (restartEffect n hn r N L h cap j)=canonicalRestartTree n hn r O N L h cap j := by
  induction j with
  | zero => exact OracleDraw.resolve_lift O _
  | succ j ih => simp only [restartEffect,canonicalRestartTree,OracleDraw.resolve_optionBind,
      OracleDraw.resolve_iterate,traceEffect_resolve,ih]
lemma restartEffect_queries (h : List (PhaseSample n N)) (cap j : ℕ) :
    OracleDraw.Queries (4*n*(cap+1)*(20*n^4*(n*(L+1)+2))*j) (restartEffect n hn r N L h cap j) := by
  induction j with
  | zero => exact OracleDraw.queries_lift _
  | succ j ih =>
    simpa only [restartEffect,Nat.mul_succ] using OracleDraw.queries_optionBind _ _ _ _ ih
      (OracleDraw.queries_iterate _ _ _ (traceEffect_queries n hn r N h (j+1) cap))
noncomputable def startEffect (h : List (PhaseSample n N)) : OracleDraw n (Option (ChainIndex GS)) :=
  (restartEffect n hn r N L h (restartCap n L) h.length).map (Option.map Subtype.val)
noncomputable def phaseEffect (h : List (PhaseSample n N)) : OracleDraw n (Option (PhaseSample n N)) :=
  if rationalHistoryPositive n N h then
    (startEffect n hn r N L h).optionBind
      (fun x => (OracleDraw.sample (stepEffect n hn r N h h.length) (N-1) x).map some)
  else .pure none
lemma phaseEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) :
    OracleDraw.resolve O (phaseEffect n hn r N L h)=canonicalPhaseTree n hn r O N L h := by
  unfold phaseEffect canonicalPhaseTree
  split_ifs
  · simp only [OracleDraw.resolve_optionBind,startEffect,OracleDraw.resolve_map,restartEffect_resolve,
      canonicalStartTree,OracleDraw.resolve_sample,stepEffect_resolve]
  · rfl
noncomputable def witnessEffect (h : List (PhaseSample n N)) : OracleDraw n (Option (PlainIndex GS)) :=
  if rationalHistoryPositive n N h then restartEffect n hn r N L h (restartCap n L) h.length else .pure none
lemma witnessEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) :
    OracleDraw.resolve O (witnessEffect n hn r N L h)=canonicalWitnessTree n hn r O N L h := by
  unfold witnessEffect canonicalWitnessTree
  split_ifs
  · exact restartEffect_resolve n hn r N L O h _ _
  · rfl

end

section
open scoped BigOperators Classical
variable (n : ℕ) (hn : 0<n) (r N L : ℕ)
local notation "GS" => pairedSlots n
noncomputable def ratioEffect (l : List (Set (Fin n ⊕ Fin n))) : OracleDraw n ℚ :=
  (OracleDraw.traverse (fun S => (deficiencyEffect r S).map
    (fun d => rationalPlain GS (fun _ => rationalRho n ^ d) S)) l).map
      (fun vs => (vs.sum/(l.length:ℚ))/rationalEmpirical (rationalPlain GS (fun _ => 1)) l)
lemma ratioEffect_resolve (O : IndependenceOracle n) (l : List (Set (Fin n ⊕ Fin n))) :
    OracleDraw.resolve O (ratioEffect n r l)=.leaf
      (rationalRatio GS (fun S => rationalRho n ^ oracleDeficiency n r O S) l) := by
  unfold ratioEffect
  rw [OracleDraw.resolve_map,OracleDraw.traverse_resolve O _
    (fun S => rationalPlain GS (fun _ => rationalRho n ^ oracleDeficiency n r O S) S)]
  · simp only [DrawTree.map,DrawTree.bind,rationalRatio,rationalEmpirical]
    congr 3
  · intro S; simp only [OracleDraw.resolve_map,deficiencyEffect_resolve,DrawTree.map,DrawTree.bind]
lemma ratioEffect_queries (l : List (Set (Fin n ⊕ Fin n))) :
    OracleDraw.Queries (2*n*l.length) (ratioEffect n r l) := by
  apply OracleDraw.queries_map
  exact OracleDraw.traverse_queries _ (2*n)
    (fun S => OracleDraw.queries_map _ _ _ (deficiencyEffect_queries r S)) l
lemma historySample_length_bound (h : List (PhaseSample n N)) (j : ℕ) :
    (historySample (observedSets n N) h j).length≤N+1 := by
  unfold historySample
  by_cases hj : j<h.length
  · rw [List.getElem?_eq_getElem hj]
    simp only [Option.map_some,Option.getD_some,observedSets,List.length_map,
      FiniteChain.Sample.toList_length]
    omega
  · rw [List.getElem?_eq_none (by omega)]
    simp
noncomputable def estimateProductEffect (h : List (PhaseSample n N)) : ℕ → OracleDraw n ℚ
  | 0 => .pure 1
  | j+1 => (estimateProductEffect h j).bind (fun z =>
      (ratioEffect n r (historySample (observedSets n N) h j)).map (fun q => z*q))
lemma estimateProductEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (j : ℕ) :
    OracleDraw.resolve O (estimateProductEffect n r N h j)=.leaf
      (∏ i ∈ Finset.range j,rationalRatio GS (fun S => rationalRho n ^ oracleDeficiency n r O S)
        (historySample (observedSets n N) h i)) := by
  induction j with
  | zero => simp [estimateProductEffect,OracleDraw.resolve]
  | succ j ih => simp only [estimateProductEffect,OracleDraw.resolve_bind,ih,DrawTree.bind,
      OracleDraw.resolve_map,ratioEffect_resolve,DrawTree.map,Finset.prod_range_succ]
lemma estimateProductEffect_queries (h : List (PhaseSample n N)) (j : ℕ) :
    OracleDraw.Queries (2*n*(N+1)*j) (estimateProductEffect n r N h j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [Nat.mul_succ]
    apply OracleDraw.queries_bind _ _ _ _ ih
    intro z
    apply OracleDraw.queries_map
    exact OracleDraw.queries_mono _ (ratioEffect_queries n r _) (by
      have hh := historySample_length_bound n N h j
      gcongr)
noncomputable def estimateEffect (h : List (PhaseSample n N)) : OracleDraw n ℚ :=
  (estimateProductEffect n r N h L).map (fun z => (2:ℚ)^n*z)
lemma estimateEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) :
    OracleDraw.resolve O (estimateEffect n r N L h)=.leaf (oracleEstimate n r O N L h) := by
  simp only [estimateEffect,OracleDraw.resolve_map,estimateProductEffect_resolve,DrawTree.map,DrawTree.bind,oracleEstimate]
lemma estimateEffect_queries (h : List (PhaseSample n N)) :
    OracleDraw.Queries (2*n*(N+1)*L) (estimateEffect n r N L h) :=
  OracleDraw.queries_map _ _ _ (estimateProductEffect_queries n r N h L)
noncomputable def guardEffect (h : List (PhaseSample n N)) (x : PlainIndex GS) : OracleDraw n ℚ :=
  (deficiencyEffect r x.val.val).bind (fun d => if d=0 then estimateEffect n r N L h else .pure 0)
lemma guardEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    OracleDraw.resolve O (guardEffect n r N L h x)=.leaf (oracleGuard n r O N L h x) := by
  simp only [guardEffect,OracleDraw.resolve_bind,deficiencyEffect_resolve,DrawTree.bind,oracleGuard]
  split_ifs
  · exact estimateEffect_resolve n r N L O h
  · rfl
lemma guardEffect_queries (h : List (PhaseSample n N)) (x : PlainIndex GS) :
    OracleDraw.Queries (2*n+2*n*(N+1)*L) (guardEffect n r N L h x) := by
  apply OracleDraw.queries_bind _ _ _ _ (deficiencyEffect_queries r _)
  intro d; split_ifs
  · exact estimateEffect_queries n r N L h
  · trivial
noncomputable def finishEffect (h : List (PhaseSample n N)) : OracleDraw n (Option ℚ) :=
  (witnessEffect n hn r N L h).optionBind (fun x => (guardEffect n r N L h x).map some)
lemma finishEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) :
    OracleDraw.resolve O (finishEffect n hn r N L h)=
      (canonicalWitnessTree n hn r O N L h).map (Option.map (oracleGuard n r O N L h)) := by
  rw [finishEffect,OracleDraw.resolve_optionBind,witnessEffect_resolve]
  simp only [OracleDraw.resolve_map,guardEffect_resolve,DrawTree.map,DrawTree.bind,DrawTree.optionBind]
  congr; funext a; cases a <;> rfl
noncomputable def historyFinishEffect : List (PhaseSample n N) → ℕ → OracleDraw n (Option ℚ)
  | h,0 => finishEffect n hn r N L h
  | h,k+1 => (phaseEffect n hn r N L h).optionBind (fun x => historyFinishEffect (h++[x]) k)
lemma historyFinishEffect_resolve (O : IndependenceOracle n) (h : List (PhaseSample n N)) (k : ℕ) :
    OracleDraw.resolve O (historyFinishEffect n hn r N L h k)=
      (DrawTree.history (canonicalPhaseTree n hn r O N L) k h).optionBind (fun h =>
        (canonicalWitnessTree n hn r O N L h).map (Option.map (oracleGuard n r O N L h))) := by
  induction k generalizing h with
  | zero => exact finishEffect_resolve n hn r N L O h
  | succ k ih => simp only [historyFinishEffect,OracleDraw.resolve_optionBind,phaseEffect_resolve,ih,
      DrawTree.history,DrawTree.optionBind_assoc]
noncomputable def queryAlgorithm : OracleDraw n (Option ℚ) := historyFinishEffect n hn r N L [] L
lemma queryAlgorithm_resolve (O : IndependenceOracle n) :
    OracleDraw.resolve O (queryAlgorithm n hn r N L)=canonicalAlgorithmTree n hn r O N L :=
  historyFinishEffect_resolve n hn r N L O [] L

end

section
open scoped Classical
variable (n : ℕ) (hn : 0<n) (r N L : ℕ)
def phaseQueryBound (n N L : ℕ) : ℕ :=
  4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*L+4*n*N+2*n+2*n*(N+1)*L
lemma phaseEffect_queries (h : List (PhaseSample n N)) (hh : h.length≤L) :
    OracleDraw.Queries (phaseQueryBound n N L) (phaseEffect n hn r N L h) := by
  have hp : OracleDraw.Queries
      (4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*h.length+4*n*(N-1))
      (phaseEffect n hn r N L h) := by
    unfold phaseEffect
    split_ifs
    · apply OracleDraw.queries_optionBind
      · exact OracleDraw.queries_map _ _ _ (restartEffect_queries n hn r N L h _ _)
      · intro x
        exact OracleDraw.queries_map _ _ _ (OracleDraw.queries_sample _ _ _
          (stepEffect_queries n hn r N h h.length) x)
    · trivial
  apply OracleDraw.queries_mono _ hp
  unfold phaseQueryBound
  have h1 : 4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*h.length≤
      4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*L := by gcongr
  have h2 : 4*n*(N-1)≤4*n*N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  omega
lemma witnessEffect_queries (h : List (PhaseSample n N)) :
    OracleDraw.Queries (4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*h.length)
      (witnessEffect n hn r N L h) := by
  unfold witnessEffect
  split_ifs
  · exact restartEffect_queries n hn r N L h _ _
  · trivial
lemma finishEffect_queries (h : List (PhaseSample n N)) (hh : h.length≤L) :
    OracleDraw.Queries (phaseQueryBound n N L) (finishEffect n hn r N L h) := by
  have hp : OracleDraw.Queries
      (4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*h.length+(2*n+2*n*(N+1)*L))
      (finishEffect n hn r N L h) :=
    OracleDraw.queries_optionBind _ _ _ _ (witnessEffect_queries n hn r N L h)
      (fun x => OracleDraw.queries_map _ _ _ (guardEffect_queries n r N L h x))
  apply OracleDraw.queries_mono _ hp
  unfold phaseQueryBound
  have h1 : 4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*h.length≤
      4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*L := by gcongr
  omega
lemma historyFinishEffect_queries (h : List (PhaseSample n N)) (k : ℕ) (hk : h.length+k≤L) :
    OracleDraw.Queries (phaseQueryBound n N L*(k+1)) (historyFinishEffect n hn r N L h k) := by
  induction k generalizing h with
  | zero => simpa only [historyFinishEffect,Nat.zero_add,Nat.mul_one] using finishEffect_queries n hn r N L h (by omega)
  | succ k ih =>
    rw [show phaseQueryBound n N L*(k+1+1)=phaseQueryBound n N L+phaseQueryBound n N L*(k+1) by ring]
    apply OracleDraw.queries_optionBind _ _ _ _ (phaseEffect_queries n hn r N L h (by omega))
    intro x; apply ih
    simp only [List.length_append,List.length_singleton]; omega
def oracleQueryBound (n N L : ℕ) : ℕ := phaseQueryBound n N L*(L+1)
lemma queryAlgorithm_queries : OracleDraw.Queries (oracleQueryBound n N L) (queryAlgorithm n hn r N L) :=
  historyFinishEffect_queries n hn r N L [] L (by simp)
lemma capped_queryAlgorithm (O : IndependenceOracle n) (H D M : ℕ)
    (bits : Fin M → Fin D → BitWord H) :
    (OracleDraw.run O H D (queryAlgorithm n hn r N L) M bits).1=
      DrawTree.run H D M (canonicalAlgorithmTree n hn r O N L) bits ∧
    (OracleDraw.run O H D (queryAlgorithm n hn r N L) M bits).2≤oracleQueryBound n N L := by
  exact ⟨by rw [OracleDraw.run_resolve,queryAlgorithm_resolve],
    OracleDraw.run_queries O H D _ _ M (queryAlgorithm_queries n hn r N L) bits⟩

lemma oracleQueryBound_le (n N L : ℕ) :
    oracleQueryBound n N L≤4*n*(algorithmDrawBound n N L)+(2*n+2*n*(N+1)*L)*(L+1) := by
  have hp : 4*n*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))*L+4*n*N≤4*n*phaseDrawBound n N L := by
    calc
      _ = 4*n*(L*(restartCap n L+1)*(20*n^4*(n*(L+1)+2))+N) := by ring
      _ ≤ 4*n*(1+3*(L*(restartCap n L+1)*(20*n^4*(n*(L+1)+2)))+3*N) := by gcongr <;> omega
      _ = _ := by unfold phaseDrawBound; ring
  calc
    _ ≤ (4*n*phaseDrawBound n N L+(2*n+2*n*(N+1)*L))*(L+1) := by
      unfold oracleQueryBound phaseQueryBound
      apply Nat.mul_le_mul_right
      omega
    _ = _ := by unfold algorithmDrawBound; ring

theorem allQueries_polynomial (n : ℕ) (ε δ : ℚ) :
    repetitionCount δ*oracleQueryBound n (sampleCount n (annealLength n (accuracyExponent ε)) ε)
      (annealLength n (accuracyExponent ε))≤10^31*(bitResourceParameter n ε δ)^30 := by
  let T := bitResourceParameter n ε δ
  have hT : 0<T := by dsimp [T,bitResourceParameter]; omega
  have hh := polynomial_recipe_bounds n ε.den.bits.length δ.den.bits.length ⌈ε⁻¹⌉₊ T hT
    (by dsimp [T,bitResourceParameter]; omega) (by dsimp [T,bitResourceParameter]; omega)
    (by dsimp [T,bitResourceParameter]; omega) (by dsimp [T,bitResourceParameter]; omega)
  dsimp only at hh
  let L := annealLength n (accuracyExponent ε)
  let N := sampleCount n L ε
  have hL : L≤14*T^2 := hh.1
  have hN : N≤10^18*T^22 := hh.2.1
  have hM : algorithmDrawBound n N L≤10^21*T^24 := hh.2.2.2.1
  have hR : repetitionCount δ≤128*T := hh.2.2.2.2
  have hn : n≤T := by dsimp [T,bitResourceParameter]; omega
  have hone (j : ℕ) : 1≤T^j := Nat.one_le_pow _ _ hT
  have hp (i j : ℕ) (hij : i≤j) : T^i≤T^j := Nat.pow_le_pow_right hT hij
  have hN1 : N+1≤2*10^18*T^22 := by have h := hone 22; omega
  have hL1 : L+1≤15*T^2 := by have h := hone 2; omega
  have hQ : oracleQueryBound n N L≤10^27*T^27 := by
    apply (oracleQueryBound_le n N L).trans
    calc
      _ ≤ 4*T*(10^21*T^24)+(2*T+2*T*(2*10^18*T^22)*(14*T^2))*(15*T^2) := by gcongr
      _ ≤ _ := by
        have h1 := hp 25 27 (by omega)
        have h2 := hp 3 27 (by omega)
        nlinarith [Nat.zero_le (T^27)]
  change repetitionCount δ*oracleQueryBound n N L≤10^31*T^30
  calc
    _ ≤ (128*T)*(10^27*T^27) := by gcongr
    _ ≤ _ := by have h := hp 28 30 (by omega); nlinarith [Nat.zero_le (T^30)]
end

open scoped BigOperators Classical
noncomputable def queryFairOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (bits : FairBank n N L) : ℚ × ℕ :=
  let out := OracleDraw.run O (drawWordBound n N L) (algorithmDrawBound n N L+6)
    (queryAlgorithm n hn r N L) (algorithmDrawBound n N L) bits
  (out.1.join.getD 0,out.2)
lemma queryFairOutput_value (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (bits : FairBank n N L) :
    (queryFairOutput n hn r O N L bits).1=canonicalFairOutput n hn r O N L bits := by
  dsimp only [queryFairOutput,canonicalFairOutput]
  rw [OracleDraw.run_resolve,queryAlgorithm_resolve]
lemma queryFairOutput_queries (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (bits : FairBank n N L) :
    (queryFairOutput n hn r O N L bits).2≤oracleQueryBound n N L :=
  (capped_queryAlgorithm n hn r N L O _ _ _ bits).2
noncomputable def queryAmplifiedOutput (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) : ℚ × ℕ :=
  let outs := fun i => queryFairOutput n hn r O N L (bits i)
  (rationalMedian (List.ofFn (fun i => (outs i).1)),∑ i,(outs i).2)
lemma queryAmplifiedOutput_value (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) :
    (queryAmplifiedOutput n hn r O N L δ bits).1=canonicalAmplifiedOutput n hn r O N L δ bits := by
  simp only [queryAmplifiedOutput,canonicalAmplifiedOutput,queryFairOutput_value]
lemma queryAmplifiedOutput_queries (n : ℕ) (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (δ : ℚ) (bits : Fin (repetitionCount δ) → FairBank n N L) :
    (queryAmplifiedOutput n hn r O N L δ bits).2≤repetitionCount δ*oracleQueryBound n N L := by
  dsimp only [queryAmplifiedOutput]
  apply le_trans (Finset.sum_le_sum (fun i _ => queryFairOutput_queries n hn r O N L (bits i)))
  simp
noncomputable def queryBoundedOutput (n r : ℕ) (O : IndependenceOracle n)
    (ε δ : ℚ) (bits : FPRASBank n ε δ) : ℚ × ℕ :=
  if hn : 0<n then queryAmplifiedOutput n hn r O
    (sampleCount n (annealLength n (accuracyExponent ε)) ε) (annealLength n (accuracyExponent ε)) δ bits
  else (1,0)
lemma queryBoundedOutput_value (n r : ℕ) (O : IndependenceOracle n)
    (ε δ : ℚ) (bits : FPRASBank n ε δ) :
    (queryBoundedOutput n r O ε δ bits).1=canonicalBoundedOutput n r O ε δ bits := by
  unfold queryBoundedOutput canonicalBoundedOutput
  split_ifs
  · exact queryAmplifiedOutput_value n _ r O _ _ δ bits
  · rfl
lemma queryBoundedOutput_queries (n r : ℕ) (O : IndependenceOracle n)
    (ε δ : ℚ) (bits : FPRASBank n ε δ) :
    (queryBoundedOutput n r O ε δ bits).2≤10^31*(bitResourceParameter n ε δ)^30 := by
  unfold queryBoundedOutput
  split_ifs
  · exact (queryAmplifiedOutput_queries n _ r O _ _ δ bits).trans (allQueries_polynomial n ε δ)
  · simp
noncomputable def paddedQueryOutput (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) (bits : BitWord B) : ℚ × ℕ :=
  queryBoundedOutput n r O ε δ (bankWordEquiv n ε δ (bitPrefix _ B hB bits))
lemma paddedQueryOutput_value (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) (bits : BitWord B) :
    (paddedQueryOutput n r O ε δ B hB bits).1=paddedFPRASOutput n r O ε δ B hB bits :=
  queryBoundedOutput_value n r O ε δ _

theorem query_fair_experiment (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ)
    (B : ℕ) (hB : fairBitCount n ε δ≤B) :
    (∀ bits : BitWord B,
      let out := paddedQueryOutput n r O ε δ B hB bits
      0≤out.1 ∧ (commonBaseCount M₁ M₂=0 → out.1=0) ∧
        out.2≤10^31*(bitResourceParameter n ε δ)^30) ∧
    (1-δ)*(2:ℚ)^B≤(Nat.card {bits : BitWord B //
      relativeAccuracy ε (commonBaseCount M₁ M₂) (paddedQueryOutput n r O ε δ B hB bits).1}:ℚ) := by
  have hp := padded_fair_experiment n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ ε δ hε0 hε1 hδ B hB
  constructor
  · intro bits
    refine ⟨?_,?_,queryBoundedOutput_queries n r O ε δ _⟩
    · rw [paddedQueryOutput_value]; exact (hp.1 bits).1
    · rw [paddedQueryOutput_value]; exact (hp.1 bits).2
  · simp only [paddedQueryOutput_value]
    exact hp.2

section

variable {k n : ℕ}
def workConfig (R : Fin (k+8) → List Bool) (pc : Fin 6) (q c : ℕ) : MachineConfig k 5 :=
  ⟨R,pc,none,q,c⟩
def pairRegisters (R : Fin (k+8) → List Bool) (a b : Fin (k+8)) (xs ys : List Bool) :=
  Function.update (Function.update R a xs) b ys
lemma pairRegisters_a (R : Fin (k+8) → List Bool) (a b : Fin (k+8)) (h : a≠b)
    (xs ys : List Bool) : pairRegisters R a b xs ys a=xs := by simp [pairRegisters,h]
lemma pairRegisters_b (R : Fin (k+8) → List Bool) (a b : Fin (k+8))
    (xs ys : List Bool) : pairRegisters R a b xs ys b=ys := by simp [pairRegisters]
lemma pairRegisters_update_a (R : Fin (k+8) → List Bool) (a b : Fin (k+8)) (h : a≠b)
    (xs ys zs : List Bool) : Function.update (pairRegisters R a b xs ys) a zs =pairRegisters R a b zs ys := by
  funext i
  by_cases ha : i=a
  · subst i; simp [pairRegisters,h]
  · by_cases hb : i=b
    · subst i; simp [pairRegisters,ha]
    · simp [pairRegisters,ha,hb]
lemma pairRegisters_update_b (R : Fin (k+8) → List Bool) (a b : Fin (k+8))
    (xs ys zs : List Bool) : Function.update (pairRegisters R a b xs ys) b zs =pairRegisters R a b xs zs := by
  simp [pairRegisters]
lemma execution_add {s : ℕ} (P : Program k s) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (t u : ℕ) :
    execution P O c bits (t+u)=execution P O (execution P O c bits t) (fun i => bits (t+i)) u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change machineStep P O (bits (t+u)) (execution P O c bits (t+u))=
      machineStep P O (bits (t+u)) (execution P O (execution P O c bits t) (fun i => bits (t+i)) u)
    rw [ih]
def incrementProgram (a b : Fin (k+8)) : Program k 5 := fun pc =>
  match pc.val with
  | 0 => .pop a 1 1 2
  | 1 => .push a true 3
  | 2 => .push b false 0
  | 3 => .pop b 5 4 4
  | 4 => .push a false 3
  | _ => .halt
def leadingOnes : List Bool → ℕ
  | [] => 0
  | false::_ => 0
  | true::xs => leadingOnes xs+1
def carryTail : List Bool → List Bool
  | [] => [true]
  | false::xs => true::xs
  | true::xs => carryTail xs
lemma leadingOnes_le (xs : List Bool) : leadingOnes xs≤xs.length := by
  induction xs with
  | nil => simp [leadingOnes]
  | cons b xs ih => cases b <;> simp [leadingOnes,List.length_cons] ; omega
lemma replicate_append_false (m : ℕ) (xs : List Bool) :
    List.replicate m false ++ false::xs=List.replicate (m+1) false++xs := by
  rw [List.replicate_succ']; simp
lemma increment_carry (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (incrementProgram a b) O (workConfig (pairRegisters R a b xs ys) 0 q c) bits
      (2*leadingOnes xs+2)=
    workConfig (pairRegisters R a b (carryTail xs) (List.replicate (leadingOnes xs) false++ys))
      3 q (c+2*leadingOnes xs+2) := by
  induction xs generalizing ys c bits with
  | nil =>
    simp [leadingOnes,carryTail,execution,machineStep,incrementProgram,workConfig,
      pairRegisters_a _ _ _ hab,pairRegisters_update_a _ _ _ hab]
  | cons x xs ih =>
    cases x with
    | false =>
      simp [leadingOnes,carryTail,execution,machineStep,incrementProgram,workConfig,
        pairRegisters_a _ _ _ hab,pairRegisters_update_a _ _ _ hab]
    | true =>
      have ht : execution (incrementProgram a b) O (workConfig (pairRegisters R a b (true::xs) ys) 0 q c) bits 2 =
          workConfig (pairRegisters R a b xs (false::ys)) 0 q (c+2) := by
        simp [execution,machineStep,incrementProgram,workConfig,
          pairRegisters_a _ _ _ hab,pairRegisters_b,pairRegisters_update_a _ _ _ hab,pairRegisters_update_b]
      rw [leadingOnes,show 2*(leadingOnes xs+1)+2=2+(2*leadingOnes xs+2) by omega,execution_add,ht,ih]
      simp only [carryTail,replicate_append_false]
      congr 1 ; omega
lemma increment_restore (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (m : ℕ) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (incrementProgram a b) O (workConfig (pairRegisters R a b xs (List.replicate m false)) 3 q c) bits
      (2*m+1)=workConfig (pairRegisters R a b (List.replicate m false++xs) []) 5 q (c+2*m+1) := by
  induction m generalizing xs c bits with
  | zero =>
    simp [execution,machineStep,incrementProgram,workConfig,pairRegisters_b]
  | succ m ih =>
    have ht : execution (incrementProgram a b) O
        (workConfig (pairRegisters R a b xs (List.replicate (m+1) false)) 3 q c) bits 2 =
        workConfig (pairRegisters R a b (false::xs) (List.replicate m false)) 3 q (c+2) := by
      simp [execution,machineStep,incrementProgram,workConfig,List.replicate_succ,
        pairRegisters_b,pairRegisters_a _ _ _ hab,pairRegisters_update_b,pairRegisters_update_a _ _ _ hab]
    rw [show 2*(m+1)+1=2+(2*m+1) by omega,execution_add,ht,ih,replicate_append_false]
    congr 1 ; omega
def incrementBits (xs : List Bool) : List Bool := List.replicate (leadingOnes xs) false ++ carryTail xs
lemma incrementBits_correct (xs : List Bool) : binaryValue (incrementBits xs)=binaryValue xs+1 := by
  induction xs with
  | nil => simp [incrementBits,leadingOnes,carryTail,binaryValue]
  | cons x xs ih =>
    cases x with
    | false => simp [incrementBits,leadingOnes,carryTail,binaryValue,Nat.add_comm]
    | true =>
      have he : incrementBits (true::xs)=false::incrementBits xs := by simp [incrementBits,leadingOnes,carryTail,List.replicate_succ]
      rw [he,binaryValue,binaryValue,ih]
      simp; omega

theorem increment_block (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (incrementProgram a b) O (workConfig (pairRegisters R a b xs []) 0 q c) bits
      (4*leadingOnes xs+3)=
      workConfig (pairRegisters R a b (incrementBits xs) []) 5 q (c+4*leadingOnes xs+3) ∧
    4*leadingOnes xs+3≤4*xs.length+3 ∧ binaryValue (incrementBits xs)=binaryValue xs+1 := by
  refine ⟨?_,by have h := leadingOnes_le xs; omega,incrementBits_correct xs⟩
  rw [show 4*leadingOnes xs+3=(2*leadingOnes xs+2)+(2*leadingOnes xs+1) by omega,execution_add,
    increment_carry a b hab]
  simp only [List.append_nil]
  rw [increment_restore a b hab]
  simp only [incrementBits]
  congr 1 ; omega

end

section

variable {k s t n : ℕ}
def Instruction.relabel (e : Fin (s+1) → Fin (t+1)) : Instruction k s → Instruction k t
  | .push i b j => .push i b (e j)
  | .pop i x y z => .pop i (e x) (e y) (e z)
  | .coin x y => .coin (e x) (e y)
  | .query w i x y => .query w i (e x) (e y)
  | .halt => .halt
def relabelConfig (e : Fin (s+1) → Fin (t+1)) (c : MachineConfig k s) : MachineConfig k t :=
  ⟨c.registers,e c.control,c.output,c.oracleCalls,c.bitOperations⟩
lemma machineStep_relabel (P : Program k s) (Q : Program k t) (e : Fin (s+1) → Fin (t+1))
    (O : IndependenceOracle n) (b : Bool) (c : MachineConfig k s)
    (h : Q (e c.control)=(P c.control).relabel e) :
    machineStep Q O b (relabelConfig e c)=relabelConfig e (machineStep P O b c) := by
  cases hc : c.output with
  | some z => simp [machineStep,relabelConfig,hc]
  | none =>
    cases hp : P c.control with
    | push i b j => simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel]
    | pop i x y z =>
      cases hl : c.registers i with
      | nil => simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel,hl]
      | cons a l => cases a <;> simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel,hl]
    | coin x y => cases b <;> simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel]
    | query w i x y =>
      by_cases hl : (c.registers i).length=n
      · simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel,hl,apply_ite]
      · simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel,hl]
    | halt => simp [machineStep,relabelConfig,hc,h,hp,Instruction.relabel]
lemma machineStep_none_pre (P : Program k s) (O : IndependenceOracle n) (b : Bool) (c : MachineConfig k s)
    (h : (machineStep P O b c).output=none) : c.output=none := by
  cases hc : c.output with
  | none => rfl
  | some z => simp [machineStep,hc] at h
lemma machineStep_none_not_halt (P : Program k s) (O : IndependenceOracle n) (b : Bool) (c : MachineConfig k s)
    (h : (machineStep P O b c).output=none) : P c.control≠.halt := by
  have hc := machineStep_none_pre P O b c h
  intro hh
  simp [machineStep,hc,hh] at h
lemma execution_relabel (P : Program k s) (Q : Program k t) (e : Fin (s+1) → Fin (t+1))
    (h : ∀ i,Q (e i)=(P i).relabel e) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ) :
    execution Q O (relabelConfig e c) bits u=relabelConfig e (execution P O c bits u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp only [execution,ih]
    exact machineStep_relabel P Q e O _ _ (h _)
lemma execution_relabel_before_halt (P : Program k s) (Q : Program k t)
    (e : Fin (s+1) → Fin (t+1)) (exit : Fin (s+1)) (hexit : P exit=.halt)
    (h : ∀ i,i≠exit → Q (e i)=(P i).relabel e) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ)
    (hu : (execution P O c bits u).output=none) :
    execution Q O (relabelConfig e c) bits u=relabelConfig e (execution P O c bits u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hn := machineStep_none_pre P O (bits u) (execution P O c bits u) hu
    have hh := machineStep_none_not_halt P O (bits u) (execution P O c bits u) hu
    have he : (execution P O c bits u).control≠exit := by intro he; rw [he,hexit] at hh; exact hh rfl
    simp only [execution,ih hn]
    exact machineStep_relabel P Q e O _ _ (h _ he)
def firstLabel (s t : ℕ) (i : Fin (s+1)) : Fin (s+t+1) := ⟨i.val,by omega⟩
def secondLabel (s t : ℕ) (i : Fin (t+1)) : Fin (s+t+1) := ⟨s+i.val,by omega⟩
def lastLabel (s : ℕ) : Fin (s+1) := ⟨s,by omega⟩

def concatProgram (P : Program k s) (Q : Program k t) : Program k (s+t) := fun i =>
  if hi : i.val<s then (P ⟨i.val,by omega⟩).relabel (firstLabel s t)
  else (Q ⟨i.val-s,by omega⟩).relabel (secondLabel s t)
lemma concatProgram_first (P : Program k s) (Q : Program k t) (i : Fin (s+1)) (hi : i≠lastLabel s) :
    concatProgram P Q (firstLabel s t i)=(P i).relabel (firstLabel s t) := by
  have hil : i.val<s := by
    have hh : i.val≠s := by intro he; apply hi; exact Fin.ext he
    omega
  simp [concatProgram,firstLabel,hil]
lemma concatProgram_second (P : Program k s) (Q : Program k t) (i : Fin (t+1)) :
    concatProgram P Q (secondLabel s t i)=(Q i).relabel (secondLabel s t) := by
  simp [concatProgram,secondLabel,show ¬s+i.val<s by omega]
lemma concat_first_run (P : Program k s) (Q : Program k t) (hexit : P (lastLabel s)=.halt)
    (O : IndependenceOracle n) (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ)
    (hu : (execution P O c bits u).output=none) :
    execution (concatProgram P Q) O (relabelConfig (firstLabel s t) c) bits u=
      relabelConfig (firstLabel s t) (execution P O c bits u) :=
  execution_relabel_before_halt P _ _ _ hexit (concatProgram_first P Q) O c bits u hu
lemma concat_second_run (P : Program k s) (Q : Program k t)
    (O : IndependenceOracle n) (c : MachineConfig k t) (bits : ℕ → Bool) (u : ℕ) :
    execution (concatProgram P Q) O (relabelConfig (secondLabel s t) c) bits u=
      relabelConfig (secondLabel s t) (execution Q O c bits u) :=
  execution_relabel Q _ _ (concatProgram_second P Q) O c bits u

def restartControl (c : MachineConfig k s) (j : Fin (t+1)) : MachineConfig k t :=
  ⟨c.registers,j,c.output,c.oracleCalls,c.bitOperations⟩
lemma link_exit (c : MachineConfig k s) (hc : c.control=lastLabel s) :
    relabelConfig (firstLabel s t) c=relabelConfig (secondLabel s t) (restartControl c 0) := by
  cases c
  simp_all [relabelConfig,firstLabel,secondLabel,restartControl,lastLabel]

theorem concat_run (P : Program k s) (Q : Program k t) (hexit : P (lastLabel s)=.halt)
    (O : IndependenceOracle n) (c : MachineConfig k s) (bits : ℕ → Bool) (u v : ℕ)
    (hu : (execution P O c bits u).output=none)
    (hc : (execution P O c bits u).control=lastLabel s) :
    execution (concatProgram P Q) O (relabelConfig (firstLabel s t) c) bits (u+v)=
      relabelConfig (secondLabel s t)
        (execution Q O (restartControl (execution P O c bits u) 0) (fun i => bits (u+i)) v) := by
  rw [execution_add,concat_first_run P Q hexit O c bits u hu,link_exit _ hc,
    concat_second_run]

end

section
variable {k n : ℕ}
def tripleRegisters (R : Fin (k+8) → List Bool) (a b d : Fin (k+8)) (xs ys zs : List Bool) :=
  Function.update (pairRegisters R a b xs ys) d zs
lemma tripleRegisters_a (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hab : a≠b) (had : a≠d) (xs ys zs : List Bool) : tripleRegisters R a b d xs ys zs a=xs := by
  simp [tripleRegisters,pairRegisters,hab,had]
lemma tripleRegisters_b (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hbd : b≠d) (xs ys zs : List Bool) : tripleRegisters R a b d xs ys zs b=ys := by
  simp [tripleRegisters,pairRegisters,hbd]
lemma tripleRegisters_d (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (xs ys zs : List Bool) : tripleRegisters R a b d xs ys zs d=zs := by
  simp [tripleRegisters]
lemma tripleRegisters_update_a (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hab : a≠b) (had : a≠d) (xs ys zs ws : List Bool) :
    Function.update (tripleRegisters R a b d xs ys zs) a ws=tripleRegisters R a b d ws ys zs := by
  funext i
  by_cases ha : i=a
  · subst i; simp [tripleRegisters,pairRegisters,hab,had]
  · by_cases hb : i=b
    · subst i; by_cases hbd : b=d <;> simp [tripleRegisters,pairRegisters,ha,hbd,Ne.symm had]
    · by_cases hd : i=d
      · subst i; simp [tripleRegisters,pairRegisters,ha]
      · simp [tripleRegisters,pairRegisters,ha,hb,hd]
lemma tripleRegisters_update_b (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hbd : b≠d) (xs ys zs ws : List Bool) :
    Function.update (tripleRegisters R a b d xs ys zs) b ws=tripleRegisters R a b d xs ws zs := by
  funext i
  by_cases hb : i=b
  · subst i; simp [tripleRegisters,pairRegisters,hbd]
  · by_cases hd : i=d
    · subst i; simp [tripleRegisters,pairRegisters,hb]
    · simp [tripleRegisters,pairRegisters,hb,hd]
lemma tripleRegisters_update_d (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (xs ys zs ws : List Bool) :
    Function.update (tripleRegisters R a b d xs ys zs) d ws=tripleRegisters R a b d xs ys ws := by
  simp [tripleRegisters]
def copyConfig (R : Fin (k+8) → List Bool) (pc : Fin 9) (q c : ℕ) : MachineConfig k 8 :=
  ⟨R,pc,none,q,c⟩
def copyProgram (a b d : Fin (k+8)) : Program k 8 := fun pc =>
  match pc.val with
  | 0 => .pop a 3 1 2
  | 1 => .push b false 0
  | 2 => .push b true 0
  | 3 => .pop b 8 4 5
  | 4 => .push a false 6
  | 5 => .push a true 7
  | 6 => .push d false 3
  | 7 => .push d true 3
  | _ => .halt
lemma copy_scan (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (copyProgram a b d) O (copyConfig (tripleRegisters R a b d xs ys zs) 0 q c) bits
      (2*xs.length+1)=copyConfig (tripleRegisters R a b d [] (xs.reverse++ys) zs) 3 q (c+2*xs.length+1) := by
  induction xs generalizing ys c bits with
  | nil => simp [execution,machineStep,copyProgram,copyConfig,tripleRegisters_a _ _ _ _ hab had]
  | cons x xs ih =>
    have ht : execution (copyProgram a b d) O (copyConfig (tripleRegisters R a b d (x::xs) ys zs) 0 q c) bits 2=
        copyConfig (tripleRegisters R a b d xs (x::ys) zs) 0 q (c+2) := by
      cases x <;> simp [execution,machineStep,copyProgram,copyConfig,tripleRegisters_a _ _ _ _ hab had,
        tripleRegisters_b _ _ _ _ hbd,tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_b _ _ _ _ hbd]
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega
lemma copy_restore (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (copyProgram a b d) O (copyConfig (tripleRegisters R a b d xs ys zs) 3 q c) bits
      (3*ys.length+1)=copyConfig (tripleRegisters R a b d (ys.reverse++xs) [] (ys.reverse++zs)) 8 q (c+3*ys.length+1) := by
  induction ys generalizing xs zs c bits with
  | nil => simp [execution,machineStep,copyProgram,copyConfig,tripleRegisters_b _ _ _ _ hbd]
  | cons y ys ih =>
    have ht : execution (copyProgram a b d) O (copyConfig (tripleRegisters R a b d xs (y::ys) zs) 3 q c) bits 3=
        copyConfig (tripleRegisters R a b d (y::xs) ys (y::zs)) 3 q (c+3) := by
      cases y <;> simp [execution,machineStep,copyProgram,copyConfig,tripleRegisters_a _ _ _ _ hab had,
        tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,tripleRegisters_update_a _ _ _ _ hab had,
        tripleRegisters_update_b _ _ _ _ hbd,tripleRegisters_update_d]
    rw [List.length_cons,show 3*(ys.length+1)+1=3+(3*ys.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega

theorem copy_block (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs zs : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (copyProgram a b d) O (copyConfig (tripleRegisters R a b d xs [] zs) 0 q c) bits
      (5*xs.length+2)=copyConfig (tripleRegisters R a b d xs [] (xs++zs)) 8 q (c+5*xs.length+2) := by
  rw [show 5*xs.length+2=(2*xs.length+1)+(3*xs.length+1) by omega,execution_add,
    copy_scan a b d hab had hbd]
  simp only [List.append_nil]
  rw [←List.length_reverse (as:=xs),copy_restore a b d hab had hbd]
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil]
  congr 1 ; omega

def sumDigit (x y c : Bool) : Bool := xor (xor x y) c
def sumCarry (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)
def addDigits (c : Bool) (xs ys : List Bool) : List Bool :=
  match xs,ys with
  | [],[] => if c then [true] else []
  | x::xs,[] => sumDigit x false c :: addDigits (sumCarry x false c) xs []
  | [],y::ys => sumDigit false y c :: addDigits (sumCarry false y c) [] ys
  | x::xs,y::ys => sumDigit x y c :: addDigits (sumCarry x y c) xs ys
termination_by xs.length+ys.length
def addCost (c : Bool) (xs ys : List Bool) : ℕ :=
  match xs,ys with
  | [],[] => if c then 3 else 2
  | x::xs,[] => 3+addCost (sumCarry x false c) xs []
  | [],y::ys => 3+addCost (sumCarry false y c) [] ys
  | x::xs,y::ys => 3+addCost (sumCarry x y c) xs ys
termination_by xs.length+ys.length
lemma addDigits_value (c : Bool) (xs ys : List Bool) :
    binaryValue (addDigits c xs ys)=binaryValue xs+binaryValue ys+(if c then 1 else 0) := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addDigits,binaryValue]
    | cons y ys ih =>
      simp only [addDigits,binaryValue,ih]
      cases y <;> cases c <;> simp [sumDigit,sumCarry] <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [addDigits,binaryValue,ih]
      cases x <;> cases c <;> simp [sumDigit,sumCarry] <;> omega
    | cons y ys =>
      simp only [addDigits,binaryValue,ih]
      cases x <;> cases y <;> cases c <;> simp [sumDigit,sumCarry] <;> omega
lemma addDigits_length_cost (c : Bool) (xs ys : List Bool) :
    (addDigits c xs ys).length≤xs.length+ys.length+1 ∧
      addCost c xs ys≤3*(xs.length+ys.length)+3 := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addDigits,addCost]
    | cons y ys ih =>
      have hi := ih (sumCarry false y c)
      simp only [addDigits,addCost,List.length_cons,List.length_nil] at *
      constructor <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hi := ih (sumCarry x false c) []
      simp only [addDigits,addCost,List.length_cons,List.length_nil] at *
      constructor <;> omega
    | cons y ys =>
      have hi := ih (sumCarry x y c) ys
      simp only [addDigits,addCost,List.length_cons] at *
      constructor <;> omega

def addConfig (R : Fin (k+8) → List Bool) (pc : Fin 17) (q c : ℕ) : MachineConfig k 16 :=
  ⟨R,pc,none,q,c⟩
def addProgram (a b d : Fin (k+8)) : Program k 16 := fun pc =>
  match pc.val with
  | 0 => .pop a 2 3 4
  | 1 => .pop a 5 6 7
  | 2 => .pop b 12 8 9
  | 3 => .pop b 8 8 9
  | 4 => .pop b 9 9 10
  | 5 => .pop b 13 9 10
  | 6 => .pop b 9 9 10
  | 7 => .pop b 10 10 11
  | 8 => .push d false 0
  | 9 => .push d true 0
  | 10 => .push d false 1
  | 11 => .push d true 1
  | 12 => .pop d 16 14 15
  | 13 => .push d true 12
  | 14 => .push a false 12
  | 15 => .push a true 12
  | _ => .halt
lemma add_build (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (carry : Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (addProgram a b d) O
      (addConfig (tripleRegisters R a b d xs ys zs) (if carry then 1 else 0) q c) bits
      (addCost carry xs ys)=addConfig
        (tripleRegisters R a b d [] [] ((addDigits carry xs ys).reverse++zs)) 12 q (c+addCost carry xs ys) := by
  induction xs generalizing ys zs carry c bits with
  | nil =>
    induction ys generalizing zs carry c bits with
    | nil =>
      cases carry <;> simp [addCost,addDigits,execution,machineStep,addProgram,addConfig,
        tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
        tripleRegisters_update_d]
    | cons y ys ih =>
      have ht : execution (addProgram a b d) O
          (addConfig (tripleRegisters R a b d [] (y::ys) zs) (if carry then 1 else 0) q c) bits 3=
          addConfig (tripleRegisters R a b d [] ys (sumDigit false y carry::zs))
            (if sumCarry false y carry then 1 else 0) q (c+3) := by
        cases y <;> cases carry <;> simp [execution,machineStep,addProgram,addConfig,sumDigit,sumCarry,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_b _ _ _ _ hbd,tripleRegisters_update_d]
      rw [addCost,execution_add,ht,ih]
      simp only [addDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ht : execution (addProgram a b d) O
          (addConfig (tripleRegisters R a b d (x::xs) [] zs) (if carry then 1 else 0) q c) bits 3=
          addConfig (tripleRegisters R a b d xs [] (sumDigit x false carry::zs))
            (if sumCarry x false carry then 1 else 0) q (c+3) := by
        cases x <;> cases carry <;> simp [execution,machineStep,addProgram,addConfig,sumDigit,sumCarry,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_d]
      rw [addCost,execution_add,ht,ih]
      simp only [addDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
    | cons y ys =>
      have ht : execution (addProgram a b d) O
          (addConfig (tripleRegisters R a b d (x::xs) (y::ys) zs) (if carry then 1 else 0) q c) bits 3=
          addConfig (tripleRegisters R a b d xs ys (sumDigit x y carry::zs))
            (if sumCarry x y carry then 1 else 0) q (c+3) := by
        cases x <;> cases y <;> cases carry <;> simp [execution,machineStep,addProgram,addConfig,sumDigit,sumCarry,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_b _ _ _ _ hbd,
          tripleRegisters_update_d]
      rw [addCost,execution_add,ht,ih]
      simp only [addDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
lemma add_restore (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (_ : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (addProgram a b d) O (addConfig (tripleRegisters R a b d xs ys zs) 12 q c) bits
      (2*zs.length+1)=addConfig (tripleRegisters R a b d (zs.reverse++xs) ys []) 16 q (c+2*zs.length+1) := by
  induction zs generalizing xs c bits with
  | nil => simp [execution,machineStep,addProgram,addConfig,tripleRegisters_d]
  | cons z zs ih =>
    have ht : execution (addProgram a b d) O (addConfig (tripleRegisters R a b d xs ys (z::zs)) 12 q c) bits 2=
        addConfig (tripleRegisters R a b d (z::xs) ys zs) 12 q (c+2) := by
      cases z <;> simp [execution,machineStep,addProgram,addConfig,tripleRegisters_a _ _ _ _ hab had,
        tripleRegisters_d,tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_d]
    rw [List.length_cons,show 2*(zs.length+1)+1=2+(2*zs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega

theorem addition_block (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    let z := addDigits false xs ys
    let t := addCost false xs ys+2*z.length+1
    binaryValue z=binaryValue xs+binaryValue ys ∧ t≤5*(xs.length+ys.length)+6 ∧
      execution (addProgram a b d) O (addConfig (tripleRegisters R a b d xs ys []) 0 q c) bits t=
        addConfig (tripleRegisters R a b d z [] []) 16 q (c+t) := by
  dsimp only
  refine ⟨by simpa using addDigits_value false xs ys,?_,?_⟩
  · have h := addDigits_length_cost false xs ys
    omega
  · rw [show addCost false xs ys+2*(addDigits false xs ys).length+1=
        addCost false xs ys+(2*(addDigits false xs ys).length+1) by omega,execution_add]
    rw [show (0 : Fin 17)=(if false then 1 else 0) by rfl,add_build a b d hab had hbd]
    simp only [List.append_nil]
    rw [←List.length_reverse (as:=addDigits false xs ys),add_restore a b d hab had hbd]
    simp only [List.reverse_reverse,List.length_reverse,List.append_nil]
    congr 1 ; omega

lemma addDigits_length_max (c : Bool) (xs ys : List Bool) :
    (addDigits c xs ys).length≤ max xs.length ys.length+1 := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [addDigits]
    | cons y ys ih =>
      have h := ih (sumCarry false y c)
      simp only [addDigits,List.length_cons,List.length_nil,Nat.zero_max] at *
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := ih (sumCarry x false c) []
      simp only [addDigits,List.length_cons,List.length_nil,Nat.max_zero] at *
      omega
    | cons y ys =>
      have h := ih (sumCarry x y c) ys
      simp only [addDigits,List.length_cons] at *
      omega

lemma workReg_ne {a b : ℕ} (ha : a<k+8) (hb : b<k+8) (hne : a≠b) :
    Fin.ofNat (k+8) a≠Fin.ofNat (k+8) b := by
  intro h
  have hh := congrArg Fin.val h
  change a%(k+8)=b%(k+8) at hh
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at hh
  exact hne hh
@[simp] lemma workReg_ne01 : (0 : Fin (k+8))≠1 := workReg_ne (a:=0) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne02 : (0 : Fin (k+8))≠2 := workReg_ne (a:=0) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne03 : (0 : Fin (k+8))≠3 := workReg_ne (a:=0) (b:=3) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne04 : (0 : Fin (k+8))≠4 := workReg_ne (a:=0) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne10 : (1 : Fin (k+8))≠0 := workReg_ne (a:=1) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne12 : (1 : Fin (k+8))≠2 := workReg_ne (a:=1) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne13 : (1 : Fin (k+8))≠3 := workReg_ne (a:=1) (b:=3) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne14 : (1 : Fin (k+8))≠4 := workReg_ne (a:=1) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne20 : (2 : Fin (k+8))≠0 := workReg_ne (a:=2) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne21 : (2 : Fin (k+8))≠1 := workReg_ne (a:=2) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne23 : (2 : Fin (k+8))≠3 := workReg_ne (a:=2) (b:=3) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne24 : (2 : Fin (k+8))≠4 := workReg_ne (a:=2) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne30 : (3 : Fin (k+8))≠0 := workReg_ne (a:=3) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne31 : (3 : Fin (k+8))≠1 := workReg_ne (a:=3) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne32 : (3 : Fin (k+8))≠2 := workReg_ne (a:=3) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne34 : (3 : Fin (k+8))≠4 := workReg_ne (a:=3) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne40 : (4 : Fin (k+8))≠0 := workReg_ne (a:=4) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne41 : (4 : Fin (k+8))≠1 := workReg_ne (a:=4) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne42 : (4 : Fin (k+8))≠2 := workReg_ne (a:=4) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne43 : (4 : Fin (k+8))≠3 := workReg_ne (a:=4) (b:=3) (by omega) (by omega) (by omega)

def mulRegisters (R : Fin (k+8) → List Bool) (xs ys zs ws : List Bool) : Fin (k+8) → List Bool :=
  fun i => if i=0 then xs else if i=1 then ys else if i=2 then zs
    else if i=3 then [] else if i=4 then ws else R i
lemma mulRegisters_copy_in (R : Fin (k+8) → List Bool) (xs ys zs : List Bool) :
    tripleRegisters (mulRegisters R xs ys zs []) 0 3 4 xs [] []=mulRegisters R xs ys zs [] := by
  funext i
  by_cases h0 : i=0 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,mulRegisters]
lemma mulRegisters_copy_out (R : Fin (k+8) → List Bool) (xs ys zs : List Bool) :
    tripleRegisters (mulRegisters R xs ys zs []) 0 3 4 xs [] xs=mulRegisters R xs ys zs xs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,mulRegisters]
lemma mulRegisters_add_in (R : Fin (k+8) → List Bool) (xs ys zs : List Bool) :
    tripleRegisters (mulRegisters R xs ys zs xs) 2 4 3 zs xs []=mulRegisters R xs ys zs xs := by
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,mulRegisters]
lemma mulRegisters_add_out (R : Fin (k+8) → List Bool) (xs ys zs us : List Bool) :
    tripleRegisters (mulRegisters R xs ys zs xs) 2 4 3 us [] []=mulRegisters R xs ys us [] := by
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,mulRegisters]
lemma mulRegisters_update0 (R : Fin (k+8) → List Bool) (xs ys zs ws us : List Bool) :
    Function.update (mulRegisters R xs ys zs ws) 0 us=mulRegisters R us ys zs ws := by
  funext i
  by_cases h0 : i=0 <;> simp [mulRegisters,h0]
lemma mulRegisters_update1 (R : Fin (k+8) → List Bool) (xs ys zs ws us : List Bool) :
    Function.update (mulRegisters R xs ys zs ws) 1 us=mulRegisters R xs us zs ws := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp_all [mulRegisters]

def mulBody : Program k 24 := concatProgram (copyProgram 0 3 4) (addProgram 2 4 3)
def mulBodyConfig (R : Fin (k+8) → List Bool) (pc : Fin 25) (q c : ℕ) : MachineConfig k 24 :=
  ⟨R,pc,none,q,c⟩
def mulBodyCost (xs zs : List Bool) : ℕ :=
  (5*xs.length+2)+(addCost false zs xs+2*(addDigits false zs xs).length+1)
lemma mulBody_exit : (mulBody : Program k 24) (lastLabel 24)=.halt := by
  simp [mulBody,concatProgram,lastLabel,addProgram,Instruction.relabel]
lemma mulBody_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution mulBody O (mulBodyConfig (mulRegisters R xs ys zs []) 0 q c) bits (mulBodyCost xs zs)=
      mulBodyConfig (mulRegisters R xs ys (addDigits false zs xs) []) 24 q (c+mulBodyCost xs zs) := by
  have hc := copy_block (k:=k) (0 : Fin (k+8)) 3 4 (by simp) (by simp) (by simp)
    O (mulRegisters R xs ys zs []) xs [] q c bits
  simp only [List.append_nil,mulRegisters_copy_in,mulRegisters_copy_out] at hc
  have ha := (addition_block (k:=k) (2 : Fin (k+8)) 4 3 (by simp) (by simp) (by simp)
    O (mulRegisters R xs ys zs xs) zs xs q (c+(5*xs.length+2))
      (fun i => bits (5*xs.length+2+i))).2.2
  simp only [mulRegisters_add_in,mulRegisters_add_out] at ha
  have hh := concat_run (copyProgram (k:=k) 0 3 4) (addProgram 2 4 3)
    (by rfl) O (copyConfig (mulRegisters R xs ys zs []) 0 q c) bits (5*xs.length+2)
      (addCost false zs xs+2*(addDigits false zs xs).length+1)
      (by rw [hc]; rfl) (by rw [hc]; rfl)
  rw [hc] at hh
  have hre : restartControl (copyConfig (mulRegisters R xs ys zs xs) 8 q (c+5*xs.length+2))
      (0 : Fin 17)=addConfig (mulRegisters R xs ys zs xs) 0 q (c+(5*xs.length+2)) := by
    simp [restartControl,copyConfig,addConfig,Nat.add_assoc]
  rw [hre,ha] at hh
  simpa [mulBody,mulBodyCost,mulBodyConfig,copyConfig,addConfig,relabelConfig,firstLabel,secondLabel,
    Nat.add_assoc] using hh
lemma mulBodyCost_bound (xs zs : List Bool) :
    mulBodyCost xs zs≤15*max xs.length zs.length+8 := by
  have h := addDigits_length_cost false zs xs
  unfold mulBodyCost
  have hx : xs.length≤ max xs.length zs.length := Nat.le_max_left _ _
  have hz : zs.length≤ max xs.length zs.length := Nat.le_max_right _ _
  omega

def mulBodyLabel (i : Fin 25) : Fin 27 := ⟨i.val+1,by omega⟩
def mulProgram : Program k 26 := fun i =>
  if hi : i.val=0 then .pop 1 26 25 1
  else if hj : i.val<25 then
    ((mulBody : Program k 24) ⟨i.val-1,by omega⟩).relabel mulBodyLabel
  else if i.val=25 then .push 0 false 0 else .halt
def mulConfig (R : Fin (k+8) → List Bool) (pc : Fin 27) (q c : ℕ) : MachineConfig k 26 :=
  ⟨R,pc,none,q,c⟩
lemma mulProgram_body (i : Fin 25) (hi : i≠lastLabel 24) :
    (mulProgram : Program k 26) (mulBodyLabel i)=((mulBody : Program k 24) i).relabel mulBodyLabel := by
  have h : i.val<24 := by
    have hh : i.val≠24 := by intro hh; apply hi; exact Fin.ext hh
    omega
  simp [mulProgram,mulBodyLabel,show i.val+1<25 by omega]
lemma mulProgram_body_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution mulProgram O (mulConfig (mulRegisters R xs ys zs []) 1 q c) bits (mulBodyCost xs zs)=
      mulConfig (mulRegisters R xs ys (addDigits false zs xs) []) 25 q (c+mulBodyCost xs zs) := by
  have h := execution_relabel_before_halt (mulBody : Program k 24) mulProgram mulBodyLabel
    (lastLabel 24) mulBody_exit mulProgram_body O
    (mulBodyConfig (mulRegisters R xs ys zs []) 0 q c) bits (mulBodyCost xs zs)
    (by rw [mulBody_run]; rfl)
  rw [mulBody_run] at h
  simpa [relabelConfig,mulBodyConfig,mulConfig,mulBodyLabel] using h

def mulDigits (xs ys zs : List Bool) : List Bool :=
  match ys with
  | [] => zs
  | bit::ys => mulDigits (false::xs) ys (if bit then addDigits false zs xs else zs)
def mulCost (xs ys zs : List Bool) : ℕ :=
  match ys with
  | [] => 1
  | bit::ys => 2+(if bit then mulBodyCost xs zs else 0)+
      mulCost (false::xs) ys (if bit then addDigits false zs xs else zs)
lemma mulDigits_value (xs ys zs : List Bool) :
    binaryValue (mulDigits xs ys zs)=binaryValue zs+binaryValue xs*binaryValue ys := by
  induction ys generalizing xs zs with
  | nil => simp [mulDigits,binaryValue]
  | cons bit ys ih =>
    simp only [mulDigits,ih]
    cases bit <;> simp [binaryValue,addDigits_value] <;> ring
lemma mulDigits_length (xs ys zs : List Bool) :
    (mulDigits xs ys zs).length≤ max xs.length zs.length+ys.length := by
  induction ys generalizing xs zs with
  | nil => simp [mulDigits]
  | cons bit ys ih =>
    have h1 := ih (false::xs) (if bit then addDigits false zs xs else zs)
    have h2 := addDigits_length_max false zs xs
    cases bit <;> simp only [mulDigits,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at * <;> omega
lemma mulCost_bound (xs ys zs : List Bool) :
    mulCost xs ys zs≤(15*(max xs.length zs.length+ys.length)+10)*ys.length+1 := by
  induction ys generalizing xs zs with
  | nil => simp [mulCost]
  | cons bit ys ih =>
    have h1 := ih (false::xs) (if bit then addDigits false zs xs else zs)
    have h2 := addDigits_length_max false zs xs
    have h3 := mulBodyCost_bound xs zs
    have hz : (if bit then addDigits false zs xs else zs).length≤ max xs.length zs.length+1 := by
      cases bit <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
    have hh : max (false::xs).length (if bit then addDigits false zs xs else zs).length≤
        max xs.length zs.length+1 := by simp only [List.length_cons]; omega
    have hm : (15*(max (false::xs).length (if bit then addDigits false zs xs else zs).length+ys.length)+10)*ys.length≤
        (15*(max xs.length zs.length+1+ys.length)+10)*ys.length :=
      Nat.mul_le_mul_right _ (by omega)
    cases bit <;> simp only [mulCost,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at * <;> nlinarith
lemma mul_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution mulProgram O (mulConfig (mulRegisters R xs ys zs []) 0 q c) bits (mulCost xs ys zs)=
      mulConfig (mulRegisters R (List.replicate ys.length false++xs) [] (mulDigits xs ys zs) [])
        26 q (c+mulCost xs ys zs) := by
  induction ys generalizing xs zs c bits with
  | nil => simp [mulCost,mulDigits,execution,machineStep,mulProgram,mulConfig,mulRegisters]
  | cons bit ys ih =>
    have hpop : execution mulProgram O (mulConfig (mulRegisters R xs (bit::ys) zs []) 0 q c) bits 1=
        mulConfig (mulRegisters R xs ys zs []) (if bit then 1 else 25) q (c+1) := by
      cases bit <;> simp [execution,machineStep,mulProgram,mulConfig,mulRegisters_update1,mulRegisters]
    have hshift (us : List Bool) (c' : ℕ) (bits' : ℕ → Bool) :
        execution mulProgram O (mulConfig (mulRegisters R xs ys us []) 25 q c') bits' 1=
          mulConfig (mulRegisters R (false::xs) ys us []) 0 q (c'+1) := by
      simp [execution,machineStep,mulProgram,mulConfig,mulRegisters_update0,mulRegisters]
    have hbody : execution mulProgram O (mulConfig (mulRegisters R xs (bit::ys) zs []) 0 q c) bits
        (2+(if bit then mulBodyCost xs zs else 0))=
        mulConfig (mulRegisters R (false::xs) ys (if bit then addDigits false zs xs else zs) []) 0 q
          (c+(2+(if bit then mulBodyCost xs zs else 0))) := by
      cases bit with
      | false =>
        simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
        rw [show 2=1+1 by rfl,execution_add,hpop]
        simp only [Bool.false_eq_true,ite_false]
        rw [hshift]
      | true =>
        simp only [ite_true]
        rw [show 2+mulBodyCost xs zs=1+(mulBodyCost xs zs+1) by omega,
          execution_add,hpop]
        simp only [ite_true]
        rw [execution_add,mulProgram_body_run,hshift]
        try (congr 1 ; omega)
    rw [mulCost,execution_add,hbody,ih]
    simp only [mulDigits,List.length_cons,List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
    congr 1 ; omega

theorem multiplication_block (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    let z := mulDigits xs ys []
    let t := mulCost xs ys []
    binaryValue z=binaryValue xs*binaryValue ys ∧
      t≤(15*(xs.length+ys.length)+10)*ys.length+1 ∧
      execution mulProgram O (mulConfig (mulRegisters R xs ys [] []) 0 q c) bits t=
        mulConfig (mulRegisters R (List.replicate ys.length false++xs) [] z []) 26 q (c+t) := by
  refine ⟨by simp [mulDigits_value,binaryValue],?_,mul_run O R xs ys [] q c bits⟩
  simpa using mulCost_bound xs ys []

def coinWord : ℕ → (ℕ → Bool) → List Bool
  | 0,_ => []
  | m+1,bits => bits 1::coinWord m (fun i => bits (3+i))
lemma coinWord_length (m : ℕ) (bits : ℕ → Bool) : (coinWord m bits).length=m := by
  induction m generalizing bits with
  | zero => rfl
  | succ m ih => simp [coinWord,ih]
lemma coinWord_ofFn (m : ℕ) (bits : ℕ → Bool) :
    coinWord m bits=List.ofFn (fun i : Fin m => bits (3*i.val+1)) := by
  induction m generalizing bits with
  | zero => simp [coinWord]
  | succ m ih =>
    rw [coinWord,ih,List.ofFn_succ]
    simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_add,Fin.val_succ]
    congr 2
    funext i
    congr 1 ; omega

def randomConfig (R : Fin (k+8) → List Bool) (pc : Fin 5) (q c : ℕ) : MachineConfig k 4 :=
  ⟨R,pc,none,q,c⟩
def randomProgram (counter dest : Fin (k+8)) : Program k 4 := fun pc =>
  match pc.val with
  | 0 => .pop counter 4 1 1
  | 1 => .coin 2 3
  | 2 => .push dest false 0
  | 3 => .push dest true 0
  | _ => .halt

theorem random_bank_block (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (randomProgram a b) O (randomConfig (pairRegisters R a b xs ys) 0 q c) bits (3*xs.length+1)=
      randomConfig (pairRegisters R a b [] ((coinWord xs.length bits).reverse++ys)) 4 q (c+3*xs.length+1) := by
  induction xs generalizing ys c bits with
  | nil => simp [execution,machineStep,randomProgram,randomConfig,pairRegisters_a _ _ _ hab,coinWord]
  | cons x xs ih =>
    have ht : execution (randomProgram a b) O (randomConfig (pairRegisters R a b (x::xs) ys) 0 q c) bits 3=
        randomConfig (pairRegisters R a b xs (bits 1::ys)) 0 q (c+3) := by
      cases x <;> cases hb : bits 1 <;>
        simp [execution,machineStep,randomProgram,randomConfig,pairRegisters_a _ _ _ hab,
          pairRegisters_b,pairRegisters_update_a _ _ _ hab,pairRegisters_update_b,hb]
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,execution_add,ht,ih]
    simp only [coinWord,List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega

end

lemma bitResourceParameter_le_target (n r : ℕ) (ε δ : ℚ) :
    bitResourceParameter n ε δ≤1+n+inputLength n r ε δ+⌈ε⁻¹⌉₊+Nat.clog 2 ⌈δ⁻¹⌉₊ := by
  unfold bitResourceParameter inputLength
  omega
lemma fairBitCount_le_target (n r : ℕ) (ε δ : ℚ) :
    fairBitCount n ε δ≤resourceBound (10^66) 73 n r ε δ := by
  have h := fairBitCount_polynomial n ε δ
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bitResourceParameter_le_target n r ε δ) _))
lemma queryCount_le_target (n r : ℕ) (ε δ : ℚ) :
    10^31*(bitResourceParameter n ε δ)^30≤resourceBound (10^66) 73 n r ε δ := by
  have ha := bitResourceParameter_le_target n r ε δ
  have hb : 1≤1+n+inputLength n r ε δ+⌈ε⁻¹⌉₊+Nat.clog 2 ⌈δ⁻¹⌉₊ := by omega
  unfold resourceBound
  apply Nat.mul_le_mul (by norm_num : (10:ℕ)^31≤10^66)
  exact (Nat.pow_le_pow_left ha 30).trans (Nat.pow_le_pow_right hb (by decide : 30≤73))

theorem query_experiment_target_scale (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ) :
    let B := resourceBound (10^66) 73 n r ε δ
    let out := paddedQueryOutput n r O ε δ B (fairBitCount_le_target n r ε δ)
    (∀ bits,0≤(out bits).1 ∧ (commonBaseCount M₁ M₂=0 → (out bits).1=0) ∧ (out bits).2≤B) ∧
      (1-δ)*(2:ℚ)^B≤(Nat.card {bits : BitWord B //
        relativeAccuracy ε (commonBaseCount M₁ M₂) (out bits).1}:ℚ) := by
  dsimp only
  have h := query_fair_experiment n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ ε δ hε0 hε1 hδ
    (resourceBound (10^66) 73 n r ε δ) (fairBitCount_le_target n r ε δ)
  refine ⟨?_,h.2⟩
  intro bits
  exact ⟨(h.1 bits).1,(h.1 bits).2.1,(h.1 bits).2.2.trans (queryCount_le_target n r ε δ)⟩

open scoped Classical
lemma uniformAverage_bitEmbedding (m B : ℕ) (f : Fin m → Fin B)
    (hf : Function.Injective f) (φ : BitWord m → ℝ) :
    uniformAverage (fun w : BitWord B => φ (fun i => w (f i)))=uniformAverage φ := by
  have hm : m≤B := by simpa using Fintype.card_le_of_injective f hf
  let g : Fin m → Fin B := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hm⟩
  have hg : Function.Injective g := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin B => x.val) h
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair g f hg hf
  let e : BitWord B ≃ BitWord B := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  have he (w : BitWord B) : (fun i => w (f i))=bitPrefix m B hm (e w) := by
    funext i
    change w (f i)=w (σ (g i))
    rw [hσ]
  simp_rw [he]
  rw [uniformAverage_equiv e (fun w => φ (bitPrefix m B hm w))]
  exact uniformAverage_bitPrefix m B hm φ

def clockPosition (start m B : ℕ) (h : start+3*m+1≤B) (i : Fin m) : Fin B :=
  ⟨start+3*i.val+1,by have hi:=i.isLt; omega⟩
lemma clockPosition_injective (start m B : ℕ) (h : start+3*m+1≤B) :
    Function.Injective (clockPosition start m B h) := by
  intro i j hij
  have hh := congrArg Fin.val hij
  dsimp only [clockPosition] at hh
  apply Fin.ext
  omega
def clockWord (start m B : ℕ) (h : start+3*m+1≤B) (w : BitWord B) : BitWord m :=
  fun i => w (clockPosition start m B h i)
lemma clockWord_law (start m B : ℕ) (h : start+3*m+1≤B) (φ : BitWord m → ℝ) :
    uniformAverage (fun w : BitWord B => φ (clockWord start m B h w))=uniformAverage φ :=
  uniformAverage_bitEmbedding m B _ (clockPosition_injective start m B h) φ
noncomputable def clockQueryOutput (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (start B : ℕ) (h : start+3*fairBitCount n ε δ+1≤B) (w : BitWord B) : ℚ × ℕ :=
  queryBoundedOutput n r O ε δ (bankWordEquiv n ε δ (clockWord start _ B h w))
lemma clockQueryOutput_value (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (start B : ℕ) (h : start+3*fairBitCount n ε δ+1≤B) (w : BitWord B) :
    (clockQueryOutput n r O ε δ start B h w).1=
      flatFPRASOutput n r O ε δ (clockWord start _ B h w) :=
  queryBoundedOutput_value n r O ε δ _
lemma clockQueryOutput_law (n r : ℕ) (O : IndependenceOracle n) (ε δ : ℚ)
    (start B : ℕ) (h : start+3*fairBitCount n ε δ+1≤B) (φ : ℚ → ℝ) :
    uniformAverage (fun w : BitWord B => φ (clockQueryOutput n r O ε δ start B h w).1)=
      uniformAverage (fun w : FPRASBank n ε δ => φ (canonicalBoundedOutput n r O ε δ w)) := by
  simp_rw [clockQueryOutput_value]
  rw [clockWord_law start _ B h (fun w => φ (flatFPRASOutput n r O ε δ w))]
  exact uniformAverage_equiv (bankWordEquiv n ε δ)
    (fun w : FPRASBank n ε δ => φ (canonicalBoundedOutput n r O ε δ w))

theorem clock_query_experiment (n r : ℕ) (O : IndependenceOracle n)
    (M₁ M₂ : Matroid (Fin n)) (hO : ExactOracles M₁ M₂ O)
    (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (hr₁ : M₁.eRank=(r:ℕ∞)) (hr₂ : M₂.eRank=(r:ℕ∞))
    (ε δ : ℚ) (hε0 : 0<ε) (hε1 : ε<1) (hδ : 0<δ)
    (start B : ℕ) (hB : start+3*fairBitCount n ε δ+1≤B) :
    (∀ bits : BitWord B,
      let out := clockQueryOutput n r O ε δ start B hB bits
      0≤out.1 ∧ (commonBaseCount M₁ M₂=0 → out.1=0) ∧
        out.2≤10^31*(bitResourceParameter n ε δ)^30) ∧
    (1-δ)*(2:ℚ)^B≤(Nat.card {bits : BitWord B //
      relativeAccuracy ε (commonBaseCount M₁ M₂) (clockQueryOutput n r O ε δ start B hB bits).1}:ℚ) := by
  have hf := canonical_bounded_fair_experiment n r O M₁ M₂ hO hE₁ hE₂ hr₁ hr₂ ε δ hε0 hε1 hδ
  constructor
  · intro bits
    refine ⟨?_,?_,queryBoundedOutput_queries n r O ε δ _⟩
    · exact (hf.1 _).1.trans_eq (queryBoundedOutput_value n r O ε δ _).symm
    · intro hZ
      exact (queryBoundedOutput_value n r O ε δ _).trans ((hf.1 _).2 hZ)
  · have h := hf.2
    rw [←clockQueryOutput_law n r O ε δ start B hB
      (fun z => if relativeAccuracy ε (commonBaseCount M₁ M₂) z then (1:ℝ) else 0)] at h
    rw [uniformAverage_indicator_card] at h
    have hcard : Fintype.card (BitWord B)=2^B := by simp [BitWord]
    rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at h
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2^B)).mp h
    exact_mod_cast hh

section

variable {k n : ℕ}
def wordOracle (which : Bool) (O : IndependenceOracle n) (l : List Bool) : Bool :=
  O which (fun i => l[i.val]?.getD false)
def wordGreedy (W : List Bool → Bool) : List Bool → List Bool → List Bool
  | [],ps => ps
  | b::xs,ps => wordGreedy W xs ((b && W (List.replicate xs.length false++true::ps))::ps)
def greedyTime (n : ℕ) : List Bool → ℕ
  | [] => 1
  | b::xs => (if b then 6*n+5 else 3)+greedyTime n xs
def greedyWork (n : ℕ) : List Bool → ℕ
  | [] => 1
  | b::xs => (if b then 8*n+5 else 3)+greedyWork n xs
def greedyCalls : List Bool → ℕ
  | [] => 0
  | b::xs => (if b then 1 else 0)+greedyCalls xs
lemma greedyTime_bound (n : ℕ) (xs : List Bool) : greedyTime n xs≤(6*n+5)*xs.length+1 := by
  induction xs with
  | nil => simp [greedyTime]
  | cons b xs ih => cases b <;> simp only [greedyTime,List.length_cons,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith
lemma greedyWork_bound (n : ℕ) (xs : List Bool) : greedyWork n xs≤(8*n+5)*xs.length+1 := by
  induction xs with
  | nil => simp [greedyWork]
  | cons b xs ih => cases b <;> simp only [greedyWork,List.length_cons,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith
lemma greedyCalls_bound (xs : List Bool) : greedyCalls xs≤xs.length := by
  induction xs with
  | nil => simp [greedyCalls]
  | cons b xs ih => cases b <;> simp_all [greedyCalls] <;> omega
lemma wordGreedy_length (W : List Bool → Bool) (xs ps : List Bool) :
    (wordGreedy W xs ps).length=xs.length+ps.length := by
  induction xs generalizing ps with
  | nil => simp [wordGreedy]
  | cons b xs ih => simp [wordGreedy,ih,Nat.add_comm,Nat.add_left_comm]

def greedyRegisters (R : Fin (k+8) → List Bool) (xs zs ps qs : List Bool) : Fin (k+8) → List Bool :=
  fun i => if i=0 then xs else if i=1 then zs else if i=2 then ps else if i=3 then [] else if i=4 then qs else R i
lemma greedyRegisters_update0 (R : Fin (k+8) → List Bool) (xs zs ps qs us : List Bool) :
    Function.update (greedyRegisters R xs zs ps qs) 0 us=greedyRegisters R us zs ps qs := by
  funext i; by_cases h : i=0 <;> simp_all [greedyRegisters]
lemma greedyRegisters_update1 (R : Fin (k+8) → List Bool) (xs zs ps qs us : List Bool) :
    Function.update (greedyRegisters R xs zs ps qs) 1 us=greedyRegisters R xs us ps qs := by
  funext i; by_cases h : i=1 <;> simp_all [greedyRegisters]
lemma greedyRegisters_update2 (R : Fin (k+8) → List Bool) (xs zs ps qs us : List Bool) :
    Function.update (greedyRegisters R xs zs ps qs) 2 us=greedyRegisters R xs zs us qs := by
  funext i; by_cases h : i=2 <;> simp_all [greedyRegisters]
lemma greedyRegisters_update4 (R : Fin (k+8) → List Bool) (xs zs ps qs us : List Bool) :
    Function.update (greedyRegisters R xs zs ps qs) 4 us=greedyRegisters R xs zs ps us := by
  funext i; by_cases h : i=4 <;> simp_all [greedyRegisters]
def greedyConfig (R : Fin (k+8) → List Bool) (pc : Fin 27) (q c : ℕ) : MachineConfig k 26 :=
  ⟨R,pc,none,q,c⟩
def greedyCopy₁ (i : Fin 9) : Fin 27 := ⟨i.val+4,by omega⟩
def greedyCopy₂ (i : Fin 9) : Fin 27 := ⟨i.val+13,by omega⟩
def greedyProgram (which : Bool) : Program k 26 := fun pc =>
  if h₁ : 4≤pc.val ∧ pc.val<12 then
    ((copyProgram 2 3 4) ⟨pc.val-4,by omega⟩).relabel greedyCopy₁
  else if h₂ : 13≤pc.val ∧ pc.val<21 then
    ((copyProgram 1 3 4) ⟨pc.val-13,by omega⟩).relabel greedyCopy₂
  else match pc.val with
    | 0 => .pop 0 26 1 2
    | 1 => .pop 1 3 3 3
    | 2 => .pop 1 4 4 4
    | 3 => .push 2 false 0
    | 12 => .push 4 true 13
    | 21 => .query which 4 22 23
    | 22 => .pop 4 24 22 22
    | 23 => .pop 4 25 23 23
    | 24 => .push 2 false 0
    | 25 => .push 2 true 0
    | _ => .halt
lemma greedy_copy₁ (which : Bool) (i : Fin 9) (hi : i≠8) :
    greedyProgram (k:=k) which (greedyCopy₁ i)=(copyProgram 2 3 4 i).relabel greedyCopy₁ := by
  have hh : i.val<8 := by
    have hb := i.isLt
    have hn : i.val≠8 := by intro h; exact hi (Fin.ext h)
    omega
  simp [greedyProgram,greedyCopy₁,hh,show 4≤ i.val+4 by omega]
lemma greedy_copy₂ (which : Bool) (i : Fin 9) (hi : i≠8) :
    greedyProgram (k:=k) which (greedyCopy₂ i)=(copyProgram 1 3 4 i).relabel greedyCopy₂ := by
  have hh : i.val<8 := by
    have hb := i.isLt
    have hn : i.val≠8 := by intro h; exact hi (Fin.ext h)
    omega
  simp [greedyProgram,greedyCopy₂,hh,show 13≤ i.val+13 by omega,show ¬i.val+13<12 by omega]
lemma greedyRegisters_copy₁ (R : Fin (k+8) → List Bool) (xs zs ps qs : List Bool) :
    tripleRegisters (greedyRegisters R xs zs ps qs) 2 3 4 ps [] qs=greedyRegisters R xs zs ps qs := by
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,greedyRegisters]
lemma greedyRegisters_copy₁_out (R : Fin (k+8) → List Bool) (xs zs ps qs : List Bool) :
    tripleRegisters (greedyRegisters R xs zs ps qs) 2 3 4 ps [] (ps++qs)=greedyRegisters R xs zs ps (ps++qs) := by
  funext i
  by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,greedyRegisters]
lemma greedyRegisters_copy₂ (R : Fin (k+8) → List Bool) (xs zs ps qs : List Bool) :
    tripleRegisters (greedyRegisters R xs zs ps qs) 1 3 4 zs [] qs=greedyRegisters R xs zs ps qs := by
  funext i
  by_cases h1 : i=1 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,greedyRegisters]
lemma greedyRegisters_copy₂_out (R : Fin (k+8) → List Bool) (xs zs ps qs : List Bool) :
    tripleRegisters (greedyRegisters R xs zs ps qs) 1 3 4 zs [] (zs++qs)=greedyRegisters R xs zs ps (zs++qs) := by
  funext i
  by_cases h1 : i=1 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;>
    simp_all [tripleRegisters,pairRegisters,greedyRegisters]
lemma greedy_copy₁_run (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs zs ps qs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps qs) 4 q c) bits (5*ps.length+2)=
      greedyConfig (greedyRegisters R xs zs ps (ps++qs)) 12 q (c+5*ps.length+2) := by
  have hc := copy_block (k:=k) (2 : Fin (k+8)) 3 4 (by simp) (by simp) (by simp)
    O (greedyRegisters R xs zs ps qs) ps qs q c bits
  simp only [greedyRegisters_copy₁,greedyRegisters_copy₁_out] at hc
  have h := execution_relabel_before_halt (copyProgram (k:=k) 2 3 4) (greedyProgram which) greedyCopy₁
    8 (by rfl) (greedy_copy₁ which) O (copyConfig (greedyRegisters R xs zs ps qs) 0 q c) bits (5*ps.length+2)
    (by rw [hc]; rfl)
  rw [hc] at h
  simpa [relabelConfig,copyConfig,greedyConfig,greedyCopy₁] using h
lemma greedy_copy₂_run (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs zs ps qs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps qs) 13 q c) bits (5*zs.length+2)=
      greedyConfig (greedyRegisters R xs zs ps (zs++qs)) 21 q (c+5*zs.length+2) := by
  have hc := copy_block (k:=k) (1 : Fin (k+8)) 3 4 (by simp) (by simp) (by simp)
    O (greedyRegisters R xs zs ps qs) zs qs q c bits
  simp only [greedyRegisters_copy₂,greedyRegisters_copy₂_out] at hc
  have h := execution_relabel_before_halt (copyProgram (k:=k) 1 3 4) (greedyProgram which) greedyCopy₂
    8 (by rfl) (greedy_copy₂ which) O (copyConfig (greedyRegisters R xs zs ps qs) 0 q c) bits (5*zs.length+2)
    (by rw [hc]; rfl)
  rw [hc] at h
  simpa [relabelConfig,copyConfig,greedyConfig,greedyCopy₂] using h
lemma greedy_clear (which b : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs zs ps qs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps qs) (if b then 23 else 22) q c)
      bits (qs.length+1)=greedyConfig (greedyRegisters R xs zs ps []) (if b then 25 else 24) q (c+qs.length+1) := by
  induction qs generalizing c bits with
  | nil => cases b <;> simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters]
  | cons a qs ih =>
    have ht : execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps (a::qs))
        (if b then 23 else 22) q c) bits 1=
        greedyConfig (greedyRegisters R xs zs ps qs) (if b then 23 else 22) q (c+1) := by
      cases b <;> cases a <;> simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters,greedyRegisters_update4]
    rw [List.length_cons,show qs.length+1+1=1+(qs.length+1) by omega,execution_add,ht,ih]
    congr 1 ; omega
lemma greedy_query_run (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs zs ps qs : List Bool) (hn : qs.length=n) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps qs) 21 q c) bits (n+3)=
      greedyConfig (greedyRegisters R xs zs (wordOracle which O qs::ps) []) 0 (q+1) (c+3*n+3) := by
  have ht : execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps qs) 21 q c) bits 1=
      greedyConfig (greedyRegisters R xs zs ps qs) (if wordOracle which O qs then 23 else 22) (q+1) (c+2*n+1) := by
    simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters,wordOracle,hn,two_mul,Nat.add_assoc]
  have hp (b : Bool) (c' : ℕ) (bits' : ℕ → Bool) :
      execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps []) (if b then 25 else 24) (q+1) c') bits' 1=
        greedyConfig (greedyRegisters R xs zs (b::ps) []) 0 (q+1) (c'+1) := by
    cases b <;> simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters_update2,greedyRegisters]
  rw [show n+3=1+((qs.length+1)+1) by omega,execution_add,ht,execution_add,greedy_clear,hp]
  congr 1 ; omega
lemma greedy_true_body (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ps : List Bool) (hn : xs.length+ps.length+1=n) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O
      (greedyConfig (greedyRegisters R (true::xs) (List.replicate (xs.length+1) false) ps []) 0 q c) bits (6*n+5)=
      greedyConfig (greedyRegisters R xs (List.replicate xs.length false)
        (wordOracle which O (List.replicate xs.length false++true::ps)::ps) []) 0 (q+1) (c+8*n+5) := by
  let zs := List.replicate xs.length false
  have hpop : execution (greedyProgram which) O
      (greedyConfig (greedyRegisters R (true::xs) (List.replicate (xs.length+1) false) ps []) 0 q c) bits 2=
        greedyConfig (greedyRegisters R xs zs ps []) 4 q (c+2) := by
    simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters_update0,greedyRegisters_update1,
      greedyRegisters,List.replicate_succ,zs]
  have hpush (c' : ℕ) (bits' : ℕ → Bool) :
      execution (greedyProgram which) O (greedyConfig (greedyRegisters R xs zs ps ps) 12 q c') bits' 1=
        greedyConfig (greedyRegisters R xs zs ps (true::ps)) 13 q (c'+1) := by
    simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters_update4,greedyRegisters]
  have hlen : (zs++true::ps).length=n := by simp only [List.length_append,List.length_cons,List.length_replicate,zs]; omega
  rw [show 6*n+5=2+((5*ps.length+2)+(1+((5*zs.length+2)+(n+3)))) by simp only [zs,List.length_replicate]; omega,
    execution_add,hpop,execution_add,greedy_copy₁_run]
  simp only [List.append_nil]
  rw [execution_add,hpush,execution_add,greedy_copy₂_run,greedy_query_run _ _ _ _ _ _ _ hlen]
  congr 1 ; simp only [zs,List.length_replicate] ; omega
lemma greedy_false_body (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ps : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O
      (greedyConfig (greedyRegisters R (false::xs) (List.replicate (xs.length+1) false) ps []) 0 q c) bits 3=
      greedyConfig (greedyRegisters R xs (List.replicate xs.length false) (false::ps) []) 0 q (c+3) := by
  simp [execution,machineStep,greedyProgram,greedyConfig,greedyRegisters_update0,greedyRegisters_update1,
    greedyRegisters_update2,greedyRegisters,List.replicate_succ]

theorem greedy_machine_run (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ps : List Bool) (hn : xs.length+ps.length=n) (q c : ℕ) (bits : ℕ → Bool) :
    execution (greedyProgram which) O
      (greedyConfig (greedyRegisters R xs (List.replicate xs.length false) ps []) 0 q c) bits (greedyTime n xs)=
      greedyConfig (greedyRegisters R [] [] (wordGreedy (wordOracle which O) xs ps) []) 26
        (q+greedyCalls xs) (c+greedyWork n xs) := by
  induction xs generalizing ps q c bits with
  | nil => simp [greedyTime,greedyWork,greedyCalls,wordGreedy,execution,machineStep,greedyProgram,greedyConfig,greedyRegisters]
  | cons b xs ih =>
    have hn' : xs.length+ps.length+1=n := by simp only [List.length_cons] at hn; omega
    cases b with
    | false =>
      simp only [greedyTime,greedyWork,greedyCalls,wordGreedy,Bool.false_and,Bool.false_eq_true,ite_false,Nat.zero_add]
      rw [List.length_cons,execution_add,greedy_false_body,ih]
      · congr 1 ; omega
      · simp only [List.length_cons]; omega
    | true =>
      simp only [greedyTime,greedyWork,greedyCalls,wordGreedy,Bool.true_and,ite_true]
      rw [List.length_cons,execution_add,greedy_true_body _ _ _ _ _ hn',ih]
      · congr 1 <;> omega
      · simp only [List.length_cons]; omega

end

section

variable {n : ℕ}
def wordSet (n : ℕ) (l : List Bool) : Set (Fin n) := {i | l[i.val]?.getD false=true}
lemma wordSet_zero_succ (m : ℕ) (ps : List Bool) :
    wordSet n (List.replicate (m+1) false++ps)=wordSet n (List.replicate m false++false::ps) := by
  congr 1
  rw [List.replicate_add,List.replicate_one,List.append_assoc,List.singleton_append]
lemma wordSet_bit (as ps : List Bool) (h : as.length<n) :
    wordSet n (as++true::ps)=insert (⟨as.length,h⟩ : Fin n) (wordSet n (as++false::ps)) := by
  ext i
  simp only [wordSet,Set.mem_ofPred_eq,Set.mem_insert_iff,Fin.ext_iff]
  by_cases hi : i.val<as.length
  · rw [List.getElem?_append_left hi,List.getElem?_append_left hi]
    have hh : ¬i.val=as.length := by omega
    simp [hh]
  · have hle : as.length≤ i.val := by omega
    rw [List.getElem?_append_right hle,List.getElem?_append_right hle]
    by_cases he : i.val=as.length
    · simp [he]
    · obtain ⟨j,hj⟩ : ∃j,i.val-as.length=j+1 := ⟨i.val-as.length-1,by omega⟩
      simp [he,hj]
lemma wordSet_zero_subset (xs ps : List Bool) :
    wordSet n (List.replicate xs.length false++ps) ⊆ wordSet n (xs++ps) := by
  intro i hi
  simp only [wordSet,Set.mem_ofPred_eq] at *
  by_cases h : i.val<xs.length
  · rw [List.getElem?_append_left (by simpa using h),List.getElem?_replicate] at hi
    simp [h] at hi
  · have hle : xs.length≤ i.val := by omega
    rw [List.getElem?_append_right (by simpa using hle)] at hi
    rw [List.getElem?_append_right hle]
    simpa using hi
lemma wordSet_ofFn (f : Fin n → Bool) : wordSet n (List.ofFn f)={i | f i=true} := by
  ext i
  simp [wordSet]
lemma wordSet_empty : wordSet n []=∅ := by ext i; simp [wordSet]
lemma wordSet_zeros (m : ℕ) : wordSet n (List.replicate m false)=∅ := by
  ext i
  simp only [wordSet,Set.mem_ofPred_eq,List.getElem?_replicate,Set.mem_empty_iff_false,iff_false]
  split_ifs <;> simp

theorem wordGreedy_basis (M : Matroid (Fin n)) (hE : M.E=Set.univ)
    (W : List Bool → Bool) (hW : ∀l,l.length=n → (W l=true ↔ M.Indep (wordSet n l)))
    (xs ps : List Bool) (hn : xs.length+ps.length=n)
    (hI : M.Indep (wordSet n (List.replicate xs.length false++ps))) :
    M.IsBasis (wordSet n (wordGreedy W xs ps)) (wordSet n (xs.reverse++ps)) := by
  induction xs generalizing ps with
  | nil => simpa [wordGreedy] using hI.isBasis_self
  | cons b xs ih =>
    have hlen : xs.length+(b::ps).length=n := by simp only [List.length_cons] at *; omega
    have ha : xs.length<n := by simp only [List.length_cons] at hn; omega
    let a : Fin n := ⟨xs.length,ha⟩
    have hI' : M.Indep (wordSet n (List.replicate xs.length false++false::ps)) := by
      simpa only [List.length_cons,wordSet_zero_succ] using hI
    have hbit : wordSet n (List.replicate xs.length false++true::ps)=
        insert a (wordSet n (List.replicate xs.length false++false::ps)) := by
      simpa [a] using wordSet_bit (n:=n) (List.replicate xs.length false) ps (by simpa using ha)
    have hbit' : wordSet n (xs.reverse++true::ps)=insert a (wordSet n (xs.reverse++false::ps)) := by
      simpa [a] using wordSet_bit (n:=n) xs.reverse ps (by simpa using ha)
    have hqueryLen : (List.replicate xs.length false++true::ps).length=n := by
      simp only [List.length_append,List.length_replicate,List.length_cons]
      simp only [List.length_cons] at hn
      omega
    cases b with
    | false => simpa [wordGreedy,List.reverse_cons,List.append_assoc] using ih (false::ps) hlen hI'
    | true =>
      cases hq : W (List.replicate xs.length false++true::ps) with
      | true =>
        have hJ := (hW _ hqueryLen).mp hq
        simpa [wordGreedy,hq,List.reverse_cons,List.append_assoc] using ih (true::ps) hlen hJ
      | false =>
        have hJ := ih (false::ps) (by simpa using hlen) hI'
        have han : ¬M.Indep (insert a (wordSet n (List.replicate xs.length false++false::ps))) := by
          rw [←hbit]
          intro h
          have := (hW _ hqueryLen).mpr h
          simp [hq] at this
        have hac : a ∈ M.closure (wordSet n (List.replicate xs.length false++false::ps)) :=
          hI'.mem_closure_iff'.mpr ⟨by simp [hE],fun h => (han h).elim⟩
        have hsub : wordSet n (List.replicate xs.length false++false::ps) ⊆ wordSet n (xs.reverse++false::ps) := by
          simpa using wordSet_zero_subset (n:=n) xs.reverse (false::ps)
        have hac' : a ∈ M.closure (wordSet n (wordGreedy W xs (false::ps))) := by
          rw [hJ.closure_eq_closure]
          exact M.closure_mono hsub hac
        have hB := hJ.indep.isBasis_of_subset_of_subset_closure
          (hJ.subset.trans (Set.subset_insert a _)) (Set.insert_subset hac' hJ.subset_closure)
        simpa [wordGreedy,hq,List.reverse_cons,List.append_assoc,hbit'] using hB

end

section

variable {k n : ℕ}
lemma incrementBits_length (ys : List Bool) : (incrementBits ys).length≤ys.length+1 := by
  induction ys with
  | nil => simp [incrementBits,leadingOnes,carryTail]
  | cons b ys ih =>
    cases b <;> simp only [incrementBits,leadingOnes,carryTail,List.length_append,List.length_replicate,
      List.length_cons] at * <;> omega

def popcountBits : List Bool → List Bool → List Bool
  | [],ys => ys
  | b::xs,ys => popcountBits xs (if b then incrementBits ys else ys)
def popcountTime : List Bool → List Bool → ℕ
  | [],_ => 1
  | b::xs,ys => 1+(if b then 4*leadingOnes ys+3 else 0)+popcountTime xs (if b then incrementBits ys else ys)
lemma popcount_value (xs ys : List Bool) :
    binaryValue (popcountBits xs ys)=binaryValue ys+xs.count true := by
  induction xs generalizing ys with
  | nil => simp [popcountBits]
  | cons b xs ih => cases b <;> simp [popcountBits,ih,incrementBits_correct,_root_.Nat.add_comm,_root_.Nat.add_assoc]
lemma popcountTime_bound (xs ys : List Bool) :
    popcountTime xs ys≤(4*(xs.length+ys.length)+4)*xs.length+1 := by
  induction xs generalizing ys with
  | nil => simp [popcountTime]
  | cons b xs ih =>
    have hi := ih (if b then incrementBits ys else ys)
    have hl : (if b then incrementBits ys else ys).length≤ys.length+1 := by
      cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true]; exacts [by omega,incrementBits_length ys]
    have hh := Nat.mul_le_mul_right xs.length (show 4*(xs.length+(if b then incrementBits ys else ys).length)+4≤
        4*(xs.length+ys.length+1)+4 by omega)
    have ho := leadingOnes_le ys
    cases b <;> simp only [popcountTime,List.length_cons,Bool.false_eq_true,ite_false,ite_true] at * <;> nlinarith

def popcountConfig (R : Fin (k+8) → List Bool) (pc : Fin 7) (q c : ℕ) : MachineConfig k 6 :=
  ⟨R,pc,none,q,c⟩
def popcountLabel (i : Fin 6) : Fin 7 := if i.val<5 then ⟨i.val+1,by omega⟩ else 0
def popcountProgram : Program k 6 := fun pc =>
  if h0 : pc.val=0 then .pop 2 6 0 1
  else if h1 : pc.val<6 then
    ((incrementProgram 0 3) ⟨pc.val-1,by omega⟩).relabel popcountLabel
  else .halt
lemma popcount_increment (i : Fin 6) (hi : i≠5) :
    (popcountProgram : Program k 6) (popcountLabel i)=(incrementProgram 0 3 i).relabel popcountLabel := by
  have hh : i.val<5 := by
    have hb := i.isLt
    have hn : i.val≠5 := by intro h; exact hi (Fin.ext h)
    omega
  simp [popcountProgram,popcountLabel,hh,show i.val+1<6 by omega]
lemma greedyRegisters_increment_in (R : Fin (k+8) → List Bool) (xs ys : List Bool) :
    pairRegisters (greedyRegisters R ys [] xs []) 0 3 ys []=greedyRegisters R ys [] xs [] := by
  funext i
  by_cases h0 : i=0 <;> by_cases h3 : i=3 <;> simp_all [pairRegisters,greedyRegisters]
lemma greedyRegisters_increment_out (R : Fin (k+8) → List Bool) (xs ys : List Bool) :
    pairRegisters (greedyRegisters R ys [] xs []) 0 3 (incrementBits ys) []=
      greedyRegisters R (incrementBits ys) [] xs [] := by
  funext i
  by_cases h0 : i=0 <;> by_cases h3 : i=3 <;> simp_all [pairRegisters,greedyRegisters]
lemma popcount_increment_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution popcountProgram O (popcountConfig (greedyRegisters R ys [] xs []) 1 q c) bits (4*leadingOnes ys+3)=
      popcountConfig (greedyRegisters R (incrementBits ys) [] xs []) 0 q (c+4*leadingOnes ys+3) := by
  have hi := (increment_block (k:=k) (0 : Fin (k+8)) 3 (by simp) O (greedyRegisters R ys [] xs []) ys q c bits).1
  simp only [greedyRegisters_increment_in,greedyRegisters_increment_out] at hi
  have h := execution_relabel_before_halt (incrementProgram (k:=k) 0 3) popcountProgram popcountLabel
    5 (by rfl) popcount_increment O (workConfig (greedyRegisters R ys [] xs []) 0 q c) bits (4*leadingOnes ys+3)
    (by rw [hi]; rfl)
  rw [hi] at h
  simpa [relabelConfig,workConfig,popcountConfig,popcountLabel] using h

theorem popcount_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution popcountProgram O (popcountConfig (greedyRegisters R ys [] xs []) 0 q c) bits (popcountTime xs ys)=
      popcountConfig (greedyRegisters R (popcountBits xs ys) [] [] []) 6 q (c+popcountTime xs ys) := by
  induction xs generalizing ys c bits with
  | nil => simp [popcountTime,popcountBits,execution,machineStep,popcountProgram,popcountConfig,greedyRegisters]
  | cons b xs ih =>
    have hp : execution popcountProgram O (popcountConfig (greedyRegisters R ys [] (b::xs) []) 0 q c) bits 1=
        popcountConfig (greedyRegisters R ys [] xs []) (if b then 1 else 0) q (c+1) := by
      cases b <;> simp [execution,machineStep,popcountProgram,popcountConfig,greedyRegisters,greedyRegisters_update2]
    cases b with
    | false =>
      simp only [popcountTime,popcountBits,Bool.false_eq_true,ite_false,Nat.add_zero]
      rw [execution_add,hp]
      simp only [Bool.false_eq_true,ite_false]
      rw [ih]
      congr 1 ; omega
    | true =>
      simp only [popcountTime,popcountBits,ite_true]
      rw [show 1+(4*leadingOnes ys+3)+popcountTime xs (incrementBits ys)=
          1+((4*leadingOnes ys+3)+popcountTime xs (incrementBits ys)) by omega,execution_add,hp]
      simp only [ite_true]
      rw [execution_add,popcount_increment_run,ih]
      congr 1 ; omega

end

section
open scoped BigOperators Classical
variable {k n : ℕ}
lemma count_ofFn (n : ℕ) (f : Fin n → Bool) :
    (List.ofFn f).count true=∑i,if f i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    cases hf : f 0 <;> simp [ih,Nat.add_comm]
lemma wordSet_card (xs : List Bool) (hn : xs.length=n) :
    Fintype.card (wordSet n xs)=xs.count true := by
  subst n
  let f : Fin xs.length → Bool := fun i => xs[i.val]
  have hf : List.ofFn f=xs := List.ofFn_getElem
  have hs : wordSet xs.length xs=wordSet xs.length (List.ofFn f) := congrArg (wordSet xs.length) hf.symm
  rw [hs,wordSet_ofFn,Fintype.card_subtype,Finset.card_filter]
  have hc := count_ofFn xs.length f
  rw [hf] at hc
  exact hc.symm
lemma wordGreedy_rank (M : Matroid (Fin n)) (hE : M.E=Set.univ)
    (W : List Bool → Bool) (hW : ∀l,l.length=n → (W l=true ↔ M.Indep (wordSet n l)))
    (xs : List Bool) (hn : xs.length=n) :
    (wordGreedy W xs []).count true=(M.eRk (wordSet n xs.reverse)).toNat := by
  have h := wordGreedy_basis M hE W hW xs [] (by simpa using hn)
    (by simp [wordSet_zeros])
  simp only [List.append_nil] at h
  have hh := h.encard_eq_eRk
  rw [Set.encard_eq_coe_toFinset_card] at hh
  have hc : (wordSet n (wordGreedy W xs [])).toFinset.card=(wordGreedy W xs []).count true := by
    rw [Set.toFinset_card]
    exact wordSet_card _ (by simpa [wordGreedy_length] using hn)
  rw [hc] at hh
  simpa using congrArg ENat.toNat hh

def rankProgram (which : Bool) : Program k 32 := concatProgram (greedyProgram which) popcountProgram
def rankConfig (R : Fin (k+8) → List Bool) (pc : Fin 33) (q c : ℕ) : MachineConfig k 32 :=
  ⟨R,pc,none,q,c⟩
def rankBits (which : Bool) (O : IndependenceOracle n) (xs : List Bool) : List Bool :=
  popcountBits (wordGreedy (wordOracle which O) xs []) []
def rankTime (which : Bool) (O : IndependenceOracle n) (xs : List Bool) : ℕ :=
  greedyTime n xs+popcountTime (wordGreedy (wordOracle which O) xs []) []
def rankWork (which : Bool) (O : IndependenceOracle n) (xs : List Bool) : ℕ :=
  greedyWork n xs+popcountTime (wordGreedy (wordOracle which O) xs []) []
lemma rankTime_bound (which : Bool) (O : IndependenceOracle n) (xs : List Bool) (hn : xs.length=n) :
    rankTime which O xs≤(10*n+9)*n+2 := by
  have hg := greedyTime_bound n xs
  have hp := popcountTime_bound (wordGreedy (wordOracle which O) xs []) []
  simp only [wordGreedy_length,List.length_nil,Nat.add_zero,hn] at *
  unfold rankTime
  nlinarith
lemma rankWork_bound (which : Bool) (O : IndependenceOracle n) (xs : List Bool) (hn : xs.length=n) :
    rankWork which O xs≤(12*n+9)*n+2 := by
  have hg := greedyWork_bound n xs
  have hp := popcountTime_bound (wordGreedy (wordOracle which O) xs []) []
  simp only [wordGreedy_length,List.length_nil,Nat.add_zero,hn] at *
  unfold rankWork
  nlinarith
lemma rank_run (which : Bool) (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs : List Bool) (hn : xs.length=n) (q c : ℕ) (bits : ℕ → Bool) :
    execution (rankProgram which) O
      (rankConfig (greedyRegisters R xs (List.replicate n false) [] []) 0 q c) bits (rankTime which O xs)=
      rankConfig (greedyRegisters R (rankBits which O xs) [] [] []) 32
        (q+greedyCalls xs) (c+rankWork which O xs) := by
  have hg := greedy_machine_run which O R xs [] (by simpa using hn) q c bits
  have hp := popcount_run O R (wordGreedy (wordOracle which O) xs []) [] (q+greedyCalls xs)
    (c+greedyWork n xs) (fun i => bits (greedyTime n xs+i))
  have h := concat_run (greedyProgram (k:=k) which) popcountProgram (by rfl) O
    (greedyConfig (greedyRegisters R xs (List.replicate xs.length false) [] []) 0 q c) bits
    (greedyTime n xs) (popcountTime (wordGreedy (wordOracle which O) xs []) [])
    (by rw [hg]; rfl) (by rw [hg]; rfl)
  rw [hg] at h
  have hre : restartControl (greedyConfig (greedyRegisters R [] [] (wordGreedy (wordOracle which O) xs []) [])
      26 (q+greedyCalls xs) (c+greedyWork n xs)) (0 : Fin 7)=
      popcountConfig (greedyRegisters R [] [] (wordGreedy (wordOracle which O) xs []) []) 0 (q+greedyCalls xs) (c+greedyWork n xs) := rfl
  rw [hre,hp] at h
  simpa [rankProgram,rankConfig,rankTime,rankWork,rankBits,relabelConfig,greedyConfig,popcountConfig,
    firstLabel,secondLabel,hn,Nat.add_assoc] using h

theorem matroid_rank_machine (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (which : Bool) (S : Fin n → Bool) (R : Fin (k+8) → List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    let xs := (List.ofFn S).reverse
    let z := rankBits which O xs
    let t := rankTime which O xs
    let w := rankWork which O xs
    binaryValue z=((if which then M₂ else M₁).eRk {i | S i=true}).toNat ∧
      t≤(10*n+9)*n+2 ∧ w≤(12*n+9)*n+2 ∧ greedyCalls xs≤n ∧
      execution (rankProgram which) O
        (rankConfig (greedyRegisters R xs (List.replicate n false) [] []) 0 q c) bits t=
        rankConfig (greedyRegisters R z [] [] []) 32 (q+greedyCalls xs) (c+w) := by
  have hn : (List.ofFn S).reverse.length=n := by simp
  refine ⟨?_,rankTime_bound which O _ hn,rankWork_bound which O _ hn,?_,rank_run which O R _ hn q c bits⟩
  · simp only [rankBits,popcount_value,binaryValue,Nat.zero_add]
    have hr := wordGreedy_rank (if which then M₂ else M₁) (by cases which <;> assumption)
      (wordOracle which O) (fun l _ => hO which (fun i => l[i.val]?.getD false)) (List.ofFn S).reverse hn
    simpa only [List.reverse_reverse,wordSet_ofFn] using hr
  · simpa using greedyCalls_bound (List.ofFn S).reverse

end

section

variable {k n : ℕ}
def compareBits : Bool → List Bool → List Bool → Bool
  | b,[],[] => b
  | b,[],y::ys => compareBits (if y then true else b) [] ys
  | b,x::xs,[] => compareBits (if x then false else b) xs []
  | b,x::xs,y::ys => compareBits (if x=y then b else y) xs ys
lemma compareBits_correct (b : Bool) (xs ys : List Bool) :
    compareBits b xs ys=true ↔ binaryValue xs<binaryValue ys ∨ (binaryValue xs=binaryValue ys ∧ b=true) := by
  induction xs generalizing b ys with
  | nil =>
    induction ys generalizing b with
    | nil => simp [compareBits,binaryValue]
    | cons y ys ih =>
      rw [compareBits,ih]
      cases b <;> cases y <;> simp [binaryValue] <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [compareBits,ih]
      cases b <;> cases x <;> simp [binaryValue]
    | cons y ys =>
      rw [compareBits,ih]
      cases b <;> cases x <;> cases y <;> simp [binaryValue] <;> omega
lemma compareBits_lt (xs ys : List Bool) : compareBits false xs ys=true ↔ binaryValue xs<binaryValue ys := by
  simp [compareBits_correct]

def compareConfig (R : Fin (k+8) → List Bool) (pc : Fin 10) (q c : ℕ) : MachineConfig k 9 :=
  ⟨R,pc,none,q,c⟩
def compareProgram (a b : Fin (k+8)) : Program k 9 := fun pc =>
  match pc.val with
  | 0 => .pop a 1 2 3
  | 1 => .pop b 8 0 4
  | 2 => .pop b 0 0 4
  | 3 => .pop b 0 0 0
  | 4 => .pop a 5 6 7
  | 5 => .pop b 9 4 4
  | 6 => .pop b 4 4 4
  | 7 => .pop b 0 0 4
  | _ => .halt

theorem comparison_run (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ys : List Bool) (lt : Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (compareProgram a b) O (compareConfig (pairRegisters R a b xs ys) (if lt then 4 else 0) q c) bits
      (2*max xs.length ys.length+2)=
      compareConfig (pairRegisters R a b [] []) (if compareBits lt xs ys then 9 else 8) q
        (c+(2*max xs.length ys.length+2)) := by
  induction xs generalizing lt ys c bits with
  | nil =>
    induction ys generalizing lt c bits with
    | nil => cases lt <;> simp [execution,machineStep,compareProgram,compareConfig,pairRegisters_a _ _ _ hab,pairRegisters_b,compareBits]
    | cons y ys ih =>
      have hstep : execution (compareProgram a b) O (compareConfig (pairRegisters R a b [] (y::ys))
          (if lt then 4 else 0) q c) bits 2=
          compareConfig (pairRegisters R a b [] ys) (if (if y then true else lt) then 4 else 0) q (c+2) := by
        cases lt <;> cases y <;> simp [execution,machineStep,compareProgram,compareConfig,
          pairRegisters_a _ _ _ hab,pairRegisters_b,pairRegisters_update_b]
      simp only [List.length_nil,List.length_cons,Nat.zero_max]
      rw [show 2*(ys.length+1)+2=2+(2*ys.length+2) by omega,execution_add,hstep]
      simpa [compareBits,Nat.add_assoc] using ih (if y then true else lt) (c+2) (fun i => bits (2+i))
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hstep : execution (compareProgram a b) O (compareConfig (pairRegisters R a b (x::xs) [])
          (if lt then 4 else 0) q c) bits 2=
          compareConfig (pairRegisters R a b xs []) (if (if x then false else lt) then 4 else 0) q (c+2) := by
        cases lt <;> cases x <;> simp [execution,machineStep,compareProgram,compareConfig,
          pairRegisters_a _ _ _ hab,pairRegisters_b,pairRegisters_update_a _ _ _ hab]
      simp only [List.length_nil,List.length_cons,Nat.max_zero]
      rw [show 2*(xs.length+1)+2=2+(2*xs.length+2) by omega,execution_add,hstep]
      simpa [compareBits,Nat.add_assoc] using ih [] (if x then false else lt) (c+2) (fun i => bits (2+i))
    | cons y ys =>
      have hstep : execution (compareProgram a b) O (compareConfig (pairRegisters R a b (x::xs) (y::ys))
          (if lt then 4 else 0) q c) bits 2=
          compareConfig (pairRegisters R a b xs ys) (if (if x=y then lt else y) then 4 else 0) q (c+2) := by
        cases lt <;> cases x <;> cases y <;> simp [execution,machineStep,compareProgram,compareConfig,
          pairRegisters_a _ _ _ hab,pairRegisters_b,pairRegisters_update_a _ _ _ hab,pairRegisters_update_b]
      simp only [List.length_cons,max_add_add_right]
      rw [show 2*(max xs.length ys.length+1)+2=2+(2*max xs.length ys.length+2) by omega,execution_add,hstep]
      simpa [compareBits,Nat.add_assoc] using ih ys (if x=y then lt else y) (c+2) (fun i => bits (2+i))

theorem comparison_block (a b : Fin (k+8)) (hab : a≠b) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    let t := 2*max xs.length ys.length+2
    execution (compareProgram a b) O (compareConfig (pairRegisters R a b xs ys) 0 q c) bits t=
      compareConfig (pairRegisters R a b [] []) (if binaryValue xs<binaryValue ys then 9 else 8) q (c+t) := by
  simpa only [Bool.false_eq_true,ite_false,compareBits_lt] using comparison_run a b hab O R xs ys false q c bits

def subBorrow (x y c : Bool) : Bool := ((!x) && (y || c)) || (y && c)
def subDigits (c : Bool) (xs ys : List Bool) : List Bool :=
  match xs,ys with
  | [],[] => []
  | x::xs,[] => sumDigit x false c :: subDigits (subBorrow x false c) xs []
  | [],y::ys => sumDigit false y c :: subDigits (subBorrow false y c) [] ys
  | x::xs,y::ys => sumDigit x y c :: subDigits (subBorrow x y c) xs ys
termination_by xs.length+ys.length
def subCost (c : Bool) (xs ys : List Bool) : ℕ :=
  match xs,ys with
  | [],[] => 2
  | x::xs,[] => 3+subCost (subBorrow x false c) xs []
  | [],y::ys => 3+subCost (subBorrow false y c) [] ys
  | x::xs,y::ys => 3+subCost (subBorrow x y c) xs ys
termination_by xs.length+ys.length
lemma subDigits_value (c : Bool) (xs ys : List Bool)
    (h : binaryValue ys+(if c then 1 else 0)≤binaryValue xs) :
    binaryValue (subDigits c xs ys)+binaryValue ys+(if c then 1 else 0)=binaryValue xs := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp_all [subDigits,binaryValue]
    | cons y ys ih =>
      cases y <;> cases c <;> simp_all [binaryValue,subDigits,subBorrow,sumDigit]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ht : binaryValue []+(if subBorrow x false c then 1 else 0)≤binaryValue xs := by
        cases x <;> cases c <;> simp_all [binaryValue,subBorrow] ; omega
      have hi := ih (subBorrow x false c) [] ht
      simp only [subDigits,binaryValue]
      cases x <;> cases c <;> simp [subBorrow,sumDigit,binaryValue] at hi h ⊢ <;> omega
    | cons y ys =>
      have ht : binaryValue ys+(if subBorrow x y c then 1 else 0)≤binaryValue xs := by
        cases x <;> cases y <;> cases c <;> simp_all [binaryValue,subBorrow] <;> omega
      have hi := ih (subBorrow x y c) ys ht
      simp only [subDigits,binaryValue]
      cases x <;> cases y <;> cases c <;> simp [subBorrow,sumDigit,binaryValue] at hi h ⊢ <;> omega
lemma subDigits_length_cost (c : Bool) (xs ys : List Bool) :
    (subDigits c xs ys).length≤xs.length+ys.length+1 ∧
      subCost c xs ys≤3*(xs.length+ys.length)+3 := by
  induction xs generalizing ys c with
  | nil =>
    induction ys generalizing c with
    | nil => cases c <;> simp [subDigits,subCost]
    | cons y ys ih =>
      have hi := ih (subBorrow false y c)
      simp only [subDigits,subCost,List.length_cons,List.length_nil] at *
      constructor <;> omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hi := ih (subBorrow x false c) []
      simp only [subDigits,subCost,List.length_cons,List.length_nil] at *
      constructor <;> omega
    | cons y ys =>
      have hi := ih (subBorrow x y c) ys
      simp only [subDigits,subCost,List.length_cons] at *
      constructor <;> omega

def subConfig (R : Fin (k+8) → List Bool) (pc : Fin 17) (q c : ℕ) : MachineConfig k 16 :=
  ⟨R,pc,none,q,c⟩
def subProgram (a b d : Fin (k+8)) : Program k 16 := fun pc =>
  match pc.val with
  | 0 => .pop a 2 3 4
  | 1 => .pop a 5 6 7
  | 2 => .pop b 12 8 11
  | 3 => .pop b 8 8 11
  | 4 => .pop b 9 9 8
  | 5 => .pop b 12 11 10
  | 6 => .pop b 11 11 10
  | 7 => .pop b 8 8 11
  | 8 => .push d false 0
  | 9 => .push d true 0
  | 10 => .push d false 1
  | 11 => .push d true 1
  | 12 => .pop d 16 14 15
  | 13 => .halt
  | 14 => .push a false 12
  | 15 => .push a true 12
  | _ => .halt
lemma sub_build (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (carry : Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (subProgram a b d) O
      (subConfig (tripleRegisters R a b d xs ys zs) (if carry then 1 else 0) q c) bits
      (subCost carry xs ys)=subConfig
        (tripleRegisters R a b d [] [] ((subDigits carry xs ys).reverse++zs)) 12 q (c+subCost carry xs ys) := by
  induction xs generalizing ys zs carry c bits with
  | nil =>
    induction ys generalizing zs carry c bits with
    | nil =>
      cases carry <;> simp [subCost,subDigits,execution,machineStep,subProgram,subConfig,
        tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,]
    | cons y ys ih =>
      have ht : execution (subProgram a b d) O
          (subConfig (tripleRegisters R a b d [] (y::ys) zs) (if carry then 1 else 0) q c) bits 3=
          subConfig (tripleRegisters R a b d [] ys (sumDigit false y carry::zs))
            (if subBorrow false y carry then 1 else 0) q (c+3) := by
        cases y <;> cases carry <;> simp [execution,machineStep,subProgram,subConfig,sumDigit,subBorrow,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_b _ _ _ _ hbd,tripleRegisters_update_d]
      rw [subCost,execution_add,ht,ih]
      simp only [subDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have ht : execution (subProgram a b d) O
          (subConfig (tripleRegisters R a b d (x::xs) [] zs) (if carry then 1 else 0) q c) bits 3=
          subConfig (tripleRegisters R a b d xs [] (sumDigit x false carry::zs))
            (if subBorrow x false carry then 1 else 0) q (c+3) := by
        cases x <;> cases carry <;> simp [execution,machineStep,subProgram,subConfig,sumDigit,subBorrow,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_d]
      rw [subCost,execution_add,ht,ih]
      simp only [subDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
    | cons y ys =>
      have ht : execution (subProgram a b d) O
          (subConfig (tripleRegisters R a b d (x::xs) (y::ys) zs) (if carry then 1 else 0) q c) bits 3=
          subConfig (tripleRegisters R a b d xs ys (sumDigit x y carry::zs))
            (if subBorrow x y carry then 1 else 0) q (c+3) := by
        cases x <;> cases y <;> cases carry <;> simp [execution,machineStep,subProgram,subConfig,sumDigit,subBorrow,
          tripleRegisters_a _ _ _ _ hab had,tripleRegisters_b _ _ _ _ hbd,tripleRegisters_d,
          tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_b _ _ _ _ hbd,
          tripleRegisters_update_d]
      rw [subCost,execution_add,ht,ih]
      simp only [subDigits,List.reverse_cons,List.append_assoc,List.singleton_append]
      congr 1 ; omega
lemma sub_restore (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (_ : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys zs : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (subProgram a b d) O (subConfig (tripleRegisters R a b d xs ys zs) 12 q c) bits
      (2*zs.length+1)=subConfig (tripleRegisters R a b d (zs.reverse++xs) ys []) 16 q (c+2*zs.length+1) := by
  induction zs generalizing xs c bits with
  | nil => simp [execution,machineStep,subProgram,subConfig,tripleRegisters_d]
  | cons z zs ih =>
    have ht : execution (subProgram a b d) O (subConfig (tripleRegisters R a b d xs ys (z::zs)) 12 q c) bits 2=
        subConfig (tripleRegisters R a b d (z::xs) ys zs) 12 q (c+2) := by
      cases z <;> simp [execution,machineStep,subProgram,subConfig,tripleRegisters_a _ _ _ _ hab had,
        tripleRegisters_d,tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_d]
    rw [List.length_cons,show 2*(zs.length+1)+1=2+(2*zs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega

theorem subtraction_block (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys : List Bool)
    (hxy : binaryValue ys≤binaryValue xs) (q c : ℕ) (bits : ℕ → Bool) :
    let z := subDigits false xs ys
    let t := subCost false xs ys+2*z.length+1
    binaryValue z=binaryValue xs-binaryValue ys ∧ t≤5*(xs.length+ys.length)+6 ∧
      execution (subProgram a b d) O (subConfig (tripleRegisters R a b d xs ys []) 0 q c) bits t=
        subConfig (tripleRegisters R a b d z [] []) 16 q (c+t) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have h := subDigits_value false xs ys (by simpa using hxy)
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at h
    omega
  · have h := subDigits_length_cost false xs ys
    omega
  · rw [show subCost false xs ys+2*(subDigits false xs ys).length+1=
        subCost false xs ys+(2*(subDigits false xs ys).length+1) by omega,execution_add]
    rw [show (0 : Fin 17)=(if false then 1 else 0) by rfl,sub_build a b d hab had hbd]
    simp only [List.append_nil]
    rw [←List.length_reverse (as:=subDigits false xs ys),sub_restore a b d hab had hbd]
    simp only [List.reverse_reverse,List.length_reverse,List.append_nil]
    congr 1 ; omega

end

section

variable {k s t n : ℕ}
lemma execution_relabel_before_any_halt (P : Program k s) (Q : Program k t)
    (e : Fin (s+1) → Fin (t+1))
    (h : ∀ i,P i≠.halt → Q (e i)=(P i).relabel e) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ)
    (hu : (execution P O c bits u).output=none) :
    execution Q O (relabelConfig e c) bits u=relabelConfig e (execution P O c bits u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hn := machineStep_none_pre P O (bits u) (execution P O c bits u) hu
    have hh := machineStep_none_not_halt P O (bits u) (execution P O c bits u) hu
    simp only [execution,ih hn]
    exact machineStep_relabel P Q e O _ _ (h _ hh)

lemma execution_of_output (P : Program k s) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ) (h : c.output.isSome) :
    execution P O c bits u=c := by
  induction u with
  | zero => rfl
  | succ u ih => simp [execution,ih,machineStep,h]
lemma execution_extend_output (P : Program k s) (O : IndependenceOracle n)
    (c : MachineConfig k s) (bits : ℕ → Bool) (u B : ℕ) (hu : u≤B)
    (h : (execution P O c bits u).output.isSome) :
    execution P O c bits B=execution P O c bits u := by
  rw [show B=u+(B-u) by omega,execution_add]
  exact execution_of_output P O _ _ _ h

end

section

variable {k n : ℕ}
@[simp] lemma workReg_ne05 : (0 : Fin (k+8))≠5 := workReg_ne (a:=0) (b:=5) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne06 : (0 : Fin (k+8))≠6 := workReg_ne (a:=0) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne15 : (1 : Fin (k+8))≠5 := workReg_ne (a:=1) (b:=5) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne16 : (1 : Fin (k+8))≠6 := workReg_ne (a:=1) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne25 : (2 : Fin (k+8))≠5 := workReg_ne (a:=2) (b:=5) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne26 : (2 : Fin (k+8))≠6 := workReg_ne (a:=2) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne35 : (3 : Fin (k+8))≠5 := workReg_ne (a:=3) (b:=5) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne36 : (3 : Fin (k+8))≠6 := workReg_ne (a:=3) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne45 : (4 : Fin (k+8))≠5 := workReg_ne (a:=4) (b:=5) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne46 : (4 : Fin (k+8))≠6 := workReg_ne (a:=4) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne50 : (5 : Fin (k+8))≠0 := workReg_ne (a:=5) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne51 : (5 : Fin (k+8))≠1 := workReg_ne (a:=5) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne52 : (5 : Fin (k+8))≠2 := workReg_ne (a:=5) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne53 : (5 : Fin (k+8))≠3 := workReg_ne (a:=5) (b:=3) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne54 : (5 : Fin (k+8))≠4 := workReg_ne (a:=5) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne56 : (5 : Fin (k+8))≠6 := workReg_ne (a:=5) (b:=6) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne60 : (6 : Fin (k+8))≠0 := workReg_ne (a:=6) (b:=0) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne61 : (6 : Fin (k+8))≠1 := workReg_ne (a:=6) (b:=1) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne62 : (6 : Fin (k+8))≠2 := workReg_ne (a:=6) (b:=2) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne63 : (6 : Fin (k+8))≠3 := workReg_ne (a:=6) (b:=3) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne64 : (6 : Fin (k+8))≠4 := workReg_ne (a:=6) (b:=4) (by omega) (by omega) (by omega)
@[simp] lemma workReg_ne65 : (6 : Fin (k+8))≠5 := workReg_ne (a:=6) (b:=5) (by omega) (by omega) (by omega)
def divRegisters (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool) : Fin (k+8) → List Bool :=
  fun i => if i=0 then xs else if i=1 then ys else if i=2 then zs else if i=3 then ws
    else if i=4 then [] else if i=5 then as else if i=6 then bs else R i
lemma divRegisters_copyR_in (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws as bs) 2 4 5 zs [] as=divRegisters R xs ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_copyR_out (R : Fin (k+8) → List Bool) (xs ys zs ws bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws [] bs) 2 4 5 zs [] zs=divRegisters R xs ys zs ws zs bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_copyD_in (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws as bs) 1 4 6 ys [] bs=divRegisters R xs ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_copyD_out (R : Fin (k+8) → List Bool) (xs ys zs ws as : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws as []) 1 4 6 ys [] ys=divRegisters R xs ys zs ws as ys := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_compare_in (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    pairRegisters (divRegisters R xs ys zs ws as bs) 5 6 as bs=divRegisters R xs ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,pairRegisters]
lemma divRegisters_compare_out (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    pairRegisters (divRegisters R xs ys zs ws as bs) 5 6 [] []=divRegisters R xs ys zs ws [] [] := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,pairRegisters]
lemma divRegisters_copyS_in (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws as bs) 1 4 5 ys [] as=divRegisters R xs ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_copyS_out (R : Fin (k+8) → List Bool) (xs ys zs ws bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws [] bs) 1 4 5 ys [] ys=divRegisters R xs ys zs ws ys bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_sub_in (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool)  :
    tripleRegisters (divRegisters R xs ys zs ws as bs) 2 5 4 zs as []=divRegisters R xs ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_sub_out (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool) (us : List Bool) :
    tripleRegisters (divRegisters R xs ys zs ws as bs) 2 5 4 us [] []=divRegisters R xs ys us ws [] bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,tripleRegisters,pairRegisters]
lemma divRegisters_update0 (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool) (us : List Bool) :
    Function.update (divRegisters R xs ys zs ws as bs) 0 us=divRegisters R us ys zs ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,]
lemma divRegisters_update2 (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool) (us : List Bool) :
    Function.update (divRegisters R xs ys zs ws as bs) 2 us=divRegisters R xs ys us ws as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,]
lemma divRegisters_update3 (R : Fin (k+8) → List Bool) (xs ys zs ws as bs : List Bool) (us : List Bool) :
    Function.update (divRegisters R xs ys zs ws as bs) 3 us=divRegisters R xs ys zs us as bs := by
  funext i
  by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> by_cases h2 : i=2 <;> by_cases h3 : i=3 <;> by_cases h4 : i=4 <;> by_cases h5 : i=5 <;> by_cases h6 : i=6 <;>
    simp_all [divRegisters,]
def divCopies : Program k 16 := concatProgram (copyProgram 2 4 5) (copyProgram 1 4 6)
def divCheck : Program k 25 := concatProgram divCopies (compareProgram 5 6)
def divSubtract : Program k 24 := concatProgram (copyProgram 1 4 5) (subProgram 2 5 4)
def divCopiesConfig (R : Fin (k+8) → List Bool) (pc : Fin 17) (q c : ℕ) : MachineConfig k 16 := ⟨R,pc,none,q,c⟩
def divCheckConfig (R : Fin (k+8) → List Bool) (pc : Fin 26) (q c : ℕ) : MachineConfig k 25 := ⟨R,pc,none,q,c⟩
def divSubtractConfig (R : Fin (k+8) → List Bool) (pc : Fin 25) (q c : ℕ) : MachineConfig k 24 := ⟨R,pc,none,q,c⟩
lemma divCopies_exit : (divCopies : Program k 16) (lastLabel 16)=.halt := by
  simp [divCopies,concatProgram,lastLabel,copyProgram,Instruction.relabel]
lemma divSubtract_exit : (divSubtract : Program k 24) (lastLabel 24)=.halt := by
  simp [divSubtract,concatProgram,lastLabel,subProgram,Instruction.relabel]
lemma divCopies_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution divCopies O (divCopiesConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      ((5*zs.length+2)+(5*ys.length+2))=
      divCopiesConfig (divRegisters R xs ys zs ws zs ys) 16 q (c+((5*zs.length+2)+(5*ys.length+2))) := by
  have hc := copy_block (k:=k) (2 : Fin (k+8)) 4 5 (by simp) (by simp) (by simp)
    O (divRegisters R xs ys zs ws [] []) zs [] q c bits
  simp only [List.append_nil,divRegisters_copyR_in,divRegisters_copyR_out] at hc
  have hd := copy_block (k:=k) (1 : Fin (k+8)) 4 6 (by simp) (by simp) (by simp)
    O (divRegisters R xs ys zs ws zs []) ys [] q (c+(5*zs.length+2)) (fun i => bits (5*zs.length+2+i))
  simp only [List.append_nil,divRegisters_copyD_in,divRegisters_copyD_out] at hd
  have hh := concat_run (copyProgram (k:=k) 2 4 5) (copyProgram 1 4 6) (by rfl) O
    (copyConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits (5*zs.length+2) (5*ys.length+2)
    (by rw [hc]; rfl) (by rw [hc]; rfl)
  rw [hc] at hh
  have hre : restartControl (copyConfig (divRegisters R xs ys zs ws zs []) 8 q (c+5*zs.length+2))
      (0 : Fin 9)=copyConfig (divRegisters R xs ys zs ws zs []) 0 q (c+(5*zs.length+2)) := by
    simp [restartControl,copyConfig,Nat.add_assoc]
  rw [hre,hd] at hh
  simpa [divCopies,divCopiesConfig,copyConfig,relabelConfig,firstLabel,secondLabel,Nat.add_assoc] using hh

def divCheckCost (ys zs : List Bool) : ℕ := (5*zs.length+2)+(5*ys.length+2)+(2*max zs.length ys.length+2)
lemma divCheck_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution divCheck O (divCheckConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      (divCheckCost ys zs)=
      divCheckConfig (divRegisters R xs ys zs ws [] []) (if binaryValue zs<binaryValue ys then 25 else 24) q (c+divCheckCost ys zs) := by
  have hc := divCopies_run O R xs ys zs ws q c bits
  have hd := comparison_block (k:=k) (5 : Fin (k+8)) 6 (by simp) O
    (divRegisters R xs ys zs ws zs ys) zs ys q (c+((5*zs.length+2)+(5*ys.length+2)))
      (fun i => bits ((5*zs.length+2)+(5*ys.length+2)+i))
  dsimp only at hd
  simp only [divRegisters_compare_in,divRegisters_compare_out] at hd
  have hh := concat_run (divCopies : Program k 16) (compareProgram 5 6) divCopies_exit O
    (divCopiesConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      ((5*zs.length+2)+(5*ys.length+2)) (2*max zs.length ys.length+2)
      (by rw [hc]; rfl) (by rw [hc]; rfl)
  rw [hc] at hh
  have hre : restartControl (divCopiesConfig (divRegisters R xs ys zs ws zs ys) 16 q (c+((5*zs.length+2)+(5*ys.length+2))))
      (0 : Fin 10)=compareConfig (divRegisters R xs ys zs ws zs ys) 0 q (c+((5*zs.length+2)+(5*ys.length+2))) := rfl
  rw [hre,hd] at hh
  split_ifs at hh ⊢ <;> simpa [divCheck,divCheckCost,divCopiesConfig,divCheckConfig,compareConfig,relabelConfig,firstLabel,secondLabel,Nat.add_assoc] using hh

def divSubtractCost (ys zs : List Bool) : ℕ := (5*ys.length+2)+(subCost false zs ys+2*(subDigits false zs ys).length+1)
lemma divSubtract_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (hzy : binaryValue ys≤binaryValue zs) (q c : ℕ) (bits : ℕ → Bool) :
    execution divSubtract O (divSubtractConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      (divSubtractCost ys zs)=
      divSubtractConfig (divRegisters R xs ys (subDigits false zs ys) ws [] []) 24 q (c+divSubtractCost ys zs) := by
  have hc := copy_block (k:=k) (1 : Fin (k+8)) 4 5 (by simp) (by simp) (by simp)
    O (divRegisters R xs ys zs ws [] []) ys [] q c bits
  simp only [List.append_nil,divRegisters_copyS_in,divRegisters_copyS_out] at hc
  have hd := (subtraction_block (k:=k) (2 : Fin (k+8)) 5 4 (by simp) (by simp) (by simp)
    O (divRegisters R xs ys zs ws ys []) zs ys hzy q (c+(5*ys.length+2))
      (fun i => bits (5*ys.length+2+i))).2.2
  simp only [divRegisters_sub_in,divRegisters_sub_out] at hd
  have hh := concat_run (copyProgram (k:=k) 1 4 5) (subProgram 2 5 4) (by rfl) O
    (copyConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits (5*ys.length+2)
      (subCost false zs ys+2*(subDigits false zs ys).length+1)
      (by rw [hc]; rfl) (by rw [hc]; rfl)
  rw [hc] at hh
  have hre : restartControl (copyConfig (divRegisters R xs ys zs ws ys []) 8 q (c+5*ys.length+2))
      (0 : Fin 17)=subConfig (divRegisters R xs ys zs ws ys []) 0 q (c+(5*ys.length+2)) := by
    simp [restartControl,copyConfig,subConfig,Nat.add_assoc]
  rw [hre,hd] at hh
  simpa [divSubtract,divSubtractCost,divSubtractConfig,copyConfig,subConfig,relabelConfig,firstLabel,secondLabel,Nat.add_assoc] using hh

def divisionCheckLabel (i : Fin 26) : Fin 54 :=
  if h : i.val<24 then ⟨3+i.val,by omega⟩ else if i.val=24 then 27 else 52
def divisionSubLabel (i : Fin 25) : Fin 54 := ⟨27+i.val,by omega⟩
def divisionProgram : Program k 53 := fun i =>
  if i.val=0 then .pop 0 53 1 2
  else if i.val=1 then .push 2 false 3
  else if i.val=2 then .push 2 true 3
  else if h : i.val<27 then
    ((divCheck : Program k 25) ⟨i.val-3,by omega⟩).relabel divisionCheckLabel
  else if h : i.val<51 then
    ((divSubtract : Program k 24) ⟨i.val-27,by omega⟩).relabel divisionSubLabel
  else if i.val=51 then .push 3 true 0
  else if i.val=52 then .push 3 false 0
  else .halt
def divisionConfig (R : Fin (k+8) → List Bool) (pc : Fin 54) (q c : ℕ) : MachineConfig k 53 :=
  ⟨R,pc,none,q,c⟩
lemma division_check_table (i : Fin 26) (hi : (divCheck : Program k 25) i≠.halt) :
    (divisionProgram : Program k 53) (divisionCheckLabel i)=
      ((divCheck : Program k 25) i).relabel divisionCheckLabel := by
  have hil : i.val<24 := by
    by_contra hh
    have he : i=24 ∨ i=25 := by
      have hl := i.isLt
      rcases (show i.val=24 ∨ i.val=25 by omega) with h|h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases he with rfl|rfl <;> exact hi rfl
  simp [divisionCheckLabel,hil,divisionProgram,
    show ¬3+i.val=1 by omega,show ¬3+i.val=2 by omega,show 3+i.val<27 by omega]
lemma division_sub_table (i : Fin 25) (hi : i≠lastLabel 24) :
    (divisionProgram : Program k 53) (divisionSubLabel i)=
      ((divSubtract : Program k 24) i).relabel divisionSubLabel := by
  have hil : i.val<24 := by
    have hn : i.val≠24 := by intro h; exact hi (Fin.ext h)
    omega
  simp [divisionSubLabel,divisionProgram,
    show ¬27+i.val=1 by omega,show ¬27+i.val=2 by omega,
    show ¬27+i.val<27 by omega,show 27+i.val<51 by omega]
lemma division_check_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution divisionProgram O (divisionConfig (divRegisters R xs ys zs ws [] []) 3 q c) bits
      (divCheckCost ys zs)=divisionConfig (divRegisters R xs ys zs ws [] [])
        (if binaryValue zs<binaryValue ys then 52 else 27) q (c+divCheckCost ys zs) := by
  have h := execution_relabel_before_any_halt (divCheck : Program k 25) divisionProgram divisionCheckLabel
    division_check_table O (divCheckConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      (divCheckCost ys zs) (by rw [divCheck_run]; rfl)
  rw [divCheck_run] at h
  split_ifs at h ⊢ <;> simpa [relabelConfig,divCheckConfig,divisionConfig,divisionCheckLabel] using h
lemma division_sub_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (hzy : binaryValue ys≤binaryValue zs) (q c : ℕ) (bits : ℕ → Bool) :
    execution divisionProgram O (divisionConfig (divRegisters R xs ys zs ws [] []) 27 q c) bits
      (divSubtractCost ys zs)=divisionConfig (divRegisters R xs ys (subDigits false zs ys) ws [] [])
        51 q (c+divSubtractCost ys zs) := by
  have h := execution_relabel_before_halt (divSubtract : Program k 24) divisionProgram divisionSubLabel
    (lastLabel 24) divSubtract_exit division_sub_table O
    (divSubtractConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits (divSubtractCost ys zs)
    (by rw [divSubtract_run O R xs ys zs ws hzy]; rfl)
  rw [divSubtract_run O R xs ys zs ws hzy] at h
  simpa [relabelConfig,divSubtractConfig,divisionConfig,divisionSubLabel] using h

def divisionRemainder (ys zs : List Bool) : List Bool :=
  if binaryValue zs<binaryValue ys then zs else subDigits false zs ys
def divisionDigit (ys zs : List Bool) : Bool := decide (binaryValue ys≤binaryValue zs)
def divisionDigitCost (ys zs : List Bool) : ℕ :=
  2+divCheckCost ys zs+(if binaryValue zs<binaryValue ys then 0 else divSubtractCost ys zs)+1
lemma division_digit_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (x : Bool) (xs ys zs ws : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution divisionProgram O (divisionConfig (divRegisters R (x::xs) ys zs ws [] []) 0 q c) bits
      (divisionDigitCost ys (x::zs))=
      divisionConfig (divRegisters R xs ys (divisionRemainder ys (x::zs))
        (divisionDigit ys (x::zs)::ws) [] []) 0 q (c+divisionDigitCost ys (x::zs)) := by
  have hp : execution divisionProgram O
      (divisionConfig (divRegisters R (x::xs) ys zs ws [] []) 0 q c) bits 2=
      divisionConfig (divRegisters R xs ys (x::zs) ws [] []) 3 q (c+2) := by
    cases x <;> simp [execution,machineStep,divisionProgram,divisionConfig,
      divRegisters_update0,divRegisters_update2,divRegisters]
  unfold divisionDigitCost
  rw [show 2+divCheckCost ys (x::zs)+(if binaryValue (x::zs)<binaryValue ys then 0 else divSubtractCost ys (x::zs))+1=
    2+(divCheckCost ys (x::zs)+((if binaryValue (x::zs)<binaryValue ys then 0 else divSubtractCost ys (x::zs))+1)) by omega]
  rw [execution_add,hp,execution_add,division_check_run]
  by_cases hl : binaryValue (x::zs)<binaryValue ys
  · have hn : ¬binaryValue ys≤binaryValue (x::zs) := by omega
    simp [hl,divisionRemainder,divisionDigit,hn,execution,machineStep,divisionProgram,divisionConfig,
      divRegisters_update3,divRegisters,Nat.add_assoc]
  · have hn : binaryValue ys≤binaryValue (x::zs) := by omega
    simp only [hl,ite_false]
    rw [execution_add,division_sub_run O R xs ys (x::zs) ws hn]
    simp [divisionRemainder,divisionDigit,hl,hn,execution,machineStep,divisionProgram,divisionConfig,
      divRegisters_update3,divRegisters,Nat.add_assoc]

def divisionWords : List Bool → List Bool → List Bool → List Bool → List Bool × List Bool
  | [],_,zs,ws => (zs,ws)
  | x::xs,ys,zs,ws => divisionWords xs ys (divisionRemainder ys (x::zs)) (divisionDigit ys (x::zs)::ws)
def divisionCost : List Bool → List Bool → List Bool → ℕ
  | [],_,_ => 1
  | x::xs,ys,zs => divisionDigitCost ys (x::zs)+divisionCost xs ys (divisionRemainder ys (x::zs))

theorem division_machine_run (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys zs ws : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution divisionProgram O (divisionConfig (divRegisters R xs ys zs ws [] []) 0 q c) bits
      (divisionCost xs ys zs)=divisionConfig
        (divRegisters R [] ys (divisionWords xs ys zs ws).1 (divisionWords xs ys zs ws).2 [] [])
        53 q (c+divisionCost xs ys zs) := by
  induction xs generalizing zs ws c bits with
  | nil => simp [divisionCost,divisionWords,execution,machineStep,divisionProgram,divisionConfig,divRegisters]
  | cons x xs ih =>
    rw [divisionCost,execution_add,division_digit_run,ih]
    simp only [divisionWords,Nat.add_assoc]

lemma binaryValue_append (xs ys : List Bool) :
    binaryValue (xs++ys)=binaryValue xs+2^xs.length*binaryValue ys := by
  induction xs with
  | nil => simp [binaryValue]
  | cons x xs ih =>
    simp only [List.cons_append,binaryValue,ih,List.length_cons,pow_succ]
    ring

def streamValue : List Bool → ℕ → ℕ
  | [],a => a
  | x::xs,a => streamValue xs (2*a+(if x then 1 else 0))
lemma streamValue_eq (xs : List Bool) (a : ℕ) :
    streamValue xs a=binaryValue xs.reverse+2^xs.length*a := by
  induction xs generalizing a with
  | nil => simp [streamValue,binaryValue]
  | cons x xs ih =>
    simp only [streamValue,ih,List.reverse_cons,binaryValue_append,List.length_reverse,
      List.length_cons,pow_succ,binaryValue]
    ring
lemma division_step_math (x : Bool) (ys zs : List Bool) (hr : binaryValue zs<binaryValue ys) :
    binaryValue (divisionRemainder ys (x::zs))<binaryValue ys ∧
      binaryValue (divisionRemainder ys (x::zs))+
        binaryValue ys*(if divisionDigit ys (x::zs) then 1 else 0)=binaryValue (x::zs) := by
  by_cases hl : binaryValue (x::zs)<binaryValue ys
  · have hn : ¬binaryValue ys≤binaryValue (x::zs) := by omega
    simp [divisionRemainder,divisionDigit,hl,hn]
  · have hn : binaryValue ys≤binaryValue (x::zs) := by omega
    have hv := subDigits_value false (x::zs) ys (by simpa using hn)
    simp only [Bool.false_eq_true,ite_false,Nat.add_zero] at hv
    simp only [divisionRemainder,divisionDigit,hl,ite_false,hn,decide_true,ite_true,Nat.mul_one]
    refine ⟨?_,hv⟩
    cases x <;> simp [binaryValue] at hv <;> omega
lemma divisionWords_invariant (xs ys zs ws : List Bool) (hr : binaryValue zs<binaryValue ys) :
    binaryValue (divisionWords xs ys zs ws).1+binaryValue ys*binaryValue (divisionWords xs ys zs ws).2=
      streamValue xs (binaryValue zs+binaryValue ys*binaryValue ws) ∧
      binaryValue (divisionWords xs ys zs ws).1<binaryValue ys := by
  induction xs generalizing zs ws with
  | nil => exact ⟨rfl,hr⟩
  | cons x xs ih =>
    have hd := division_step_math x ys zs hr
    have hi := ih (divisionRemainder ys (x::zs)) (divisionDigit ys (x::zs)::ws) hd.1
    simp only [divisionWords]
    refine ⟨?_,hi.2⟩
    rw [hi.1,streamValue]
    congr 1
    simp only [binaryValue]
    have hv := hd.2
    simp only [binaryValue] at hv
    nlinarith

theorem divisionWords_correct (xs ys : List Bool) (hy : 0<binaryValue ys) :
    binaryValue (divisionWords xs ys [] []).1=binaryValue xs.reverse%binaryValue ys ∧
      binaryValue (divisionWords xs ys [] []).2=binaryValue xs.reverse/binaryValue ys := by
  have h := divisionWords_invariant xs ys [] [] (by simpa [binaryValue] using hy)
  simp only [binaryValue,Nat.mul_zero,Nat.add_zero,streamValue_eq] at h
  constructor
  · rw [←h.1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.2]
  · rw [←h.1,Nat.add_mul_div_left _ _ hy,Nat.div_eq_of_lt h.2,Nat.zero_add]

lemma subDigits_length (c : Bool) (xs ys : List Bool) :
    (subDigits c xs ys).length=max xs.length ys.length := by
  induction xs generalizing c ys with
  | nil =>
    induction ys generalizing c with
    | nil => simp [subDigits]
    | cons y ys ih => simp [subDigits,ih]
  | cons x xs ih =>
    cases ys with
    | nil => simp [subDigits,ih]
    | cons y ys => simp [subDigits,ih,max_add_add_right]
lemma divisionRemainder_length (ys zs : List Bool) :
    (divisionRemainder ys zs).length ≤ max zs.length ys.length := by
  unfold divisionRemainder
  split_ifs
  · exact Nat.le_max_left _ _
  · exact (subDigits_length false zs ys).le
lemma divCheckCost_bound (ys zs : List Bool) :
    divCheckCost ys zs≤12*max ys.length zs.length+6 := by
  have hy := Nat.le_max_left ys.length zs.length
  have hz := Nat.le_max_right ys.length zs.length
  unfold divCheckCost
  rw [Nat.max_comm zs.length ys.length]
  omega
lemma divSubtractCost_bound (ys zs : List Bool) :
    divSubtractCost ys zs≤13*max ys.length zs.length+6 := by
  have hy := Nat.le_max_left ys.length zs.length
  have hz := Nat.le_max_right ys.length zs.length
  have h := (subDigits_length_cost false zs ys).2
  unfold divSubtractCost
  rw [subDigits_length,Nat.max_comm zs.length ys.length]
  omega
lemma divisionDigitCost_bound (ys zs : List Bool) :
    divisionDigitCost ys zs≤25*max ys.length zs.length+15 := by
  have hc := divCheckCost_bound ys zs
  have hs := divSubtractCost_bound ys zs
  unfold divisionDigitCost
  split_ifs <;> omega
lemma divisionCost_bound (xs ys zs : List Bool) (K : ℕ) (hy : ys.length≤K) (hz : zs.length≤K) :
    divisionCost xs ys zs≤40*xs.length*(K+xs.length+1)+1 := by
  induction xs generalizing zs K with
  | nil => simp [divisionCost]
  | cons x xs ih =>
    have hl : max ys.length (x::zs).length≤K+1 := by simp only [List.length_cons]; omega
    have hr : (divisionRemainder ys (x::zs)).length≤K+1 := by
      have hh := divisionRemainder_length ys (x::zs)
      rw [Nat.max_comm] at hh
      exact hh.trans hl
    have hc := (divisionDigitCost_bound ys (x::zs)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 25 hl) 15)
    have ht := ih (divisionRemainder ys (x::zs)) (K+1) (by omega) hr
    simp only [divisionCost,List.length_cons]
    nlinarith

theorem division_block (O : IndependenceOracle n) (R : Fin (k+8) → List Bool)
    (xs ys : List Bool) (hy : 0<binaryValue ys) (q c : ℕ) (bits : ℕ → Bool) :
    let t := divisionCost xs ys []
    let z := divisionWords xs ys [] []
    t≤40*xs.length*(ys.length+xs.length+1)+1 ∧
      binaryValue z.1=binaryValue xs.reverse%binaryValue ys ∧
      binaryValue z.2=binaryValue xs.reverse/binaryValue ys ∧
      execution divisionProgram O (divisionConfig (divRegisters R xs ys [] [] [] []) 0 q c) bits t=
        divisionConfig (divRegisters R [] ys z.1 z.2 [] []) 53 q (c+t) := by
  dsimp only
  exact ⟨divisionCost_bound xs ys [] ys.length le_rfl (by simp),
    (divisionWords_correct xs ys hy).1,(divisionWords_correct xs ys hy).2,
    division_machine_run O R xs ys [] [] q c bits⟩

end

section

variable {k s n : ℕ}
def Instruction.renameRegisters (e : Equiv.Perm (Fin (k+8))) : Instruction k s → Instruction k s
  | .push i b j => .push (e i) b j
  | .pop i a b c => .pop (e i) a b c
  | .coin a b => .coin a b
  | .query w i a b => .query w (e i) a b
  | .halt => .halt
def renameProgram (e : Equiv.Perm (Fin (k+8))) (P : Program k s) : Program k s :=
  fun i => (P i).renameRegisters e
def renameConfig (e : Equiv.Perm (Fin (k+8))) (c : MachineConfig k s) : MachineConfig k s :=
  ⟨fun i => c.registers (e.symm i),c.control,c.output,c.oracleCalls,c.bitOperations⟩
lemma rename_update (e : Equiv.Perm (Fin (k+8))) (R : Fin (k+8) → List Bool) (j : Fin (k+8)) (z : List Bool) :
    Function.update (fun i => R (e.symm i)) (e j) z=(fun i => Function.update R j z (e.symm i)) := by
  funext i
  by_cases hi : i=e j
  · subst i; simp
  · have hj : e.symm i≠j := by intro h; apply hi; simpa using congrArg e h
    simp [Function.update,hi,hj]
lemma machineStep_rename (e : Equiv.Perm (Fin (k+8))) (P : Program k s)
    (O : IndependenceOracle n) (b : Bool) (c : MachineConfig k s) (h : P c.control≠.halt) :
    machineStep (renameProgram e P) O b (renameConfig e c)=renameConfig e (machineStep P O b c) := by
  cases hc : c.output with
  | some z => simp [machineStep,renameConfig,hc]
  | none =>
    cases hp : P c.control with
    | push i b j => simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters,rename_update]
    | pop i x y z =>
      cases hl : c.registers i with
      | nil => simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters,hl]
      | cons a l => cases a <;> simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters,hl,rename_update]
    | coin x y => cases b <;> simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters]
    | query w i x y =>
      by_cases hl : (c.registers i).length=n
      · simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters,hl]
      · simp [machineStep,renameConfig,hc,renameProgram,hp,Instruction.renameRegisters,hl]
    | halt => exact (h hp).elim

theorem execution_rename_before_halt (e : Equiv.Perm (Fin (k+8))) (P : Program k s)
    (O : IndependenceOracle n) (c : MachineConfig k s) (bits : ℕ → Bool) (u : ℕ)
    (hu : (execution P O c bits u).output=none) :
    execution (renameProgram e P) O (renameConfig e c) bits u=renameConfig e (execution P O c bits u) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have hn := machineStep_none_pre P O (bits u) (execution P O c bits u) hu
    have hh := machineStep_none_not_halt P O (bits u) (execution P O c bits u) hu
    simp only [execution,ih hn]
    exact machineStep_rename e P O _ _ hh

end

variable {k n : ℕ}
def bitFrame : List Bool → List Bool
  | [] => [true]
  | b::bs => false::b::bitFrame bs
lemma bitFrame_length (bs : List Bool) : (bitFrame bs).length=2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bitFrame,ih]; omega
lemma bitFrame_append (xs ys : List Bool) :
    bitFrame (xs++ys)=(xs.flatMap (fun b => [false,b]))++bitFrame ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bitFrame,ih]
lemma bitFrame_reverse_cons (b : Bool) (bs : List Bool) :
    bitFrame (b::bs).reverse=(bs.reverse.flatMap (fun x => [false,x]))++[false,b,true] := by
  rw [List.reverse_cons,bitFrame_append]
  rfl

def framePackProgram (a d : Fin (k+8)) : Program k 5 := fun pc =>
  match pc.val with
  | 0 => .push d true 1
  | 1 => .pop a 5 2 3
  | 2 => .push d false 4
  | 3 => .push d true 4
  | 4 => .push d false 1
  | _ => .halt
def frameConfig (R : Fin (k+8) → List Bool) (pc : Fin 6) (q c : ℕ) : MachineConfig k 5 :=
  ⟨R,pc,none,q,c⟩
lemma frame_pack_scan (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ts : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (framePackProgram a d) O (frameConfig (pairRegisters R a d xs ts) 1 q c) bits
      (3*xs.length+1)=frameConfig (pairRegisters R a d []
        ((xs.reverse.flatMap (fun b => [false,b]))++ts)) 5 q (c+3*xs.length+1) := by
  induction xs generalizing ts c bits with
  | nil => simp [execution,machineStep,framePackProgram,frameConfig,pairRegisters_a _ _ _ had]
  | cons x xs ih =>
    have ht : execution (framePackProgram a d) O (frameConfig (pairRegisters R a d (x::xs) ts) 1 q c) bits 3=
        frameConfig (pairRegisters R a d xs (false::x::ts)) 1 q (c+3) := by
      cases x <;> simp [execution,machineStep,framePackProgram,frameConfig,
        pairRegisters_a _ _ _ had,pairRegisters_b,pairRegisters_update_a _ _ _ had,pairRegisters_update_b]
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,List.append_assoc,List.cons_append,List.nil_append]
    congr 1 ; omega

theorem frame_pack_block (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ts : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (framePackProgram a d) O (frameConfig (pairRegisters R a d xs ts) 0 q c) bits
      (3*xs.length+2)=frameConfig (pairRegisters R a d [] (bitFrame xs.reverse++ts)) 5 q (c+3*xs.length+2) := by
  have ht : execution (framePackProgram a d) O (frameConfig (pairRegisters R a d xs ts) 0 q c) bits 1=
      frameConfig (pairRegisters R a d xs (true::ts)) 1 q (c+1) := by
    simp [execution,machineStep,framePackProgram,frameConfig,pairRegisters_b,pairRegisters_update_b]
  rw [show 3*xs.length+2=1+(3*xs.length+1) by omega,execution_add,ht,frame_pack_scan a d had]
  have hf : bitFrame xs.reverse=(xs.reverse.flatMap (fun b => [false,b]))++[true] := by
    simpa [bitFrame] using bitFrame_append xs.reverse []
  simp only [hf,List.append_assoc,List.singleton_append]
  congr 1 ; omega

def frameUnpackProgram (a d : Fin (k+8)) : Program k 5 := fun pc =>
  match pc.val with
  | 0 => .pop a 5 1 4
  | 1 => .pop a 5 2 3
  | 2 => .push d false 0
  | 3 => .push d true 0
  | _ => .halt

theorem frame_unpack_block (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ts zs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (frameUnpackProgram a d) O
      (frameConfig (pairRegisters R a d (bitFrame xs++ts) zs) 0 q c) bits (3*xs.length+1)=
      frameConfig (pairRegisters R a d ts (xs.reverse++zs)) 4 q (c+3*xs.length+1) := by
  induction xs generalizing zs c bits with
  | nil => simp [bitFrame,execution,machineStep,frameUnpackProgram,frameConfig,
      pairRegisters_a _ _ _ had,pairRegisters_update_a _ _ _ had]
  | cons x xs ih =>
    have ht : execution (frameUnpackProgram a d) O
        (frameConfig (pairRegisters R a d (bitFrame (x::xs)++ts) zs) 0 q c) bits 3=
        frameConfig (pairRegisters R a d (bitFrame xs++ts) (x::zs)) 0 q (c+3) := by
      cases x <;> simp [bitFrame,execution,machineStep,frameUnpackProgram,frameConfig,
        pairRegisters_a _ _ _ had,pairRegisters_b,pairRegisters_update_a _ _ _ had,pairRegisters_update_b]
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1 ; omega

theorem frame_unpack_packed (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ts : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (frameUnpackProgram a d) O
      (frameConfig (pairRegisters R a d (bitFrame xs.reverse++ts) []) 0 q c) bits (3*xs.length+1)=
      frameConfig (pairRegisters R a d ts xs) 4 q (c+3*xs.length+1) := by
  simpa using frame_unpack_block a d had O R xs.reverse ts [] q c bits

end

namespace MachineCode
abbrev Registers (k : ℕ) := Fin (k+8) → List Bool
structure Block (k : ℕ) where
  size : ℕ
  code : Program k size
  exit_halt : code (lastLabel size) = .halt

def state {k s : ℕ} (R : Registers k) (pc : Fin (s+1)) (q w : ℕ) : MachineConfig k s :=
  ⟨R,pc,none,q,w⟩

def Runs {k n : ℕ} (p : Block k) (O : IndependenceOracle n) (bits : ℕ → Bool)
    (R R' : Registers k) (t q w : ℕ) : Prop :=
  ∀ q₀ w₀, execution p.code O (state R 0 q₀ w₀) bits t =
    state R' (lastLabel p.size) (q₀+q) (w₀+w)

def skip (k : ℕ) : Block k := ⟨0,fun _ => .halt,rfl⟩
lemma runs_skip {k n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool) (R : Registers k) :
    Runs (skip k) O bits R R 0 0 0 := by
  intro q w
  rfl

def seq {k : ℕ} (p q : Block k) : Block k where
  size := p.size+q.size
  code := concatProgram p.code q.code
  exit_halt := by
    have he : lastLabel (p.size+q.size)=secondLabel p.size q.size (lastLabel q.size) := by
      apply Fin.ext; rfl
    rw [he,concatProgram_second,q.exit_halt]
    rfl
lemma runs_seq {k n : ℕ} {p q : Block k} (O : IndependenceOracle n) (bits : ℕ → Bool)
    {R S T : Registers k} {u v a b c d : ℕ}
    (hp : Runs p O bits R S u a b)
    (hq : Runs q O (fun i => bits (u+i)) S T v c d) :
    Runs (seq p q) O bits R T (u+v) (a+c) (b+d) := by
  intro q₀ w₀
  have ep := hp q₀ w₀
  have en : (execution p.code O (state R 0 q₀ w₀) bits u).output=none := by rw [ep]; rfl
  have ec : (execution p.code O (state R 0 q₀ w₀) bits u).control=lastLabel p.size := by rw [ep]; rfl
  have h := concat_run p.code q.code p.exit_halt O (state R 0 q₀ w₀) bits u v en ec
  rw [ep] at h
  have eh := hq (q₀+a) (w₀+b)
  change execution q.code O (restartControl (state S (lastLabel p.size) (q₀+a) (w₀+b)) 0)
    (fun i => bits (u+i)) v = _ at eh
  rw [eh] at h
  change execution (concatProgram p.code q.code) O (state R 0 q₀ w₀) bits (u+v) =
    state T (lastLabel (p.size+q.size)) (q₀+(a+c)) (w₀+(b+d))
  simpa [state,relabelConfig,firstLabel,secondLabel,lastLabel,Nat.add_assoc] using h

def push {k : ℕ} (a : Fin (k+8)) (b : Bool) : Block k where
  size := 1
  code := fun pc => if pc=0 then .push a b 1 else .halt
  exit_halt := by simp [lastLabel]
lemma runs_push {k n : ℕ} (O : IndependenceOracle n) (bits : ℕ → Bool)
    (R : Registers k) (a : Fin (k+8)) (b : Bool) :
    Runs (push a b) O bits R (Function.update R a (b::R a)) 1 0 1 := by
  intro q w
  rfl

inductive Test (k : ℕ) where
  | pop (a : Fin (k+8)) (empty zero one : Bool)
  | query (which : Bool) (a : Fin (k+8))
  | coin

def Test.instruction {k s : ℕ} (test : Test k) (no yes : Fin (s+1)) : Instruction k s :=
  match test with
  | .pop a e z o => .pop a (if e then yes else no) (if z then yes else no) (if o then yes else no)
  | .query which a => .query which a no yes
  | .coin => .coin no yes

def Test.result {k n : ℕ} (test : Test k) (O : IndependenceOracle n) (bit : Bool)
    (R : Registers k) : Option (Bool × Registers k) :=
  match test with
  | .pop a e z o => match R a with
    | [] => some (e,R)
    | b::xs => some ((if b then o else z),Function.update R a xs)
  | .query which a => if (R a).length=n then
      some (O which (fun i => (R a)[i.val]?.getD false),R) else none
  | .coin => some (bit,R)

def Test.queries {k : ℕ} : Test k → ℕ
  | .query _ _ => 1
  | _ => 0

def Test.work {k : ℕ} (test : Test k) (n : ℕ) (R : Registers k) : ℕ :=
  match test with
  | .query _ a => (R a).length+n+1
  | _ => 1

lemma test_step {k s n : ℕ} (test : Test k) (O : IndependenceOracle n) (bit : Bool)
    (P : Program k s) (pc no yes : Fin (s+1)) (hP : P pc=test.instruction no yes)
    (R R' : Registers k) (b : Bool) (h : test.result O bit R=some (b,R')) (q w : ℕ) :
    machineStep P O bit (state R pc q w)=
      state R' (if b then yes else no) (q+test.queries) (w+test.work n R) := by
  cases test with
  | pop a e z o =>
    cases ha : R a with
    | nil =>
      simp only [Test.result,ha,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp [machineStep,state,hP,Test.instruction,ha,Test.queries,Test.work]
    | cons x xs =>
      simp only [Test.result,ha,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      cases x <;> simp [machineStep,state,hP,Test.instruction,ha,Test.queries,Test.work]
  | query which a =>
    simp only [Test.result] at h
    split_ifs at h with hn
    · simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simp [machineStep,state,hP,Test.instruction,hn,Test.queries,Test.work,Nat.add_assoc]
  | coin =>
    simp only [Test.result,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp [machineStep,state,hP,Test.instruction,Test.queries,Test.work]

def noLabel (s t : ℕ) (i : Fin (s+1)) : Fin (s+t+2) :=
  if i.val=s then lastLabel (s+t+1) else ⟨i.val+1,by omega⟩
def yesLabel (s t : ℕ) (i : Fin (t+1)) : Fin (s+t+2) :=
  if i.val=t then lastLabel (s+t+1) else ⟨s+i.val+1,by omega⟩
lemma noLabel_exit (s t : ℕ) : noLabel s t (lastLabel s)=lastLabel (s+t+1) := by
  simp [noLabel,lastLabel]
lemma yesLabel_exit (s t : ℕ) : yesLabel s t (lastLabel t)=lastLabel (s+t+1) := by
  simp [yesLabel,lastLabel]

def fork {k : ℕ} (test : Test k) (p q : Block k) : Block k where
  size := p.size+q.size+1
  code := fun pc =>
    if pc.val=0 then test.instruction (noLabel p.size q.size 0) (yesLabel p.size q.size 0)
    else if h : pc.val≤p.size then
      (p.code ⟨pc.val-1,by omega⟩).relabel (noLabel p.size q.size)
    else if h : pc.val≤p.size+q.size then
      (q.code ⟨pc.val-p.size-1,by omega⟩).relabel (yesLabel p.size q.size)
    else .halt
  exit_halt := by simp [lastLabel,show ¬p.size+q.size+1≤p.size by omega]
lemma fork_head {k : ℕ} (test : Test k) (p q : Block k) :
    (fork test p q).code 0=test.instruction (noLabel p.size q.size 0) (yesLabel p.size q.size 0) := by
  simp [fork]
lemma fork_no {k : ℕ} (test : Test k) (p q : Block k) (i : Fin (p.size+1)) (hi : i≠lastLabel p.size) :
    (fork test p q).code (noLabel p.size q.size i)=(p.code i).relabel (noLabel p.size q.size) := by
  have hv : i.val≠p.size := by intro h; exact hi (Fin.ext h)
  have hv' : i.val+1≤p.size := by omega
  simp [fork,noLabel,hv,hv']
lemma fork_yes {k : ℕ} (test : Test k) (p q : Block k) (i : Fin (q.size+1)) (hi : i≠lastLabel q.size) :
    (fork test p q).code (yesLabel p.size q.size i)=(q.code i).relabel (yesLabel p.size q.size) := by
  have hv : i.val≠q.size := by intro h; exact hi (Fin.ext h)
  have hv' : p.size+i.val+1≤p.size+q.size := by omega
  simp [fork,yesLabel,hv,show ¬p.size+i.val+1≤p.size by omega,hv',show p.size+i.val+1-p.size-1=i.val by omega]

lemma fork_run_no {k n : ℕ} (test : Test k) (p q : Block k) (O : IndependenceOracle n)
    (bits : ℕ → Bool) {R S T : Registers k} {t a b : ℕ}
    (ht : test.result O (bits 0) R=some (false,S))
    (hp : Runs p O (fun i => bits (1+i)) S T t a b) :
    Runs (fork test p q) O bits R T (1+t) (test.queries+a) (test.work n R+b) := by
  intro q₀ w₀
  have first := test_step test O (bits 0) (fork test p q).code 0 _ _ (fork_head test p q) R S false ht q₀ w₀
  have er := hp (q₀+test.queries) (w₀+test.work n R)
  have en : (execution p.code O (state S 0 (q₀+test.queries) (w₀+test.work n R))
      (fun i => bits (1+i)) t).output=none := by rw [er]; rfl
  have rel := execution_relabel_before_halt p.code (fork test p q).code (noLabel p.size q.size)
    (lastLabel p.size) p.exit_halt (fork_no test p q) O _ (fun i => bits (1+i)) t en
  rw [er] at rel
  rw [execution_add]
  change execution (fork test p q).code O
    (machineStep (fork test p q).code O (bits 0) (state R 0 q₀ w₀)) (fun i => bits (1+i)) t = _
  rw [first]
  change execution (fork test p q).code O
    (relabelConfig (noLabel p.size q.size) (state S 0 (q₀+test.queries) (w₀+test.work n R)))
    (fun i => bits (1+i)) t = _
  rw [rel]
  simp only [state,relabelConfig,noLabel_exit,Nat.add_assoc]
  rfl
lemma fork_run_yes {k n : ℕ} (test : Test k) (p q : Block k) (O : IndependenceOracle n)
    (bits : ℕ → Bool) {R S T : Registers k} {t a b : ℕ}
    (ht : test.result O (bits 0) R=some (true,S))
    (hq : Runs q O (fun i => bits (1+i)) S T t a b) :
    Runs (fork test p q) O bits R T (1+t) (test.queries+a) (test.work n R+b) := by
  intro q₀ w₀
  have first := test_step test O (bits 0) (fork test p q).code 0 _ _ (fork_head test p q) R S true ht q₀ w₀
  have er := hq (q₀+test.queries) (w₀+test.work n R)
  have en : (execution q.code O (state S 0 (q₀+test.queries) (w₀+test.work n R))
      (fun i => bits (1+i)) t).output=none := by rw [er]; rfl
  have rel := execution_relabel_before_halt q.code (fork test p q).code (yesLabel p.size q.size)
    (lastLabel q.size) q.exit_halt (fork_yes test p q) O _ (fun i => bits (1+i)) t en
  rw [er] at rel
  rw [execution_add]
  change execution (fork test p q).code O
    (machineStep (fork test p q).code O (bits 0) (state R 0 q₀ w₀)) (fun i => bits (1+i)) t = _
  rw [first]
  change execution (fork test p q).code O
    (relabelConfig (yesLabel p.size q.size) (state S 0 (q₀+test.queries) (w₀+test.work n R)))
    (fun i => bits (1+i)) t = _
  rw [rel]
  simp only [state,relabelConfig,yesLabel_exit,Nat.add_assoc]
  rfl

end MachineCode

section MachineLoops
variable {k s n : ℕ}
def loopLabel (s : ℕ) (i : Fin (s+1)) : Fin (s+2) :=
  if h : i.val=s then 0 else ⟨i.val+1,by omega⟩
def repeatProgram (P : Program k s) (a : Fin (k+8)) : Program k (s+1) := fun pc =>
  if pc.val=0 then .pop a (lastLabel (s+1)) (loopLabel s 0) (loopLabel s 0)
  else if h : pc.val≤ s then (P ⟨pc.val-1,by omega⟩).relabel (loopLabel s)
  else .halt
lemma repeatProgram_body (P : Program k s) (a : Fin (k+8)) (i : Fin (s+1))
    (hi : i≠lastLabel s) : repeatProgram P a (loopLabel s i)=(P i).relabel (loopLabel s) := by
  have hiv : i.val≠s := by intro h; apply hi; exact Fin.ext h
  simp [repeatProgram,loopLabel,hiv,show i.val+1≤ s by omega]
lemma loopLabel_last (s : ℕ) : loopLabel s (lastLabel s)=0 := by simp [loopLabel,lastLabel]
def loopConfig (R : Fin (k+8) → List Bool) (pc : Fin (s+1)) (q c : ℕ) : MachineConfig k s :=
  ⟨R,pc,none,q,c⟩
lemma repeatProgram_pop (P : Program k s) (a : Fin (k+8)) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (x : Bool) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (repeatProgram P a) O (loopConfig (Function.update R a (x::xs)) 0 q c) bits 1=
      relabelConfig (loopLabel s) (loopConfig (Function.update R a xs) 0 q (c+1)) := by
  cases x <;> simp [execution,machineStep,repeatProgram,loopConfig,relabelConfig]
lemma repeatProgram_empty (P : Program k s) (a : Fin (k+8)) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (repeatProgram P a) O (loopConfig (Function.update R a []) 0 q c) bits 1=
      loopConfig (Function.update R a []) (lastLabel (s+1)) q (c+1) := by
  simp [execution,machineStep,repeatProgram,loopConfig]
def loopState {A : Type*} (f : A → A) : ℕ → A → A
  | 0,x => x
  | m+1,x => loopState f m (f x)
def loopSum {A : Type*} (f : A → A) (g : A → ℕ) : ℕ → A → ℕ
  | 0,_ => 0
  | m+1,x => g x+loopSum f g m (f x)

theorem repeat_block {A : Type*} (P : Program k s) (a : Fin (k+8))
    (hexit : P (lastLabel s)=.halt) (O : IndependenceOracle n)
    (encode : A → Fin (k+8) → List Bool) (f : A → A) (ticks queries work : A → ℕ)
    (body : ∀ (v : A) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool),
      execution P O (loopConfig (Function.update (encode v) a xs) 0 q c) bits (ticks v)=
        loopConfig (Function.update (encode (f v)) a xs) (lastLabel s) (q+queries v) (c+work v))
    (v : A) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (repeatProgram P a) O (loopConfig (Function.update (encode v) a xs) 0 q c) bits
      (loopSum f (fun v => ticks v+1) xs.length v+1)=
      loopConfig (Function.update (encode (loopState f xs.length v)) a []) (lastLabel (s+1))
        (q+loopSum f queries xs.length v) (c+loopSum f (fun v => work v+1) xs.length v+1) := by
  induction xs generalizing v q c bits with
  | nil => simpa [loopSum,loopState] using repeatProgram_empty P a O (encode v) q c bits
  | cons x xs ih =>
    have hb := body v xs q (c+1) (fun i => bits (1+i))
    have hnone : (execution P O (loopConfig (Function.update (encode v) a xs) 0 q (c+1))
        (fun i => bits (1+i)) (ticks v)).output=none := by rw [hb]; rfl
    have hl := execution_relabel_before_halt P (repeatProgram P a) (loopLabel s) (lastLabel s)
      hexit (repeatProgram_body P a) O _ (fun i => bits (1+i)) (ticks v) hnone
    have hfirst : execution (repeatProgram P a) O
        (loopConfig (Function.update (encode v) a (x::xs)) 0 q c) bits (1+ticks v)=
        loopConfig (Function.update (encode (f v)) a xs) 0 (q+queries v) (c+1+work v) := by
      rw [execution_add,repeatProgram_pop,hl,hb]
      simp [relabelConfig,loopConfig,loopLabel_last]
    simp only [List.length_cons,loopSum,loopState]
    rw [show ticks v+1+loopSum f (fun v => ticks v+1) xs.length (f v)+1=
      (1+ticks v)+(loopSum f (fun v => ticks v+1) xs.length (f v)+1) by omega,
      execution_add,hfirst,ih]
    congr 1 <;> omega
lemma loopSum_le {A : Type*} (f : A → A) (g : A → ℕ) (B : ℕ) (hg : ∀ x,g x≤B)
    (m : ℕ) (x : A) : loopSum f g m x≤ m*B := by
  induction m generalizing x with
  | zero => simp [loopSum]
  | succ m ih => simpa [loopSum,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (hg x) (ih (f x))
end MachineLoops

section MachineMove
variable {k n : ℕ}
def reverseProgram (a d : Fin (k+8)) : Program k 3 := fun pc =>
  match pc.val with
  | 0 => .pop a 3 1 2
  | 1 => .push d false 0
  | 2 => .push d true 0
  | _ => .halt
def reverseConfig (R : Fin (k+8) → List Bool) (pc : Fin 4) (q c : ℕ) : MachineConfig k 3 :=
  ⟨R,pc,none,q,c⟩
theorem reverse_block (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs ys : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (reverseProgram a d) O (reverseConfig (pairRegisters R a d xs ys) 0 q c) bits (2*xs.length+1)=
      reverseConfig (pairRegisters R a d [] (xs.reverse++ys)) 3 q (c+2*xs.length+1) := by
  induction xs generalizing ys c bits with
  | nil => simp [execution,machineStep,reverseProgram,reverseConfig,pairRegisters_a _ _ _ had]
  | cons x xs ih =>
    have ht : execution (reverseProgram a d) O (reverseConfig (pairRegisters R a d (x::xs) ys) 0 q c) bits 2=
        reverseConfig (pairRegisters R a d xs (x::ys)) 0 q (c+2) := by
      cases x <;> simp [execution,machineStep,reverseProgram,reverseConfig,pairRegisters_a _ _ _ had,pairRegisters_b,
        pairRegisters_update_a _ _ _ had,pairRegisters_update_b]
    rw [List.length_cons,show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,execution_add,ht,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1; omega
def clearProgram (a : Fin (k+8)) : Program k 1 := fun pc => if pc.val=0 then .pop a 1 0 0 else .halt
def clearConfig (R : Fin (k+8) → List Bool) (pc : Fin 2) (q c : ℕ) : MachineConfig k 1 :=
  ⟨R,pc,none,q,c⟩
theorem clear_block (a : Fin (k+8)) (O : IndependenceOracle n)
    (R : Fin (k+8) → List Bool) (xs : List Bool) (q c : ℕ) (bits : ℕ → Bool) :
    execution (clearProgram a) O (clearConfig (Function.update R a xs) 0 q c) bits (xs.length+1)=
      clearConfig (Function.update R a []) 1 q (c+xs.length+1) := by
  induction xs generalizing c bits with
  | nil => simp [execution,machineStep,clearProgram,clearConfig]
  | cons x xs ih =>
    have ht : execution (clearProgram a) O (clearConfig (Function.update R a (x::xs)) 0 q c) bits 1=
        clearConfig (Function.update R a xs) 0 q (c+1) := by
      cases x <;> simp [execution,machineStep,clearProgram,clearConfig]
    rw [List.length_cons,show xs.length+1+1=1+(xs.length+1) by omega,execution_add,ht,ih]
    congr 1; omega
def moveProgram (a b d : Fin (k+8)) : Program k 6 := concatProgram (reverseProgram a b) (reverseProgram b d)
def moveConfig (R : Fin (k+8) → List Bool) (pc : Fin 7) (q c : ℕ) : MachineConfig k 6 :=
  ⟨R,pc,none,q,c⟩
lemma triple_pair_ab (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hab : a≠b) (had : a≠d) (hbd : b≠d) (xs ys zs us vs : List Bool) :
    pairRegisters (tripleRegisters R a b d xs ys zs) a b us vs=tripleRegisters R a b d us vs zs := by
  simp only [pairRegisters,tripleRegisters_update_a _ _ _ _ hab had,tripleRegisters_update_b _ _ _ _ hbd]
lemma triple_pair_bd (R : Fin (k+8) → List Bool) (a b d : Fin (k+8))
    (hbd : b≠d) (xs ys zs us vs : List Bool) :
    pairRegisters (tripleRegisters R a b d xs ys zs) b d us vs=tripleRegisters R a b d xs us vs := by
  simp only [pairRegisters,tripleRegisters_update_b _ _ _ _ hbd,tripleRegisters_update_d]
theorem move_block (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Fin (k+8) → List Bool) (xs ys : List Bool)
    (q c : ℕ) (bits : ℕ → Bool) :
    execution (moveProgram a b d) O (moveConfig (tripleRegisters R a b d xs [] ys) 0 q c) bits (4*xs.length+2)=
      moveConfig (tripleRegisters R a b d [] [] (xs++ys)) 6 q (c+4*xs.length+2) := by
  have h1 := reverse_block a b hab O (tripleRegisters R a b d xs [] ys) xs [] q c bits
  simp only [triple_pair_ab _ _ _ _ hab had hbd,List.append_nil] at h1
  have h2 := reverse_block b d hbd O (tripleRegisters R a b d [] xs.reverse ys) xs.reverse ys q
    (c+2*xs.length+1) (fun i => bits (2*xs.length+1+i))
  simp only [triple_pair_bd _ _ _ _ hbd,List.reverse_reverse,List.length_reverse] at h2
  have h := concat_run (reverseProgram a b) (reverseProgram b d) (by rfl) O
    (reverseConfig (tripleRegisters R a b d xs [] ys) 0 q c) bits (2*xs.length+1) (2*xs.length+1)
    (by rw [h1]; rfl) (by rw [h1]; rfl)
  rw [h1] at h
  change execution (moveProgram a b d) O (moveConfig (tripleRegisters R a b d xs [] ys) 0 q c) bits
    ((2*xs.length+1)+(2*xs.length+1))=relabelConfig (secondLabel 3 3)
      (execution (reverseProgram b d) O (reverseConfig (tripleRegisters R a b d [] xs.reverse ys) 0 q (c+2*xs.length+1))
        (fun i => bits (2*xs.length+1+i)) (2*xs.length+1)) at h
  rw [h2] at h
  convert h using 1 <;> simp only [relabelConfig,reverseConfig,moveConfig,secondLabel,
    show 2*xs.length+1+(2*xs.length+1)=4*xs.length+2 by omega,
    show c+2*xs.length+1+2*xs.length+1=c+4*xs.length+2 by omega]
  rfl
end MachineMove


