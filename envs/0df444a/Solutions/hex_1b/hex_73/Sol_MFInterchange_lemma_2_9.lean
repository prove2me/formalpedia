-- Prove2me | solution 1 for MFInterchange.lemma_2_9
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T01:52:15.410493+00:00
-- url     : https://prove2.me/submissions/8aecf79a-9505-4f0b-8808-2dab192e080b

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

/- Excerpted from PaperLib.LinearAlgebra.Matrix.GellMann at
94fff692b0dbcb180cc59e69209efff65358e7d3, Apache-2.0. The general
generator, trace expansion and completeness results are included below. -/


open scoped ComplexConjugate Matrix

namespace Matrix

/-! ### 1. $\mathfrak{su}(N)$ Generator Families -/

section SUNGeneratorFamily

/-- A family `T : ι → Matrix m m ℂ` is an **`𝔰𝔲(N)` generator family** if
`Fintype.card ι + 1 = Fintype.card m ^ 2`, each `T a` is Hermitian and traceless,
`(T a * T a).trace = 2` for all `a`, and `(T a * T b).trace = 0` whenever `a ≠ b`. -/
def IsSUNGeneratorFamily {m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ) : Prop :=
  Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
    (∀ a, (T a).IsHermitian) ∧
    (∀ a, (T a).trace = 0) ∧
    (∀ a, (T a * T a).trace = 2) ∧
    (∀ a b, a ≠ b → (T a * T b).trace = 0)

/-- Definitional equality for `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_def {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T =
      (Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0)) := by
  rfl

/-- Characterization of `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T ↔
      Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0) := by
  rfl

namespace IsSUNGeneratorFamily

variable {m ι : Type*} [Fintype m] [Fintype ι] {T : ι → Matrix m m ℂ}

/-- Cardinality relation `|ι| + 1 = |m| ^ 2` for an `𝔰𝔲(N)` generator family. -/
theorem card_add_one (hT : IsSUNGeneratorFamily T) :
    Fintype.card ι + 1 = Fintype.card m ^ 2 := by
  exact hT.1

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is Hermitian. -/
theorem isHermitian (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).IsHermitian := by
  exact hT.2.1 a

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is traceless. -/
@[simp]
theorem trace_eq_zero (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).trace = 0 := by
  exact hT.2.2.1 a

/-- Self-product trace normalization `(T a * T a).trace = 2`. -/
@[simp]
theorem trace_mul_self (hT : IsSUNGeneratorFamily T) (a : ι) : (T a * T a).trace = 2 := by
  exact hT.2.2.2.1 a

/-- Orthogonality `(T a * T b).trace = 0` for distinct indices `a ≠ b`. -/
theorem trace_mul_of_ne (hT : IsSUNGeneratorFamily T) {a b : ι} (hab : a ≠ b) :
    (T a * T b).trace = 0 := by
  exact hT.2.2.2.2 a b hab

/-- Unified orthogonality formula `(T a * T b).trace = if a = b then 2 else 0`. -/
theorem trace_mul_eq_ite [DecidableEq ι] (hT : IsSUNGeneratorFamily T) (a b : ι) :
    (T a * T b).trace = if a = b then 2 else 0 := by
  split_ifs with h
  · subst h
    exact hT.trace_mul_self a
  · exact hT.trace_mul_of_ne h

end IsSUNGeneratorFamily

end SUNGeneratorFamily

/-! ### 3. Bloch / Frobenius Expansion and Structure Constants -/

section BlochExpansion

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, the trace `(X * B).trace` is
real (`(X * B).trace.im = 0`). -/
theorem IsHermitian.im_trace_mul_eq_zero {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (X * B).trace.im = 0 := by
  have hconj : star (X * B).trace = (X * B).trace := by
    calc star (X * B).trace = ((X * B)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (Bᴴ * Xᴴ).trace := by rw [conjTranspose_mul]
      _ = (B * X).trace := by rw [hB.eq, hX.eq]
      _ = (X * B).trace := Matrix.trace_mul_comm B X
  have him : -(X * B).trace.im = (X * B).trace.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, `(X * B).trace` equals the
coercion of its real part. -/
theorem IsHermitian.coe_re_trace_mul {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (((X * B).trace.re : ℝ) : ℂ) = (X * B).trace := by
  apply Complex.ext
  · rfl
  · simp [hX.im_trace_mul_eq_zero hB]

namespace IsSUNGeneratorFamily

private lemma card_pos_of_isSUN {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : 0 < Fintype.card m := by
  have hsq : 0 < Fintype.card m ^ 2 := by
    rw [← hT.card_add_one]
    exact Nat.succ_pos _
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hsq

private lemma card_cast_ne_zero {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : (Fintype.card m : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos_of_isSUN hT))

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
  {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T)

include hT in
/-- The family `Option.elim' (1 : Matrix m m ℂ) T : Option ι → Matrix m m ℂ` is linearly
independent over `ℂ`. -/
theorem linearIndependent_option :
    LinearIndependent ℂ (Option.elim' (1 : Matrix m m ℂ) T) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum x hx
  rcases x with _ | b
  · have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    have hcollapse : ∑ y ∈ s, (g y • Option.elim' (1 : Matrix m m ℂ) T y).trace =
        g none * (Fintype.card m : ℂ) := by
      rw [Finset.sum_eq_single none]
      · simp
      · rintro (_ | a) _ hne
        · exact absurd rfl hne
        · simp [hT.trace_eq_zero a]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at htr
    exact (mul_eq_zero.mp htr).resolve_right (card_cast_ne_zero hT)
  · have hmul := congrArg (fun M ↦ (M * T b).trace) hsum
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.zero_mul, Matrix.trace_zero] at hmul
    have hcollapse : ∑ y ∈ s, ((g y • Option.elim' (1 : Matrix m m ℂ) T y) * T b).trace =
        g (some b) * 2 := by
      rw [Finset.sum_eq_single (some b)]
      · simp [hT.trace_mul_self b]
      · rintro (_ | a) _ hne
        · simp [hT.trace_eq_zero b]
        · have hab : a ≠ b := fun h ↦ hne (congrArg some h)
          simp [hT.trace_mul_of_ne hab]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)

/-- The canonical basis of `Matrix m m ℂ` indexed by `Option ι`, sending `none ↦ 1` and
`some a ↦ T a`. -/
noncomputable def basis : Module.Basis (Option ι) ℂ (Matrix m m ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank hT.linearIndependent_option <| by
    rw [Fintype.card_option, hT.card_add_one, Module.finrank_matrix, Module.finrank_self,
      mul_one, sq]

/-- Underlying function of `IsSUNGeneratorFamily.basis`. -/
theorem coe_basis : ⇑hT.basis = Option.elim' (1 : Matrix m m ℂ) T := by
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `none` is the identity matrix. -/
@[simp]
theorem basis_none : hT.basis none = 1 := by
  rw [coe_basis]
  rfl

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `some a` is `T a`. -/
@[simp]
theorem basis_some (a : ι) : hT.basis (some a) = T a := by
  rw [coe_basis]
  rfl

end IsSUNGeneratorFamily

/-- **Bloch / Frobenius expansion**: any square matrix `X : Matrix m m ℂ` expands uniquely in
the `Option ι` basis attached to an `𝔰𝔲(N)` generator family `T` as
`X = (|m|⁻¹ * X.trace) • 1 + 2⁻¹ • ∑ a, (X * T a).trace • T a`. -/
theorem bloch_expansion {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    X = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
      (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
  classical
  let b := hT.basis
  have hsum : X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := by
    have hr := (b.sum_repr X).symm
    rw [Fintype.sum_option] at hr
    simpa [b] using hr
  have hnone : b.repr X none = (Fintype.card m : ℂ)⁻¹ * X.trace := by
    have htr := congrArg Matrix.trace hsum
    have hsum0 : (∑ a : ι, b.repr X (some a) • T a).trace = 0 := by
      simp [hT.trace_eq_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hsum0, add_zero, smul_eq_mul] at htr
    have hm : (Fintype.card m : ℂ) ≠ 0 := IsSUNGeneratorFamily.card_cast_ne_zero hT
    rw [htr, mul_comm (b.repr X none), inv_mul_cancel_left₀ hm]
  have hsome : ∀ a : ι, b.repr X (some a) = (2⁻¹ : ℂ) * (X * T a).trace := by
    intro a
    have hmul := congrArg (fun M ↦ (M * T a).trace) hsum
    have h1 : ((b.repr X none • (1 : Matrix m m ℂ)) * T a).trace = 0 := by
      simp [hT.trace_eq_zero a]
    have h2 : ((∑ c : ι, b.repr X (some c) • T c) * T a).trace = b.repr X (some a) * 2 := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
      · simp [hT.trace_mul_self a]
      · intro c _ hca
        simp [hT.trace_mul_of_ne hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2, zero_add] at hmul
    rw [hmul, mul_comm (b.repr X (some a)), inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := hsum
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          ∑ a : ι, ((2⁻¹ : ℂ) * (X * T a).trace) • T a := by
        simp_rw [hnone, hsome]
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul]

/-- **Bloch trace product formula**:
`(Y * Z).trace = |m|⁻¹ * Y.trace * Z.trace + 2⁻¹ * ∑ a, (Y * T a).trace * (T a * Z).trace`. -/
theorem trace_mul_eq_bloch {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (Y Z : Matrix m m ℂ) :
    (Y * Z).trace =
      (Fintype.card m : ℂ)⁻¹ * Y.trace * Z.trace +
        (2⁻¹ : ℂ) * ∑ a, (Y * T a).trace * (T a * Z).trace := by
  classical
  have hY := bloch_expansion hT Y
  conv_lhs => rw [hY]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]

end BlochExpansion

section Completeness

private lemma trace_single_apply {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) (c : ℂ) :
    (Matrix.single i j c).trace = if i = j then c else 0 := by
  by_cases h : i = j
  · subst h
    simp [Matrix.trace]
  · simp [Matrix.trace, h]

private lemma trace_single_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (i j k l : m) (a b : ℂ) :
    (Matrix.single i j a * Matrix.single k l b).trace = if j = k ∧ i = l then a * b else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, trace_single_apply]
    by_cases hil : i = l <;> simp [hil]
  · rw [Matrix.single_mul_single_of_ne a i j k hjk b, Matrix.trace_zero]
    simp [hjk]



private lemma trace_single_mul_left {m : Type*} [Fintype m] [DecidableEq m]
    (j l : m) (M : Matrix m m ℂ) :
    (Matrix.single j l (1 : ℂ) * M).trace = M l j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro r _ hrj
    exact Matrix.single_mul_apply_of_ne (1 : ℂ) j l r r hrj M
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma trace_mul_single_right {m : Type*} [Fintype m] [DecidableEq m]
    (k i : m) (M : Matrix m m ℂ) :
    (M * Matrix.single k i (1 : ℂ)).trace = M i k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro r _ hri
    exact Matrix.mul_single_apply_of_ne (1 : ℂ) k i r r hri M
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_entry_mul_entry_eq {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (i j k l : m) :
    ∑ a : ι, T a i k * T a l j =
      2 * ((if l = k ∧ j = i then 1 else 0) -
        (Fintype.card m : ℂ)⁻¹ *
          ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
  let Y : Matrix m m ℂ := Matrix.single j l 1
  let Z : Matrix m m ℂ := Matrix.single k i 1
  have hbl := trace_mul_eq_bloch hT Y Z
  have hYZ : (Y * Z).trace = if l = k ∧ j = i then (1 : ℂ) else 0 := by
    simpa [Y, Z] using trace_single_mul_single j l k i (1 : ℂ) (1 : ℂ)
  have hY_tr : Y.trace = if j = l then 1 else 0 := by
    simpa [Y] using trace_single_apply j l (1 : ℂ)
  have hZ_tr : Z.trace = if k = i then 1 else 0 := by
    simpa [Z] using trace_single_apply k i (1 : ℂ)
  have hsum : ∑ a : ι, (Y * T a).trace * (T a * Z).trace = ∑ a : ι, T a i k * T a l j := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trace_single_mul_left j l (T a), trace_mul_single_right k i (T a), mul_comm]
  rw [hYZ, hY_tr, hZ_tr, hsum] at hbl
  have hsub := eq_sub_of_add_eq' hbl.symm
  have h2 : (2 : ℂ) * (2⁻¹ : ℂ) = 1 := by norm_num
  calc ∑ a : ι, T a i k * T a l j
      = 2 * ((2⁻¹ : ℂ) * ∑ a : ι, T a i k * T a l j) := by
        rw [← mul_assoc, h2, one_mul]
    _ = 2 * ((if l = k ∧ j = i then (1 : ℂ) else 0) -
          (Fintype.card m : ℂ)⁻¹ *
            ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
        rw [hsub, mul_assoc ((Fintype.card m : ℂ)⁻¹)]

/-- **$\mathfrak{su}(N)$ completeness identity**: for any `X : Matrix m m ℂ`,
`∑ a, T a * X * T a = 2 • (X.trace • 1 - |m|⁻¹ • X)`. -/
theorem sum_mul_mul_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    ∑ a, T a * X * T a =
      (2 : ℂ) • (X.trace • (1 : Matrix m m ℂ) - (Fintype.card m : ℂ)⁻¹ • X) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hlhs : (∑ a : ι, ∑ l : m, (∑ k : m, T a i k * X k l) * T a l j) =
      ∑ k : m, ∑ l : m, X k l * (∑ a : ι, T a i k * T a l j) := by
    simp_rw [Finset.sum_mul]
    have hswap : ∀ a : ι, (∑ l : m, ∑ k : m, T a i k * X k l * T a l j) =
        ∑ k : m, ∑ l : m, T a i k * X k l * T a l j := fun a ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hlhs]
  have hstep : ∀ k l : m, X k l * (∑ a : ι, T a i k * T a l j) =
      2 * (X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) -
        2 * (Fintype.card m : ℂ)⁻¹ *
          (X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) := by
    intro k l
    rw [sum_entry_mul_entry_eq hT i j k l]
    ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ k : m, ∑ l : m, X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) =
      X.trace * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hterm2 : (∑ k : m, ∑ l : m,
      X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) = X i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hterm1, hterm2]
  ring

/-- **Quadratic Casimir identity**: summing the squares of the generators of an `𝔰𝔲(N)`
generator family gives `∑ a, T a ^ 2 = (2 * (|m| - |m|⁻¹)) • 1`. -/
theorem sum_sq_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) :
    ∑ a, T a ^ 2 =
      (2 * ((Fintype.card m : ℂ) - (Fintype.card m : ℂ)⁻¹)) • (1 : Matrix m m ℂ) := by
  have h := sum_mul_mul_eq_of_isSUNGeneratorFamily hT (1 : Matrix m m ℂ)
  simp only [Matrix.mul_one, ← sq, Matrix.trace_one] at h
  rw [h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

end Completeness
end Matrix


open MFInterchange Matrix
namespace InterchangePort

theorem generator_family {d : ℕ} (hd : 0 < d) (G : GellMann d) :
    Matrix.IsSUNGeneratorFamily G.gm := by
  refine ⟨?_, G.herm, G.traceless, fun a => ?_, fun a b h => ?_⟩
  · simp only [Fintype.card_fin]
    have := pow_pos hd 2
    omega
  · simpa using G.orth a a
  · simpa [h] using G.orth a b

/-- PaperLib gives the complete local twirl for the mission's full family of
traceless jumps. Adding the identity component cancels its last term. -/
theorem gm_twirl {d : ℕ} (hd : 0 < d) (G : GellMann d)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∑ a, G.gm a * X * G.gm a =
      (2 : ℂ) • (X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) - (d : ℂ)⁻¹ • X) := by
  simpa using Matrix.sum_mul_mul_eq_of_isSUNGeneratorFamily (generator_family hd G) X

end InterchangePort


open MFInterchange Matrix Finset
namespace InterchangePort

/-- Keep all coordinates except one fixed in both matrix indices. -/
def siteBlock {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (x y : Fin m → Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b => X (i.insertNth a x) (i.insertNth b y)

private theorem siteOp_insert {d m : ℕ} (i : Fin (m+1)) (A : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin m → Fin d) (a b : Fin d) :
    siteOp i A (i.insertNth a x) (i.insertNth b y) = if x = y then A a b else 0 := by
  classical
  have h : (∀ j, j ≠ i → i.insertNth (α := fun _ => Fin d) a x j = i.insertNth (α := fun _ => Fin d) b y j) ↔ x = y := by
    constructor
    · intro he
      funext k
      simpa using he (i.succAbove k) (Fin.succAbove_ne _ _)
    · rintro rfl j hj
      obtain ⟨k,rfl⟩ := (Fin.exists_succAbove_eq_iff.mpr hj)
      simp
  simp [siteOp,h]

theorem siteBlock_mul_left {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (siteOp i A * X) x y = A * siteBlock i X x y := by
  classical
  ext a b
  change (∑ z, siteOp i A (i.insertNth a x) z * X z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, ite_mul, Finset.sum_ite_eq, siteBlock, Matrix.mul_apply]

theorem siteBlock_mul_right {d m : ℕ} (i : Fin (m+1)) (X : Op d (m+1))
    (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin m → Fin d) :
    siteBlock i (X * siteOp i A) x y = siteBlock i X x y * A := by
  classical
  ext a b
  change (∑ z, X (i.insertNth a x) z * siteOp i A z (i.insertNth b y)) = _
  rw [← (i.insertNthEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.insertNthEquiv, siteOp_insert, mul_ite, Finset.sum_ite_eq', siteBlock, Matrix.mul_apply]

theorem completed_site_twirl {d m : ℕ} (hd : 0 < d) (G : GellMann d) (i : Fin (m+1))
    (X : Op d (m+1)) :
    (d : ℂ)⁻¹ ^ 2 • X + (2 * (d:ℂ))⁻¹ •
      (∑ a, siteOp i (G.gm a) * X * siteOp i (G.gm a)) = (d:ℂ)⁻¹ • embed i (ptrace i X) := by
  classical
  ext u v
  let x := i.removeNth u
  let y := i.removeNth v
  let a := u i
  let b := v i
  have eu : i.insertNth a x = u := Fin.insertNth_self_removeNth _ _
  have ev : i.insertNth b y = v := Fin.insertNth_self_removeNth _ _
  have hs (k : Fin (d^2-1)) :
      (siteOp i (G.gm k) * X * siteOp i (G.gm k)) u v =
      (G.gm k * siteBlock i X x y * G.gm k) a b := by
    have he := siteBlock_mul_right i (siteOp i (G.gm k) * X) (G.gm k) x y
    rw [siteBlock_mul_left] at he
    simpa [siteBlock,eu,ev] using congrFun₂ he a b
  have ht := congrFun₂ (gm_twirl hd G (siteBlock i X x y)) a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, Matrix.trace] at ht
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  change _ = (d:ℂ)⁻¹ * (if a = b then (∑ z, X (i.insertNth z x) (i.insertNth z y)) else 0)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hs]
  rw [ht]
  simp only [siteBlock, Matrix.diag, Matrix.of_apply, eu, ev]
  split_ifs <;> field_simp <;> ring

theorem siteOp_one {d n : ℕ} (i : Fin n) : siteOp (d := d) i 1 = 1 := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.one_apply]
  by_cases he : x = y
  · subst y
    simp
  · by_cases hn : ∀ j ≠ i, x j = y j
    · have hi : x i ≠ y i := by
        intro hi
        apply he
        funext j
        by_cases hj : j = i
        · simpa [hj] using hi
        · exact hn j hj
      simp [hi, he]
    · simp [hn, he]

theorem siteOp_smul {d n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i (c • A) = c • siteOp i A := by
  ext x y
  simp only [siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero]

theorem siteOp_herm {d n : ℕ} (i : Fin n) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) : (siteOp i A).IsHermitian := by
  ext x y
  have hcond : (∀ j, j ≠ i → y j = x j) ↔ (∀ j, j ≠ i → x j = y j) :=
    Iff.intro (fun h j hj => (h j hj).symm) (fun h j hj => (h j hj).symm)
  simpa [siteOp, Matrix.conjTranspose_apply,hcond,apply_ite] using
    congrArg (fun z : ℂ => if (∀ j, j ≠ i → x j = y j) then z else 0) (hA.apply (x i) (y i))

theorem twirl_eq_sum_ptrace {d m : ℕ} (hd : 0 < d) (G : GellMann d) (X : Op d (m+1)) :
    twirl G X = ∑ i : Fin (m+1), (d : ℂ)⁻¹ • embed i (ptrace i X) := by
  classical
  unfold twirl DaviesMFHeis.jumpTwirl
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_option]
  have hroot : ((Real.sqrt (2*d) : ℝ) : ℂ) ^ 2 = (2:ℂ)*d := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 2 * (d:ℝ) by positivity)
  have hs : ((Real.sqrt (2*d) : ℂ)⁻¹ * (Real.sqrt (2*d) : ℂ)⁻¹) = (2 * (d:ℂ))⁻¹ := by
    rw [← sq, inv_pow, hroot]
  have hk (k : Fin (d^2-1)) : (MFInterchange.J G i k)ᴴ * X * MFInterchange.J G i k =
      (2*(d:ℂ))⁻¹ • (siteOp i (G.gm k) * X * siteOp i (G.gm k)) := by
    unfold MFInterchange.J
    rw [Matrix.conjTranspose_smul, (siteOp_herm i (G.herm k)).eq,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    simpa using hs
  have hid :
      (siteOp i ((d:ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)))ᴴ * X *
          siteOp i ((d:ℂ)⁻¹ • 1) = (d:ℂ)⁻¹^2 • X := by
    rw [siteOp_smul, siteOp_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, Matrix.one_mul]
    simp [sq]
  change _ + ∑ k, (MFInterchange.J G i k)ᴴ * X * MFInterchange.J G i k = _
  simp_rw [hk]
  rw [← Finset.smul_sum, hid]
  exact completed_site_twirl hd G i X
end InterchangePort

open MFInterchange Matrix Finset

namespace InterchangePort

private theorem block_ext {d m : ℕ} (i : Fin (m+1)) {A B : Op d (m+1)}
    (he : ∀ x y, siteBlock i A x y = siteBlock i B x y) : A = B := by
  ext u v
  simpa only [siteBlock, Matrix.of_apply, Fin.insertNth_self_removeNth] using
    congrFun₂ (he (i.removeNth u) (i.removeNth v)) (u i) (v i)

private theorem tensor_block {d m : ℕ} (i : Fin (m+1)) (U : Matrix (Fin d) (Fin d) ℂ)
    (x y : Fin m → Fin d) : siteBlock i (tensorPow (m+1) U) x y = tensorPow m U x y • U := by
  ext a b
  simp only [siteBlock, tensorPow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fin.prod_univ_succAbove _ i]
  simp [mul_comm]

private theorem site_tensor {d m : ℕ} (i : Fin (m+1)) (U : Matrix.specialUnitaryGroup (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    siteOp i A * Q (m+1) U = Q (m+1) U * siteOp i (U.valᴴ * A * U.val) := by
  have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property.1
  apply block_ext i
  intro x y
  rw [siteBlock_mul_left, siteBlock_mul_right, Q, tensor_block, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private def conjugateFamily {d : ℕ} (G : GellMann d) (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    GellMann d where
  gm k := U.valᴴ * G.gm k * U.val
  herm k := by
    change (U.valᴴ * G.gm k * U.val)ᴴ = _
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (G.herm k).eq,
      Matrix.mul_assoc]
  traceless k := by
    have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property.1
    rw [Matrix.trace_mul_cycle, hu, Matrix.one_mul, G.traceless]
  orth k l := by
    have hu : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property.1
    have he : (U.valᴴ * G.gm k * U.val) * (U.valᴴ * G.gm l * U.val) =
        U.valᴴ * (G.gm k * G.gm l) * U.val := by
      calc
        _ = U.valᴴ * G.gm k * (U.val * U.valᴴ) * G.gm l * U.val := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hu, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [he, Matrix.trace_mul_cycle, hu, Matrix.one_mul, G.orth]

private noncomputable def jump {d n : ℕ} (G : GellMann d) (i : Fin n) (o : Option (Fin (d^2-1))) : Op d n :=
  match o with
  | none => siteOp i ((d:ℂ)⁻¹ • 1)
  | some k => MFInterchange.J G i k

private theorem jump_herm {d n : ℕ} (G : GellMann d) (i : Fin n) (o : Option (Fin (d^2-1))) :
    (jump G i o).IsHermitian := by
  cases o with
  | none =>
    rw [jump, siteOp_smul, siteOp_one]
    exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
  | some k =>
    exact (siteOp_herm i (G.herm k)).smul (by simp [IsSelfAdjoint])

private theorem jump_tensor {d m : ℕ} (G : GellMann d) (i : Fin (m+1))
    (o : Option (Fin (d^2-1))) (U : Matrix.specialUnitaryGroup (Fin d) ℂ) :
    jump G i o * Q (m+1) U = Q (m+1) U * jump (conjugateFamily G U) i o := by
  cases o with
  | none => simp [jump, siteOp_smul, siteOp_one]
  | some k =>
    simp only [jump, MFInterchange.J, Matrix.smul_mul, Matrix.mul_smul, conjugateFamily]
    rw [site_tensor]

private theorem twirl_intertwine {I V : Type} [Fintype I] [Fintype V]
    (A B : I → Matrix V V ℂ) (C X : Matrix V V ℂ)
    (he : ∀ i, (A i)ᴴ * C = C * (B i)ᴴ) :
    DaviesMFHeis.jumpTwirl A (C * X * Cᴴ) = C * DaviesMFHeis.jumpTwirl B X * Cᴴ := by
  unfold DaviesMFHeis.jumpTwirl
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have hh := congrArg Matrix.conjTranspose (he i)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hh
  calc
    _ = ((A i)ᴴ*C) * X * (Cᴴ*A i) := by simp [Matrix.mul_assoc]
    _ = _ := by rw [he,hh]; simp [Matrix.mul_assoc]

theorem twirl_tensor {d m : ℕ} (hd : 0 < d) (G : GellMann d)
    (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (X : Op d (m+1)) :
    twirl G (Q (m+1) U * X * (Q (m+1) U)ᴴ) = Q (m+1) U * twirl G X * (Q (m+1) U)ᴴ := by
  have he := twirl_intertwine
    (fun p : Fin (m+1) × Option (Fin (d^2-1)) => jump G p.1 p.2)
    (fun p => jump (conjugateFamily G U) p.1 p.2) (Q (m+1) U) X (fun p => by
      rw [(jump_herm G p.1 p.2).eq, (jump_herm (conjugateFamily G U) p.1 p.2).eq]
      exact jump_tensor G p.1 p.2 U)
  change twirl G _ = Q (m+1) U * twirl (conjugateFamily G U) X * _ at he
  rw [twirl_eq_sum_ptrace hd (conjugateFamily G U), ← twirl_eq_sum_ptrace hd G] at he
  exact he

/-- Register relabeling commutes with an operator after moving its site.
The matrix-coordinate argument adapts the spin-½ B.5 proof to arbitrary d. -/
private theorem perm_site {d n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n)
    (S : Matrix (Fin d) (Fin d) ℂ) :
    P d π * siteOp i S = siteOp (π i) S * P d π := by
  classical
  ext x y
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply,
    key, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [siteOp, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he => hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hl : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hl, if_pos (h.mp hl)]
  · rw [if_neg hl, if_neg (mt h.mpr hl)]

private theorem perm_jump {d n : ℕ} (π : Equiv.Perm (Fin n)) (G : GellMann d) (i : Fin n)
    (o : Option (Fin (d^2-1))) : P d π * jump G i o = jump G (π i) o * P d π := by
  cases o with
  | none => exact perm_site π i _
  | some k =>
    simp only [jump, MFInterchange.J, Matrix.smul_mul, Matrix.mul_smul, perm_site]

theorem twirl_perm {d n : ℕ} (G : GellMann d) (π : Equiv.Perm (Fin n)) (X : Op d n) :
    twirl G (P d π * X * (P d π)ᴴ) = P d π * twirl G X * (P d π)ᴴ := by
  have he := twirl_intertwine
    (fun p : Fin n × Option (Fin (d^2-1)) => jump G p.1 p.2)
    (fun p => jump G (π.symm p.1) p.2) (P d π) X (fun p => by
      rw [(jump_herm G p.1 p.2).eq, (jump_herm G (π.symm p.1) p.2).eq]
      simpa using (perm_jump π G (π.symm p.1) p.2).symm)
  have sum_relabel : DaviesMFHeis.jumpTwirl (fun p : Fin n × Option (Fin (d^2-1)) =>
      jump G (π.symm p.1) p.2) X = twirl G X := by
    change (∑ p : Fin n × Option (Fin (d^2-1)), (jump G (π.symm p.1) p.2)ᴴ * X *
      jump G (π.symm p.1) p.2) = ∑ p : Fin n × Option (Fin (d^2-1)), (jump G p.1 p.2)ᴴ * X * jump G p.1 p.2
    exact Equiv.sum_comp (π.symm.prodCongr (Equiv.refl (Option (Fin (d^2-1)))))
      (fun p => (jump G p.1 p.2)ᴴ * X * jump G p.1 p.2)
  rw [sum_relabel] at he
  exact he

end InterchangePort

open InterchangePort MFInterchange

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d)
    (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) (X : Op d n) :
    twirl G (conjQP U σ X) = conjQP U σ (twirl G X) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold conjQP
    rw [Matrix.conjTranspose_mul]
    have assoc (Y : Op d (m+1)) :
        Q (m+1) U * P d σ * Y * ((P d σ)ᴴ * (Q (m+1) U)ᴴ) =
          Q (m+1) U * (P d σ * Y * (P d σ)ᴴ) * (Q (m+1) U)ᴴ := by simp [Matrix.mul_assoc]
    rw [assoc, twirl_tensor (by omega), twirl_perm, assoc]
