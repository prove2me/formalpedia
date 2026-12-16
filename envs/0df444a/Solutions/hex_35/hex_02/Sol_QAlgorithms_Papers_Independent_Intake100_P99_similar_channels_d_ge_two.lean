-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.similar_channels_d_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:03:41.61181+00:00
-- url     : https://prove2.me/submissions/4b59d95d-3e07-4b1b-877b-b90605883ff0

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_34.hex_f7.Def_QAlgorithms_Papers_Independent_Dependency50_P48
import Definitions.hex_7d.hex_6a.Def_QAlgorithms_Papers_Independent_Information100_P22
import Definitions.hex_64.hex_d8.Def_QAlgorithms_Papers_Independent_Information100_P69
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_64.hex_d5.Def_FuchsVdGraaf_qBhattacharyya
import Theorems.hex_1d.hex_49.Thm_DiamondNorm_le_diamond_of_cp_sub
import Theorems.hex_61.hex_ac.Thm_MayersQBC_uhlmann_purification
import Theorems.hex_23.hex_b4.Thm_FuchsThesis_Fidelity_eq_3_28
import Theorems.hex_8b.hex_7e.Thm_FuchsVdGraaf_theorem_1

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P69 (diamond CP)
open QAlgorithms.Papers.Independent.Information100.P22 (densityPurification)
open QAlgorithms.Papers.Independent.Dependency50.P48 (IsDilation receiver)
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal Kronecker
  Matrix.Norms.L2Operator

set_option autoImplicit false

noncomputable section

namespace D2

variable {B : Type} [Fintype B] [DecidableEq B]
variable {d t : ℕ}

theorem isDensityMatrix_apply {iota kappa : Type} [Fintype iota] [DecidableEq iota]
    [Fintype kappa] (Phi : Superop iota kappa) (hPhi : IsChannel Phi)
    (rho : Matrix iota iota ℂ) (hrho : IsDensityMatrix rho) :
    IsDensityMatrix (Phi rho) := by
  obtain ⟨m, K, hk, hrep⟩ := hPhi
  rw [hrep rho, krausApply]
  constructor
  · refine Matrix.posSemidef_sum _ ?_
    intro j _
    have := hrho.1.conjTranspose_mul_mul_same (K j)ᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  · have hterm : ∀ j, (K j * rho * (K j)ᴴ).trace = ((K j)ᴴ * K j * rho).trace :=
      fun j => Matrix.trace_mul_cycle (K j) rho ((K j)ᴴ)
    rw [Matrix.trace_sum]
    simp only [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hk, Matrix.one_mul, hrho.2]

theorem star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : ‖z‖ ^ 2 = Complex.normSq z := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  rw [h2, Complex.normSq_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-! ### The two square-root functional calculi -/

variable {B : Type} [Fintype B] [DecidableEq B]

theorem sqrt_posSemidef (X : Matrix B B ℂ) : (CFC.sqrt X).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)

theorem cfc_sqrt_eq (X : Matrix B B ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix B B ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X
      = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

theorem traceNorm_bridge (M : Matrix B B ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  rw [WildeQIT.traceNorm, QAlgorithms.traceNorm,
    cfc_sqrt_eq _ (Matrix.posSemidef_conjTranspose_mul_self M)]

theorem inner_posSemidef (r0 r1 : Matrix B B ℂ) (h0 : r0.PosSemidef) :
    (CFC.sqrt r1 * r0 * CFC.sqrt r1).PosSemidef := by
  have hs := sqrt_posSemidef r1
  have := h0.conjTranspose_mul_mul_same (CFC.sqrt r1)
  rwa [hs.isHermitian] at this

theorem fidelity_bridge (r0 r1 : Matrix B B ℂ) (h0 : r0.PosSemidef) (h1 : r1.PosSemidef) :
    (Matrix.trace (CFC.sqrt (CFC.sqrt r1 * r0 * CFC.sqrt r1))).re = rootFidelity r1 r0 := by
  rw [rootFidelity, cfc_sqrt_eq r1 h1, cfc_sqrt_eq _ (inner_posSemidef r0 r1 h0)]

/-- Fuchs-van de Graaf in `QAlgorithms` vocabulary. -/
theorem two_sub_two_rootFidelity_le_traceNorm
    (r0 r1 : Matrix B B ℂ) (h0 : IsDensityMatrix r0) (h1 : IsDensityMatrix r1) :
    2 - 2 * rootFidelity r1 r0 ≤ QAlgorithms.traceNorm (r0 - r1) := by
  have hd0 : WildeQIT.IsDensityOperator r0 := ⟨h0.1, h0.2⟩
  have hd1 : WildeQIT.IsDensityOperator r1 := ⟨h1.1, h1.2⟩
  have hmain := (FuchsVdGraaf.theorem_1 r0 r1 hd0 hd1).2.2.2.1.1
  rw [(FuchsThesis.Fidelity.eq_3_28 r0 r1 hd0 hd1).1,
    fidelity_bridge r0 r1 h0.1 h1.1, traceNorm_bridge] at hmain
  linarith

theorem traceNorm_neg (M : Matrix B B ℂ) :
    QAlgorithms.traceNorm (-M) = QAlgorithms.traceNorm M := by
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, Matrix.conjTranspose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg]

/-! ### The canonical purification -/

theorem cp_of_isChannel {iota kappa : Type} [Fintype iota] [Fintype kappa] [DecidableEq iota]
    {Phi : Superop iota kappa} (h : IsChannel Phi) : CP Phi := by
  obtain ⟨m, K, _, hrep⟩ := h
  exact ⟨m, K, hrep⟩

theorem idTensorSuperop_sub {R iota kappa : Type} (Phi Psi : Superop iota kappa)
    (X : Matrix (R × iota) (R × iota) ℂ) :
    idTensorSuperop (R := R) (Phi - Psi) X
      = idTensorSuperop (R := R) Phi X - idTensorSuperop (R := R) Psi X := by
  ext p q
  simp [idTensorSuperop]

variable {t : ℕ}

theorem norm_sub_sq_of_states {I : Type} [Fintype I] (psi phi : EuclideanSpace ℂ I)
    (hp : IsState psi) (hq : IsState phi) (F : ℝ)
    (hF : inner ℂ psi phi = ((F : ℝ) : ℂ)) :
    ‖psi - phi‖ ^ 2 = 2 - 2 * F := by
  have h := @norm_sub_sq ℂ (EuclideanSpace ℂ I) _ _ _ psi phi
  rw [hF] at h
  rw [show RCLike.re ((F : ℝ) : ℂ) = F from rfl] at h
  rw [h, show ‖psi‖ = 1 from hp, show ‖phi‖ = 1 from hq]
  ring

theorem marginal {B : Type} [Fintype B] [DecidableEq B] (sigma : Matrix B B ℂ)
    (h : sigma.PosSemidef) :
    traceLeft (pureDensity (densityPurification sigma)) = sigma := by
  have hsq : CFC.sqrt sigma * CFC.sqrt sigma = sigma :=
    CFC.sqrt_mul_sqrt_self sigma h.nonneg
  have hherm : (CFC.sqrt sigma)ᴴ = CFC.sqrt sigma := (sqrt_posSemidef sigma).isHermitian
  ext b b'
  simp only [traceLeft, pureDensity, densityPurification, Matrix.of_apply, cfc_sqrt_eq sigma h]
  have step : ∀ a : B, conj (CFC.sqrt sigma b' a) = CFC.sqrt sigma a b' := by
    intro a
    calc conj (CFC.sqrt sigma b' a) = (CFC.sqrt sigma)ᴴ a b' := rfl
      _ = CFC.sqrt sigma a b' := by rw [hherm]
  calc ∑ a, CFC.sqrt sigma b a * conj (CFC.sqrt sigma b' a)
      = ∑ a, CFC.sqrt sigma b a * CFC.sqrt sigma a b' := by
        refine Finset.sum_congr rfl ?_
        intro a _
        rw [step a]
    _ = (CFC.sqrt sigma * CFC.sqrt sigma) b b' := rfl
    _ = sigma b b' := by rw [hsq]

theorem unit {B : Type} [Fintype B] [DecidableEq B] (sigma : Matrix B B ℂ)
    (h : IsDensityMatrix sigma) : IsState (densityPurification sigma) := by
  have hm := marginal sigma h.1
  have key : (∑ p : B × B, ‖(densityPurification sigma) p‖ ^ 2) = 1 := by
    have hre : ∀ p : B × B, ‖(densityPurification sigma) p‖ ^ 2
        = ((densityPurification sigma) p * conj ((densityPurification sigma) p)).re := by
      intro p
      rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
      simp [Complex.normSq_apply, Complex.mul_re]
    simp only [hre]
    rw [← Complex.re_sum]
    have hsum : (∑ p : B × B, (densityPurification sigma) p
        * conj ((densityPurification sigma) p)) = sigma.trace := by
      rw [Matrix.trace]
      have hb : ∀ b : B, sigma.diag b
          = ∑ a : B, (densityPurification sigma) (a, b)
              * conj ((densityPurification sigma) (a, b)) := by
        intro b
        have := congrFun (congrFun hm b) b
        simp only [traceLeft, pureDensity, Matrix.of_apply] at this
        exact this.symm
      simp only [hb]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [hsum, h.2]
    simp
  have hsq : ‖densityPurification sigma‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    exact key
  have hroot : ‖densityPurification sigma‖ = Real.sqrt (‖densityPurification sigma‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm
  rw [show IsState (densityPurification sigma) = (‖densityPurification sigma‖ = 1) from rfl,
    hroot, hsq, Real.sqrt_one]

noncomputable def mecol (d : ℕ) : Matrix (Fin d × Fin d) (Fin 1) ℂ :=
  Matrix.of fun x _ => if x.1 = x.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

noncomputable def me (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  mecol d * (mecol d)ᴴ

theorem me_posSemidef : (me d).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _

theorem me_trace (hd : 0 < d) : (me d).trace = 1 := by
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hs : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hdR)]
    push_cast
    ring
  have hdiag : ∀ x : Fin d × Fin d, (me d) x x
      = if x.1 = x.2 then (d : ℂ)⁻¹ else 0 := by
    intro x
    simp only [me, Matrix.mul_apply, Matrix.conjTranspose_apply, mecol, Matrix.of_apply,
      Fin.sum_univ_one]
    by_cases h : x.1 = x.2
    · simp only [h, if_true]
      rw [show star ((((Real.sqrt d : ℝ) : ℂ))⁻¹) = (((Real.sqrt d : ℝ) : ℂ))⁻¹ by
        rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _]
      exact hs
    · simp [h]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdne : (d : ℂ) ≠ 0 := by simp only [ne_eq, Nat.cast_eq_zero]; omega
  field_simp

theorem isDensityMatrix_me (hd : 0 < d) : IsDensityMatrix (me d) :=
  ⟨me_posSemidef, me_trace hd⟩

theorem traceNorm_me (hd : 0 < d) : traceNorm (me d) ≤ 1 := by
  have hps : (me d).PosSemidef := me_posSemidef
  have hsqps : ((me d) * (me d)).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self (me d)
    rwa [hps.isHermitian] at this
  have hb : cfc Real.sqrt ((me d)ᴴ * me d) = me d := by
    rw [hps.isHermitian]
    have h : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ me d := hps.nonneg
    have hnn : (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ≤ (me d) * (me d) :=
      hsqps.nonneg
    have e : cfc Real.sqrt ((me d) * (me d))
        = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) ((me d) * (me d)) := by
      refine cfc_congr ?_
      intro x hx
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hnn hx
      simp only []
      rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
    rw [e, ← cfc_nnreal_eq_real NNReal.sqrt _ hnn, ← CFC.sqrt_eq_cfc,
      show (me d) * (me d) = (me d) ^ 2 from (sq (me d)).symm, CFC.sqrt_sq (me d) h]
  rw [traceNorm, hb, me_trace hd]
  simp

/-- The trace of a partial trace is the trace. -/
theorem trace_traceRight {A B : Type} [Fintype A] [Fintype B]
    (M : Matrix (A × B) (A × B) ℂ) : (traceRight M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, traceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]

theorem kron_apply' {A B C D : Type*} (U : Matrix A C ℂ) (V : Matrix B D ℂ)
    (x : A × B) (y : C × D) : (U ⊗ₖ V) x y = U x.1 y.1 * V x.2 y.2 := rfl

theorem sum_ite_const {α M : Type*} [Fintype α] [AddCommMonoid M] (c : Prop) [Decidable c]
    (f : α → M) : (∑ a : α, if c then f a else 0) = if c then ∑ a : α, f a else 0 := by
  split <;> simp

theorem idTensorSuperop_krausApply {R ι κ K : Type*} [Fintype R] [DecidableEq R] [Fintype ι]
    [Fintype κ] [Fintype K] (E : K → Matrix κ ι ℂ) (X : Matrix (R × ι) (R × ι) ℂ) :
    idTensorSuperop (krausApply E) X
      = ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ E k) * X * (((1 : Matrix R R ℂ) ⊗ₖ E k))ᴴ := by
  classical
  ext p q
  simp only [idTensorSuperop, krausApply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, kron_apply', Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul, map_zero,
    apply_ite (star : ℂ → ℂ), star_zero, sum_ite_const,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul, Finset.mul_sum, one_mul, map_one]

/-- Pull a finite sum out of the right Kronecker factor. -/
theorem kron_sum {R ι κ K : Type*} [Fintype K] (A : Matrix R R ℂ) (B : K → Matrix κ ι ℂ) :
    (∑ k, A ⊗ₖ B k) = A ⊗ₖ (∑ k, B k) := by
  ext x y
  simp only [Matrix.sum_apply, kron_apply', Matrix.sum_apply, Finset.mul_sum]

/-- Tensoring with an identity register preserves being a channel. -/
theorem isChannel_idTensorSuperop {R ι κ : Type*} [Fintype R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Phi : Superop ι κ) (h : IsChannel Phi) :
    IsChannel (idTensorSuperop (R := R) Phi) := by
  obtain ⟨m, K, hk, hrep⟩ := h
  refine ⟨m, fun k => (1 : Matrix R R ℂ) ⊗ₖ K k, ?_, ?_⟩
  · have hterm : ∀ k, (((1 : Matrix R R ℂ) ⊗ₖ K k))ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k)
        = (1 : Matrix R R ℂ) ⊗ₖ ((K k)ᴴ * K k) := by
      intro k
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul]
    show (∑ k, (((1 : Matrix R R ℂ) ⊗ₖ K k))ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k)) = 1
    simp only [hterm]
    rw [kron_sum, hk, Matrix.one_kronecker_one]
  · intro rho
    have : idTensorSuperop (R := R) Phi rho = idTensorSuperop (R := R) (krausApply K) rho := by
      simp only [idTensorSuperop]
      ext p q
      rw [Matrix.of_apply, Matrix.of_apply, hrep]
    rw [this, idTensorSuperop_krausApply, krausApply]

/-- A channel is trace preserving on every matrix, not only on states. -/
theorem trace_apply {iota kappa : Type} [Fintype iota] [DecidableEq iota] [Fintype kappa]
    (Phi : Superop iota kappa) (h : IsChannel Phi) (rho : Matrix iota iota ℂ) :
    (Phi rho).trace = rho.trace := by
  obtain ⟨m, K, hk, hrep⟩ := h
  rw [hrep rho, krausApply, Matrix.trace_sum]
  have hterm : ∀ j, (K j * rho * (K j)ᴴ).trace = ((K j)ᴴ * K j * rho).trace :=
    fun j => Matrix.trace_mul_cycle (K j) rho ((K j)ᴴ)
  simp only [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hk, Matrix.one_mul]

/-- Testing a matrix against a single matrix unit reads off one entry. -/
theorem trace_mul_single {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (p p' : n) : (M * Matrix.single p' p (1 : ℂ)).trace = M p p' := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
    mul_zero, ite_and]
  rw [Finset.sum_comm]
  simp only [sum_ite_const, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **A receiver that reproduces a channel is automatically an isometry.** -/
theorem isDilation_of_receiver {P Q E : Type} [Fintype P] [DecidableEq P] [Fintype Q]
    [DecidableEq Q] [Fintype E] [DecidableEq E]
    (U : Matrix (Q × E) P ℂ) (Phi : Superop P Q) (hPhi : IsChannel Phi)
    (hrec : receiver U = Phi) : IsDilation U := by
  have hall : ∀ rho : Matrix P P ℂ, (Uᴴ * U * rho).trace = ((1 : Matrix P P ℂ) * rho).trace := by
    intro rho
    have h1 : (traceRight (U * rho * Uᴴ)).trace = (U * rho * Uᴴ).trace :=
      trace_traceRight _
    have h2 : (U * rho * Uᴴ).trace = (Uᴴ * U * rho).trace :=
      Matrix.trace_mul_cycle U rho Uᴴ
    have h3 : (traceRight (U * rho * Uᴴ)).trace = rho.trace := by
      have : traceRight (U * rho * Uᴴ) = Phi rho := by rw [← hrec]; rfl
      rw [this, trace_apply Phi hPhi rho]
    rw [Matrix.one_mul, ← h3, h1, h2]
  show Uᴴ * U = 1
  ext p p'
  have := hall (Matrix.single p' p (1 : ℂ))
  rwa [trace_mul_single, trace_mul_single] at this

theorem frobNorm_eq_sqrt {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem frobNorm_sq {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobNorm_eq_sqrt, Real.sq_sqrt (by positivity)]

/-- The dilation index as a pair of Uhlmann indices. -/
def pe2 (env : Fin (d * t) ≃ Fin d × Fin t) :
    (Fin t × Fin (d * t)) × Fin d ≃ (Fin d × Fin t) × (Fin d × Fin t) where
  toFun := fun z => (env z.1.2, (z.2, z.1.1))
  invFun := fun y => ((y.2.2, env.symm y.1), y.2.1)
  left_inv := by intro z; simp
  right_inv := by intro y; simp

noncomputable def mkU (env : Fin (d * t) ≃ Fin d × Fin t)
    (psi : EuclideanSpace ℂ ((Fin d × Fin t) × (Fin d × Fin t))) :
    Matrix (Fin t × Fin (d * t)) (Fin d) ℂ :=
  Matrix.of fun x p => ((Real.sqrt d : ℝ) : ℂ) * psi (env x.2, (p, x.1))

/-- Reading two unit vectors as dilations scales the squared distance by `d`. -/
theorem frobNorm_sub_sq (env : Fin (d * t) ≃ Fin d × Fin t)
    (f g : EuclideanSpace ℂ ((Fin d × Fin t) × (Fin d × Fin t))) :
    frobNorm (mkU env f - mkU env g) ^ 2 = (d : ℝ) * ‖f - g‖ ^ 2 := by
  have hdn : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
  rw [frobNorm_sq]
  have hentry : ∀ (x : Fin t × Fin (d * t)) (p : Fin d),
      ‖(mkU env f - mkU env g) x p‖ ^ 2
        = (d : ℝ) * ‖(f - g) (env x.2, (p, x.1))‖ ^ 2 := by
    intro x p
    have hsub : (mkU env f - mkU env g) x p
        = ((Real.sqrt d : ℝ) : ℂ) * ((f - g) (env x.2, (p, x.1))) := by
      simp only [Matrix.sub_apply, mkU, Matrix.of_apply, PiLp.sub_apply]
      ring
    rw [hsub, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hdn]
  simp only [hentry]
  have hpull : (∑ x : Fin t × Fin (d * t), ∑ p : Fin d,
      (d : ℝ) * ‖(f - g) (env x.2, (p, x.1))‖ ^ 2)
      = (d : ℝ) * ∑ x : Fin t × Fin (d * t), ∑ p : Fin d,
          ‖(f - g) (env x.2, (p, x.1))‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  congr 1
  have hcomb : (∑ z : (Fin t × Fin (d * t)) × Fin d, ‖(f - g) (pe2 env z)‖ ^ 2)
      = ∑ x : Fin t × Fin (d * t), ∑ p : Fin d, ‖(f - g) (env x.2, (p, x.1))‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [← hcomb, Equiv.sum_comp (pe2 env) (fun y => ‖(f - g) y‖ ^ 2),
    EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

theorem frobNorm_nonneg {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobNorm A := by rw [frobNorm_eq_sqrt]; positivity

open scoped Matrix.Norms.L2Operator in
theorem spec_le_frob {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : specNorm A ≤ frobNorm A := by
  rw [show specNorm A = ‖A‖ from rfl, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) ?_
  intro v
  have hap : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v
      = WithLp.toLp 2 (A *ᵥ WithLp.ofLp v) := rfl
  rw [hap, EuclideanSpace.norm_eq]
  have hrow : ∀ i : m, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2
      ≤ (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    intro i
    set row : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j => conj (A i j)) with hrowdef
    have hinner : inner ℂ row v = (A *ᵥ WithLp.ofLp v) i := by
      rw [PiLp.inner_apply, Matrix.mulVec]
      simp only [hrowdef, dotProduct, RCLike.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    have hcs : ‖inner ℂ row v‖ ≤ ‖row‖ * ‖v‖ := norm_inner_le_norm (𝕜 := ℂ) row v
    rw [hinner] at hcs
    have hrn : ‖row‖ ^ 2 = ∑ j, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp [hrowdef]
    calc ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2 ≤ (‖row‖ * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by rw [mul_pow, hrn]
  have hsum : (∑ i, ‖(A *ᵥ WithLp.ofLp v) i‖ ^ 2)
      ≤ (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => hrow i)
  rw [frobNorm_eq_sqrt]
  rw [show Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖
      = Real.sqrt ((∑ i, ∑ j, ‖A i j‖ ^ 2) * ‖v‖ ^ 2) by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.sqrt_le_sqrt hsum

theorem me_apply (x y : Fin d × Fin d) :
    me d x y = (if x.1 = x.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0)
             * (if y.1 = y.2 then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) := by
  simp only [me, Matrix.mul_apply, Matrix.conjTranspose_apply, mecol, Matrix.of_apply,
    Fin.sum_univ_one]
  congr 1
  split <;> simp [Complex.conj_ofReal]

/-- The Choi block that `idTensorSuperop` feeds to the channel. -/
theorem choi_block (p p' : Fin d) :
    (Matrix.of fun i i' => me d (p, i) (p', i'))
      = Matrix.single p p' (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) := by
  ext i i'
  rw [Matrix.of_apply, me_apply, Matrix.single_apply]
  by_cases h1 : p = i <;> by_cases h2 : p' = i' <;> simp [h1, h2]

/-- **The Choi correspondence.** If `psi` purifies the Choi state of `E`, then the matrix read off
`psi` is a dilation of `E` -- on every input, not just the maximally entangled one. -/
theorem receiver_of_purifies (hd : 0 < d)
    (E : Superop (Fin d) (Fin t)) (m : ℕ) (K : Fin m → Matrix (Fin t) (Fin d) ℂ)
    (hrep : ∀ rho, E rho = krausApply K rho)
    (env : Fin (d * t) ≃ Fin d × Fin t)
    (psi : EuclideanSpace ℂ ((Fin d × Fin t) × (Fin d × Fin t)))
    (hpur : traceLeft (pureDensity psi) = idTensorSuperop (R := Fin d) E (me d)) :
    receiver (Matrix.of fun (x : Fin t × Fin (d * t)) (p : Fin d) =>
        ((Real.sqrt d : ℝ) : ℂ) * psi (env x.2, (p, x.1))) = E := by
  set U : Matrix (Fin t × Fin (d * t)) (Fin d) ℂ :=
    Matrix.of fun x p => ((Real.sqrt d : ℝ) : ℂ) * psi (env x.2, (p, x.1)) with hUdef
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hsqrt : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hdR)]
    norm_cast
  have hsqinv : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [← mul_inv, hsqrt]
  have hdne : (d : ℂ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]; omega
  -- the single identity the whole lemma turns on
  have key : ∀ (q q' : Fin t) (p p' : Fin d),
      (∑ h : Fin (d * t), U (q, h) p * star (U (q', h) p'))
        = ∑ j, K j q p * star (K j q' p') := by
    intro q q' p p'
    have hstep : ∀ h : Fin (d * t), U (q, h) p * star (U (q', h) p')
        = (d : ℂ) * (psi (env h, (p, q)) * conj (psi (env h, (p', q')))) := by
      intro h
      simp only [hUdef, Matrix.of_apply, star_mul', RCLike.star_def,
        Complex.conj_ofReal]
      rw [show ∀ z : ℂ, (starRingEnd ℂ) z = star z from fun _ => rfl]
      rw [← hsqrt]
      ring
    simp only [hstep]
    rw [← Finset.mul_sum,
      Equiv.sum_comp env (fun a => psi (a, (p, q)) * conj (psi (a, (p', q'))))]
    have hmar : (∑ a, psi (a, (p, q)) * conj (psi (a, (p', q'))))
        = idTensorSuperop (R := Fin d) E (me d) (p, q) (p', q') := by
      have := congrFun (congrFun hpur (p, q)) (p', q')
      simpa only [traceLeft, pureDensity, Matrix.of_apply] using this
    rw [hmar]
    -- expand the Choi entry through the Kraus family
    have hentry : idTensorSuperop (R := Fin d) E (me d) (p, q) (p', q')
        = (d : ℂ)⁻¹ * ∑ j, K j q p * star (K j q' p') := by
      simp only [idTensorSuperop, Matrix.of_apply]
      rw [choi_block p p', hrep, krausApply, hsqinv]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.single_apply, ite_and, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hentry, ← mul_assoc, mul_inv_cancel₀ hdne, one_mul]
  -- both sides are the same triple sum, with `key` bridging the inner factor
  funext rho
  ext q q'
  have hL : receiver U rho q q'
      = ∑ p' : Fin d, ∑ p : Fin d,
          rho p p' * (∑ h : Fin (d * t), U (q, h) p * star (U (q', h) p')) := by
    simp only [receiver, traceRight, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  have hR : E rho q q'
      = ∑ p' : Fin d, ∑ p : Fin d, rho p p' * (∑ j, K j q p * star (K j q' p')) := by
    rw [hrep, krausApply]
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL, hR]
  simp only [key]

theorem specNorm_nonneg {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ specNorm A := norm_nonneg A

end D2

open D2

theorem solution
    (d t : ℕ) (hd : 2 ≤ d) (ht : 0 < t)
    (E0 E1 : Superop (Fin d) (Fin t))
    (hE0 : IsChannel E0) (hE1 : IsChannel E1)
    (epsilon : ℝ) (hclose : diamond (E0 - E1) < epsilon) :
    ∃ U0 U1 : Matrix (Fin t × Fin (d * t)) (Fin d) ℂ,
      IsDilation U0 ∧ receiver U0 = E0 ∧
      IsDilation U1 ∧ receiver U1 = E1 ∧
      specNorm (U0 - U1) ^ 2 < (d : ℝ) * epsilon := by
  have hd0 : 0 < d := by omega
  have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
  obtain ⟨m0, K0, hk0, hrep0⟩ := id hE0
  obtain ⟨m1, K1, hk1, hrep1⟩ := id hE1
  let env : Fin (d * t) ≃ Fin d × Fin t := finProdFinEquiv.symm
  -- the two Choi states
  have hds0 : IsDensityMatrix (idTensorSuperop (R := Fin d) E0 (me d)) :=
    isDensityMatrix_apply _ (isChannel_idTensorSuperop E0 hE0) _ (isDensityMatrix_me hd0)
  have hds1 : IsDensityMatrix (idTensorSuperop (R := Fin d) E1 (me d)) :=
    isDensityMatrix_apply _ (isChannel_idTensorSuperop E1 hE1) _ (isDensityMatrix_me hd0)
  -- their canonical purifications
  have hp0 : IsState (densityPurification (idTensorSuperop (R := Fin d) E0 (me d))) :=
    unit _ hds0
  have hp1 : IsState (densityPurification (idTensorSuperop (R := Fin d) E1 (me d))) :=
    unit _ hds1
  have hm0 : traceLeft (pureDensity
      (densityPurification (idTensorSuperop (R := Fin d) E0 (me d))))
      = idTensorSuperop (R := Fin d) E0 (me d) := marginal _ hds0.1
  have hm1 : traceLeft (pureDensity
      (densityPurification (idTensorSuperop (R := Fin d) E1 (me d))))
      = idTensorSuperop (R := Fin d) E1 (me d) := marginal _ hds1.1
  obtain ⟨psi01, hst01, hmar01, hinner⟩ :=
    MayersQBC.uhlmann_purification
      (densityPurification (idTensorSuperop (R := Fin d) E0 (me d)))
      (densityPurification (idTensorSuperop (R := Fin d) E1 (me d))) hp0 hp1
  rw [hm0, hm1] at hinner
  rw [hm0] at hmar01
  have hrec0 : receiver (mkU env psi01) = E0 :=
    receiver_of_purifies hd0 E0 m0 K0 hrep0 env psi01 hmar01
  have hrec1 : receiver (mkU env
      (densityPurification (idTensorSuperop (R := Fin d) E1 (me d)))) = E1 :=
    receiver_of_purifies hd0 E1 m1 K1 hrep1 env _ hm1
  refine ⟨mkU env psi01,
    mkU env (densityPurification (idTensorSuperop (R := Fin d) E1 (me d))),
    isDilation_of_receiver _ E0 hE0 hrec0, hrec0,
    isDilation_of_receiver _ E1 hE1 hrec1, hrec1, ?_⟩
  -- the quantitative step
  have hfrob := frobNorm_sub_sq env psi01
    (densityPurification (idTensorSuperop (R := Fin d) E1 (me d)))
  have hnorm := norm_sub_sq_of_states _ _ hst01 hp1 _ hinner
  have hfv := two_sub_two_rootFidelity_le_traceNorm
    (idTensorSuperop (R := Fin d) E1 (me d))
    (idTensorSuperop (R := Fin d) E0 (me d)) hds1 hds0
  have hneg : traceNorm (idTensorSuperop (R := Fin d) E1 (me d)
      - idTensorSuperop (R := Fin d) E0 (me d))
      = traceNorm (idTensorSuperop (R := Fin d) E0 (me d)
      - idTensorSuperop (R := Fin d) E1 (me d)) := by
    rw [← traceNorm_neg (idTensorSuperop (R := Fin d) E0 (me d)
      - idTensorSuperop (R := Fin d) E1 (me d))]
    congr 1
    abel
  rw [hneg] at hfv
  have hdia : traceNorm (idTensorSuperop (R := Fin d) E0 (me d)
      - idTensorSuperop (R := Fin d) E1 (me d)) < epsilon := by
    have hle := DiamondNorm.le_diamond_of_cp_sub (A := Fin d) (B := Fin t) E0 E1
      (cp_of_isChannel hE0) (cp_of_isChannel hE1) (me d) (traceNorm_me hd0)
    rw [idTensorSuperop_sub] at hle
    linarith
  have hsp := spec_le_frob (mkU env psi01
      - mkU env (densityPurification (idTensorSuperop (R := Fin d) E1 (me d))))
  have hsq : specNorm (mkU env psi01
      - mkU env (densityPurification (idTensorSuperop (R := Fin d) E1 (me d)))) ^ 2
      ≤ frobNorm (mkU env psi01
      - mkU env (densityPurification (idTensorSuperop (R := Fin d) E1 (me d)))) ^ 2 :=
    pow_le_pow_left₀ (specNorm_nonneg _) hsp 2
  rw [hfrob, hnorm] at hsq
  nlinarith [hsq, hfv, hdia, hdR]

end
