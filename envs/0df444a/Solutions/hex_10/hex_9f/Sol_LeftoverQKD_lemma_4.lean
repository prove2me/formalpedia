-- Prove2me | solution 1 for LeftoverQKD.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:58:43.083485+00:00
-- url     : https://prove2.me/submissions/cb9e4041-2b1f-4781-be6c-53c280a79882

import Mathlib
import Definitions.hex_81.hex_52.Def_WildeQIT_hsNorm
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix
open scoped MatrixOrder ComplexOrder ENNReal

open LeftoverQKD

namespace LQ4

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `Re Tr(Y† Y) = Σ |Y_ij|²`. -/
lemma re_trace_conj_mul_self (Y : Matrix d d ℂ) :
    (Yᴴ * Y).trace.re = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  simp only [trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma hsNorm_sq (Y : Matrix d d ℂ) : WildeQIT.hsNorm Y ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  unfold WildeQIT.hsNorm
  rw [Real.sq_sqrt, re_trace_conj_mul_self]
  rw [re_trace_conj_mul_self]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))

lemma hsNorm_nonneg (Y : Matrix d d ℂ) : 0 ≤ WildeQIT.hsNorm Y := Real.sqrt_nonneg _

/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing. -/
lemma re_trace_mul_le (Y Z : Matrix d d ℂ) :
    (Y * Z).trace.re ≤ WildeQIT.hsNorm Y * WildeQIT.hsNorm Z := by
  have h1 : (Y * Z).trace.re ≤ ∑ p : d × d, ‖Y p.1 p.2‖ * ‖Z p.2 p.1‖ := by
    simp only [trace, diag, mul_apply, Complex.re_sum]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    exact (Complex.re_le_norm _).trans (norm_mul_le _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (d × d))
    (fun p => ‖Y p.1 p.2‖) (fun p => ‖Z p.2 p.1‖)
  have e1 : ∑ p : d × d, ‖Y p.1 p.2‖ ^ 2 = WildeQIT.hsNorm Y ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type]
  have e2 : ∑ p : d × d, ‖Z p.2 p.1‖ ^ 2 = WildeQIT.hsNorm Z ^ 2 := by
    rw [hsNorm_sq, Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, e2, Real.sqrt_sq (hsNorm_nonneg _), Real.sqrt_sq (hsNorm_nonneg _)] at h2
  exact h1.trans h2

/-- Injectivity of `J_σ` for `σ > 0`. -/
lemma buresJ_inj {σ : Matrix d d ℂ} (hσ : σ.PosDef) {B : Matrix d d ℂ} (h : buresJ σ B = 0) :
    B = 0 := by
  unfold buresJ at h
  have h2 : σ * B + B * σ = 0 := by
    have := congrArg (fun M => (2 : ℂ) • M) h
    simpa [smul_smul] using this
  -- `Tr(B† σ B) + Tr(B† B σ) = 0`, both terms are nonnegative
  have e : (Bᴴ * σ * B).trace + (B * σ * Bᴴ).trace = 0 := by
    have : Bᴴ * (σ * B + B * σ) = 0 := by rw [h2, Matrix.mul_zero]
    rw [Matrix.mul_add] at this
    have h3 := congrArg Matrix.trace this
    rw [trace_add, trace_zero] at h3
    rw [Matrix.mul_assoc, ← h3]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have p1 : 0 ≤ (Bᴴ * σ * B).trace := (hσ.posSemidef.conjTranspose_mul_mul_same B).trace_nonneg
  have p2 : 0 ≤ (B * σ * Bᴴ).trace := (hσ.posSemidef.mul_mul_conjTranspose_same B).trace_nonneg
  have z1 : (Bᴴ * σ * B).trace = 0 := by
    have := add_eq_zero_iff_of_nonneg p1 p2
    exact (this.mp e).1
  -- each column of `B` vanishes
  ext i j
  have hcol : star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) = 0 := by
    have hsum : (Bᴴ * σ * B).trace = ∑ j, star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) := by
      simp only [trace, diag, mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      ring
    have hnn : ∀ j, 0 ≤ star (fun k => B k j) ⬝ᵥ (σ *ᵥ fun k => B k j) :=
      fun j => hσ.posSemidef.dotProduct_mulVec_nonneg _
    rw [hsum] at z1
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp z1 j (Finset.mem_univ _)
  by_contra hne
  have hv : (fun k => B k j) ≠ 0 := by
    intro h0; exact hne (by simpa using congrFun h0 i)
  have := hσ.dotProduct_mulVec_pos hv
  rw [hcol] at this
  exact lt_irrefl _ this


/-- `J_σ` as a linear map. -/
noncomputable def Jlin (σ : Matrix d d ℂ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun B := buresJ σ B
  map_add' B B' := by
    unfold buresJ; rw [Matrix.mul_add, Matrix.add_mul]; simp only [smul_add]; abel
  map_smul' c B := by
    unfold buresJ
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_add, smul_smul, mul_comm c]

lemma buresJ_sub (σ B B' : Matrix d d ℂ) : buresJ σ (B - B') = buresJ σ B - buresJ σ B' :=
  (Jlin σ).map_sub B B'

lemma buresJ_exists {σ : Matrix d d ℂ} (hσ : σ.PosDef) (R : Matrix d d ℂ) :
    ∃ B, buresJ σ B = R := by
  have hinj : Function.Injective (Jlin σ) := by
    intro B B' h
    have h2 : buresJ σ (B - B') = 0 := by
      rw [buresJ_sub]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp (buresJ_inj hσ h2)
  obtain ⟨B, hB⟩ := (LinearMap.injective_iff_surjective.mp hinj) R
  exact ⟨B, hB⟩

lemma buresJ_unique {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B B' : Matrix d d ℂ}
    (hB : buresJ σ B = R) (hB' : buresJ σ B' = R) : B = B' := by
  have h2 : buresJ σ (B - B') = 0 := by rw [buresJ_sub, hB, hB', sub_self]
  exact sub_eq_zero.mp (buresJ_inj hσ h2)

lemma buresJ_conjT {σ : Matrix d d ℂ} (hσ : σ.IsHermitian) (B : Matrix d d ℂ) :
    buresJ σ Bᴴ = (buresJ σ B)ᴴ := by
  unfold buresJ
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hσ.eq]
  simp only [star_div₀, star_one, star_ofNat]
  rw [add_comm]

lemma buresJ_herm {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B : Matrix d d ℂ} (hR : R.IsHermitian)
    (hB : buresJ σ B = R) : B.IsHermitian := by
  have : buresJ σ Bᴴ = R := by rw [buresJ_conjT hσ.1, hB, hR.eq]
  exact buresJ_unique hσ this hB

lemma buresSqAt_eq {σ : Matrix d d ℂ} (hσ : σ.PosDef) {R B : Matrix d d ℂ} (hB : buresJ σ B = R) :
    buresSqAt σ R = ENNReal.ofReal (R * B).trace.re := by
  unfold buresSqAt
  apply le_antisymm
  · exact iInf₂_le B hB
  · refine le_iInf₂ (fun B' hB' => ?_)
    rw [buresJ_unique hσ hB' hB]

/-- `Tr(R B) = Tr(B σ B) + τ Tr(B B)` when `J_{σ + τ}(B) = R`. -/
lemma trace_RB {σ R B : Matrix d d ℂ} (τ : ℝ) (hB : buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R) :
    (R * B).trace = (B * σ * B).trace + (τ : ℂ) * (B * B).trace := by
  rw [← hB]
  unfold buresJ
  have h1 : (σ * B * B).trace = (B * σ * B).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul, smul_add, h1]
  ring


lemma posDef_shift {σ : Matrix d d ℂ} (hσ : σ.PosSemidef) {τ : ℝ} (hτ : 0 < τ) :
    (σ + (τ : ℂ) • (1 : Matrix d d ℂ)).PosDef :=
  Matrix.PosDef.posSemidef_add hσ (Matrix.PosDef.one.smul (by exact_mod_cast hτ))

lemma re_trace_BσB_nonneg {σ B : Matrix d d ℂ} (hσ : σ.PosSemidef) (hB : B.IsHermitian) :
    0 ≤ (B * σ * B).trace.re := by
  have h := (hσ.conjTranspose_mul_mul_same B).trace_nonneg
  rw [hB.eq] at h
  exact (Complex.nonneg_iff.mp h).1

lemma re_trace_BB {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (B * B).trace.re = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  have := re_trace_conj_mul_self B
  rw [hB.eq] at this
  exact this

/-- The key estimate: `Tr(R B_τ) ≤ ‖Y‖₂²` for every `Y` with `R = Re(Y √σ)`. -/
lemma trace_le_hs {σ R B Y : Matrix d d ℂ} (hσ : σ.PosSemidef) {τ : ℝ} (hτ : 0 < τ)
    (hR : R.IsHermitian) (hB : buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R)
    (hY : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)) :
    (R * B).trace.re ≤ WildeQIT.hsNorm Y ^ 2 := by
  set S := CFC.sqrt σ with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hBh : B.IsHermitian := buresJ_herm (posDef_shift hσ hτ) hR hB
  -- `Re Tr(R B) = Re Tr(Y (S B))`
  have e1 : (R * B).trace.re = (Y * (S * B)).trace.re := by
    have hc : ((Y * S)ᴴ * B).trace = star ((Y * (S * B)).trace) := by
      rw [← trace_conjTranspose]
      simp only [conjTranspose_mul, hBh.eq, hS.1.eq]
      rw [Matrix.trace_mul_comm (S * Yᴴ) B, Matrix.mul_assoc]
    rw [hY, Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, hc]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
      Complex.add_im, Complex.conj_im]
    norm_num
    rw [Matrix.mul_assoc]
    ring
  -- `‖S B‖₂² = Tr(B σ B) ≤ Tr(R B)`
  have e2 : WildeQIT.hsNorm (S * B) ^ 2 = (B * σ * B).trace.re := by
    unfold WildeQIT.hsNorm
    rw [Real.sq_sqrt (by rw [re_trace_conj_mul_self]; positivity)]
    rw [conjTranspose_mul, hBh.eq, hS.1.eq, ← hSS]
    simp only [Matrix.mul_assoc]
  have e3 := trace_RB τ hB
  have hBB : 0 ≤ (B * B).trace.re := by
    rw [re_trace_BB hBh]; positivity
  have ht : (R * B).trace.re = (B * σ * B).trace.re + τ * (B * B).trace.re := by
    rw [e3]; simp [Complex.add_re, Complex.mul_re]
  have hle1 : (R * B).trace.re ≤ WildeQIT.hsNorm Y * WildeQIT.hsNorm (S * B) := by
    rw [e1]; exact re_trace_mul_le Y (S * B)
  have hle2 : WildeQIT.hsNorm (S * B) ^ 2 ≤ (R * B).trace.re := by
    rw [e2, ht]; nlinarith
  have ha := hsNorm_nonneg Y
  have hb := hsNorm_nonneg (S * B)
  nlinarith


lemma le_dir {R σ : Matrix d d ℂ} (hR : R.IsHermitian) (hσ : σ.PosSemidef) :
    buresSq σ R ≤
      ⨅ (Y : Matrix d d ℂ) (_ : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)),
        ENNReal.ofReal (WildeQIT.hsNorm Y ^ 2) := by
  unfold buresSq
  refine iSup₂_le (fun τ hτ => le_iInf₂ (fun Y hY => ?_))
  obtain ⟨B, hB⟩ := buresJ_exists (posDef_shift hσ hτ) R
  rw [buresSqAt_eq (posDef_shift hσ hτ) hB]
  exact ENNReal.ofReal_le_ofReal (trace_le_hs hσ hτ hR hB hY)

lemma ge_dir {R σ : Matrix d d ℂ} (hR : R.IsHermitian) (hσ : σ.PosSemidef) :
    (⨅ (Y : Matrix d d ℂ) (_ : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)),
        ENNReal.ofReal (WildeQIT.hsNorm Y ^ 2)) ≤ buresSq σ R := by
  by_cases htop : buresSq σ R = ⊤
  · rw [htop]; exact le_top
  set L := (buresSq σ R).toReal with hL
  set S := CFC.sqrt σ with hSdef
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hSS : S * S = σ := CFC.sqrt_mul_sqrt_self σ hσ.nonneg
  have hbound : ∀ τ : ℝ, 0 < τ → ∀ B, buresJ (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) B = R →
      (R * B).trace.re ≤ L := by
    intro τ hτ B hB
    have h1 : buresSqAt (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) R ≤ buresSq σ R := by
      unfold buresSq
      exact le_iSup₂ (f := fun (τ : ℝ) (_ : 0 < τ) => buresSqAt (σ + (τ : ℂ) • (1 : Matrix d d ℂ)) R) τ hτ
    rw [buresSqAt_eq (posDef_shift hσ hτ) hB] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp h1
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  set τs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hτsdef
  have hτs : ∀ k, 0 < τs k := fun k => by positivity
  choose Bs hBs using fun k => buresJ_exists (posDef_shift hσ (hτs k)) R
  have hBh : ∀ k, (Bs k).IsHermitian := fun k => buresJ_herm (posDef_shift hσ (hτs k)) hR (hBs k)
  have htr : ∀ k, (R * Bs k).trace.re = (Bs k * σ * Bs k).trace.re +
      τs k * (Bs k * Bs k).trace.re := by
    intro k
    rw [trace_RB (τs k) (hBs k)]; simp [Complex.add_re, Complex.mul_re]
  set Ys : ℕ → Matrix d d ℂ := fun k => Bs k * S with hYsdef
  have hYn : ∀ k, ∑ i, ∑ j, ‖Ys k i j‖ ^ 2 ≤ L := by
    intro k
    rw [← re_trace_conj_mul_self]
    have e : (Ys k)ᴴ * Ys k = S * (Bs k * Bs k * S) := by
      simp only [hYsdef, conjTranspose_mul, hS.1.eq, (hBh k).eq, Matrix.mul_assoc]
    have e2 : (S * (Bs k * Bs k * S)).trace = (Bs k * σ * Bs k).trace := by
      rw [Matrix.trace_mul_comm, ← hSS]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S S (Bs k), Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [e, e2]
    have h1 := htr k
    have h2 := re_trace_BσB_nonneg hσ (hBh k)
    have h3 : 0 ≤ (Bs k * Bs k).trace.re := by rw [re_trace_BB (hBh k)]; positivity
    have h4 := hbound (τs k) (hτs k) (Bs k) (hBs k)
    nlinarith [hτs k]
  -- the defect of `Y_k`
  set F : Matrix d d ℂ → Matrix d d ℂ := fun Y => (1 / 2 : ℂ) • (Y * S + (Y * S)ᴴ) with hFdef
  have hdef : ∀ k, F (Ys k) = R - (τs k : ℂ) • Bs k := by
    intro k
    have h1 : Ys k * S = Bs k * σ := by simp only [hYsdef, Matrix.mul_assoc, hSS]
    have h2 : (Bs k * σ)ᴴ = σ * Bs k := by
      rw [conjTranspose_mul, hσ.1.eq, (hBh k).eq]
    have hR' := hBs k
    unfold buresJ at hR'
    simp only [hFdef, h1, h2]
    rw [← hR']
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_add]
    module
  -- `τ_k B_k → 0`
  have hent : ∀ k i j, ‖((τs k : ℂ) • Bs k) i j‖ ≤ Real.sqrt (τs k * L) := by
    intro k i j
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hτs k)]
    apply Real.le_sqrt_of_sq_le
    have h1 : ‖Bs k i j‖ ^ 2 ≤ (Bs k * Bs k).trace.re := by
      rw [re_trace_BB (hBh k)]
      have h2 : ‖Bs k i j‖ ^ 2 ≤ ∑ j', ‖Bs k i j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun j' => ‖Bs k i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      have h1' : ∑ j', ‖Bs k i j'‖ ^ 2 ≤ ∑ i', ∑ j', ‖Bs k i' j'‖ ^ 2 :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖Bs k i' j'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
      exact h2.trans h1'
    have h3 : τs k * (Bs k * Bs k).trace.re ≤ L := by
      have := htr k
      have h4 := re_trace_BσB_nonneg hσ (hBh k)
      have h5 := hbound (τs k) (hτs k) (Bs k) (hBs k)
      linarith
    have h6 := hτs k
    calc (τs k * ‖Bs k i j‖) ^ 2 = τs k * (τs k * ‖Bs k i j‖ ^ 2) := by ring
      _ ≤ τs k * (τs k * (Bs k * Bs k).trace.re) := by gcongr
      _ ≤ τs k * L := by gcongr
  have hτlim : Filter.Tendsto τs Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : Filter.Tendsto (fun k => Real.sqrt (τs k * L)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k => τs k * L) Filter.atTop (nhds 0) := by
      simpa using hτlim.mul_const L
    have := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at this
    exact this
  have hτB : Filter.Tendsto (fun k => (τs k : ℂ) • Bs k) Filter.atTop (nhds 0) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    exact squeeze_zero_norm (fun k => hent k i j) hsq
  -- compactness (in the product space `d → d → ℂ`)
  set K : Set (d → d → ℂ) := (Set.univ.pi fun _ : d => Set.univ.pi fun _ : d =>
      Metric.closedBall (0 : ℂ) (Real.sqrt L)) with hKdef
  have hK : IsCompact K :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall _ _))
  have hYK : ∀ k, (Matrix.of.symm (Ys k) : d → d → ℂ) ∈ K := by
    intro k
    rw [hKdef, Set.mem_univ_pi]
    intro i
    rw [Set.mem_univ_pi]
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    show ‖Ys k i j‖ ≤ Real.sqrt L
    apply Real.le_sqrt_of_sq_le
    have h2 : ‖Ys k i j‖ ^ 2 ≤ ∑ j', ‖Ys k i j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' => ‖Ys k i j'‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    have h1' : ∑ j', ‖Ys k i j'‖ ^ 2 ≤ ∑ i', ∑ j', ‖Ys k i' j'‖ ^ 2 :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖Ys k i' j'‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
    exact (h2.trans h1').trans (hYn k)
  obtain ⟨Y0', -, φ, hφ, hlim'⟩ := hK.tendsto_subseq (x := fun k => Matrix.of.symm (Ys k)) hYK
  set Y0 : Matrix d d ℂ := Matrix.of Y0' with hY0
  have hlim : Filter.Tendsto (fun m => Ys (φ m)) Filter.atTop (nhds Y0) := hlim'
  -- feasibility of the limit
  have hFc : Continuous F := by
    have hc1 : Continuous (fun Y : Matrix d d ℂ => Y * S) :=
      continuous_id.matrix_mul continuous_const
    have hc2 : Continuous (fun Y : Matrix d d ℂ => (Y * S)ᴴ) := hc1.matrix_conjTranspose
    exact (hc1.add hc2).const_smul (1 / 2 : ℂ)
  have h1 : Filter.Tendsto (fun m => F (Ys (φ m))) Filter.atTop (nhds (F Y0)) :=
    (hFc.tendsto Y0).comp hlim
  have h2 : Filter.Tendsto (fun m => F (Ys (φ m))) Filter.atTop (nhds R) := by
    simp_rw [hdef]
    have := (tendsto_const_nhds (x := R)).sub (hτB.comp hφ.tendsto_atTop)
    simpa using this
  have hfeas : R = F Y0 := tendsto_nhds_unique h2 h1
  -- the norm of the limit
  have hgc : Continuous (fun Y : Matrix d d ℂ => ∑ i, ∑ j, ‖Y i j‖ ^ 2) := by
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => ?_))
    exact (((continuous_apply j).comp (continuous_apply i)).norm).pow 2
  have hg : ∑ i, ∑ j, ‖Y0 i j‖ ^ 2 ≤ L :=
    le_of_tendsto' ((hgc.tendsto Y0).comp hlim) (fun m => hYn (φ m))
  calc (⨅ (Y : Matrix d d ℂ) (_ : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)),
        ENNReal.ofReal (WildeQIT.hsNorm Y ^ 2))
      ≤ ENNReal.ofReal (WildeQIT.hsNorm Y0 ^ 2) := iInf₂_le Y0 hfeas
    _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (by rw [hsNorm_sq]; exact hg)
    _ = buresSq σ R := ENNReal.ofReal_toReal htop

end LQ4

/-- **Lemma 4** (arXiv:2609.38306v1, p. 17). For any Hermitian `R` and positive semidefinite `σ`
(possibly singular) on a finite-dimensional space, the Bures seminorm has the variational form
`‖R‖_σ = inf{‖Y‖₂ : R = Re(Y √σ)}`, `Re(W) = ½(W + W†)` (A12); stated for squares in `ℝ≥0∞`:
`‖R‖²_σ = inf{‖Y‖₂² : R = ½(Y√σ + (Y√σ)†)}` (both sides `+∞` when no such `Y` exists). -/
theorem solution {d : Type} [Fintype d] [DecidableEq d] (R σ : Matrix d d ℂ)
    (hR : R.IsHermitian) (hσ : σ.PosSemidef) :
    buresSq σ R =
      ⨅ (Y : Matrix d d ℂ) (_ : R = (1 / 2 : ℂ) • (Y * CFC.sqrt σ + (Y * CFC.sqrt σ)ᴴ)),
        ENNReal.ofReal (WildeQIT.hsNorm Y ^ 2) :=
  le_antisymm (LQ4.le_dir hR hσ) (LQ4.ge_dir hR hσ)
