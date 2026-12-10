-- Prove2me | solution 1 for EisertEntQIT.SchmidtMeasure.corollary_2_25
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T16:32:50.818651+00:00
-- url     : https://prove2.me/submissions/8f75ae9c-848c-487d-95bf-9326fd795f5f

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_05.hex_f2.Def_EisertEntQIT_SchmidtMeasure_BestSepApprox

open Matrix
open scoped ComplexOrder MatrixOrder

namespace EisertEntQIT.SchmidtMeasure

variable {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

omit [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] in
theorem normSq_smul_apply (c : ℂ) (ψ : Vec ι) (x : Config ι) :
    Complex.normSq ((c • ψ) x) = Complex.normSq c * Complex.normSq (ψ x) := by
  simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]

theorem normSq_real_inv_sqrt_mul {r : ℝ} (hr : 0 < r) :
    Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * r = 1 := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt hr.le]
  simp [hr.ne']

theorem isUnitVec_scaled {r : ℝ} (hr : 0 < r) (ψ : Vec ι)
    (hψ : ∑ x, Complex.normSq (ψ x) = r) :
    IsUnitVec (((Real.sqrt r)⁻¹ : ℂ) • ψ) := by
  unfold IsUnitVec
  calc ∑ x, Complex.normSq ((((Real.sqrt r)⁻¹ : ℂ) • ψ) x)
      = ∑ x, Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * Complex.normSq (ψ x) := by
        congr 1; ext x; exact normSq_smul_apply _ _ _
    _ = Complex.normSq (((Real.sqrt r)⁻¹ : ℂ)) * r := by rw [← Finset.mul_sum, hψ]
    _ = 1 := normSq_real_inv_sqrt_mul hr

theorem scaled_proj {r : ℝ} (hr : 0 < r) (ψ : Vec ι) :
    (r⁻¹ : ℂ) • proj ψ = proj (((Real.sqrt r)⁻¹ : ℂ) • ψ) := by
  have hrr : (r : ℂ)⁻¹ = ((Real.sqrt r)⁻¹ : ℂ) * ((Real.sqrt r)⁻¹ : ℂ) := by
    have h : (r : ℂ) = ((Real.sqrt r : ℂ)) * ((Real.sqrt r : ℂ)) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    rw [h, mul_inv]
  rw [hrr]
  ext x y
  simp [proj, vecMulVec, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, mul_assoc, mul_comm, mul_left_comm]

theorem schmidtMeasurePure_nonneg (ψ : Vec ι) : 0 ≤ schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  by_cases h0 : tensorRank ψ = 0
  · rw [h0]; simp [Real.logb_zero]
  · have h1 : 1 ≤ tensorRank ψ := by omega
    have : (1 : ℝ) ≤ (tensorRank ψ : ℝ) := by exact_mod_cast h1
    exact Real.logb_nonneg (by norm_num) this

theorem tensorRank_zero_of_product (ψ : Vec ι) (hψ : IsProductVec ψ) (hψ0 : ψ ≠ 0) :
    tensorRank ψ = 1 := by
  obtain ⟨φ, rfl⟩ := hψ
  have hmem1 : HasProductDecomp (productVec φ) 1 := by
    refine ⟨fun _ => 1, fun _ => φ, ?_⟩
    simp [productVec]
  have hle1 : tensorRank (productVec φ) ≤ 1 := Nat.sInf_le hmem1
  have hne : (1 : ℕ) ≤ tensorRank (productVec φ) := by
    by_contra h
    push Not at h
    have h0 : tensorRank (productVec φ) = 0 := by omega
    have hmem : HasProductDecomp (productVec φ) 0 := by
      have hmem' := Nat.sInf_mem (s := {R : ℕ | HasProductDecomp (productVec φ) R}) ⟨1, hmem1⟩
      unfold tensorRank at h0
      rw [h0] at hmem'; exact hmem'
    obtain ⟨α, φ', hφ'⟩ := hmem
    simp at hφ'
    apply hψ0; rw [hφ']
  omega

theorem vec_ne_zero_of_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) : ψ ≠ 0 := by
  intro h
  unfold IsUnitVec at hψ
  rw [h] at hψ
  simp at hψ

theorem productVec_ne_zero_of_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) (hprod : IsProductVec ψ) :
    True := trivial

theorem schmidtMeasurePure_of_product (ψ : Vec ι) (hψ : IsUnitVec ψ) (hprod : IsProductVec ψ) :
    schmidtMeasurePure ψ = 0 := by
  unfold schmidtMeasurePure
  rw [tensorRank_zero_of_product ψ hprod (vec_ne_zero_of_unit ψ hψ)]
  simp

def valueSet (σ : Op ι) : Set ℝ :=
  {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι),
    IsPureDecomp σ p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)}

theorem schmidtMeasure_eq_sInf (σ : Op ι) : schmidtMeasure σ = sInf (valueSet σ) := rfl

theorem valueSet_nonneg (σ : Op ι) : ∀ e ∈ valueSet σ, 0 ≤ e := by
  rintro e ⟨m, p, φ, ⟨hp0, -, -, -⟩, rfl⟩
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hp0 j) (schmidtMeasurePure_nonneg _)

theorem valueSet_bddBelow (σ : Op ι) : BddBelow (valueSet σ) :=
  ⟨0, fun e he => valueSet_nonneg σ e he⟩

theorem basisVec_unit (x0 : Config ι) : IsUnitVec (fun x => if x = x0 then (1:ℂ) else 0) := by
  unfold IsUnitVec
  simp [Finset.sum_eq_single x0]

theorem exists_pureDecomp_of_density (σ : Op ι) (hσ : IsDensity σ) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ := by
  classical
  obtain ⟨hpsd, htr⟩ := hσ
  set B := CFC.sqrt σ with hBdef
  have hBself : IsSelfAdjoint B := (CFC.sqrt_nonneg σ).isSelfAdjoint
  have hBsq : B * B = σ := CFC.sqrt_mul_sqrt_self σ hpsd.nonneg
  have hBherm : Bᴴ = B := by
    have h := hBself.star_eq
    rw [star_eq_conjTranspose] at h
    exact h
  have hBapply : ∀ x y : Config ι, B y x = starRingEnd ℂ (B x y) := by
    intro x y
    have h := congrFun (congrFun hBherm x) y
    simp only [conjTranspose_apply] at h
    have h2 : starRingEnd ℂ (B y x) = B x y := h
    have h3 := congrArg (starRingEnd ℂ) h2
    simp at h3
    exact h3
  have hne : Nonempty (Config ι) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : σ.trace = 0 := by
      simp [Matrix.trace]
    rw [h0] at htr
    exact one_ne_zero htr.symm
  obtain ⟨x0⟩ := hne
  let e := Fintype.equivFin (Config ι)
  let m := Fintype.card (Config ι)
  let r : Fin m → ℝ := fun j => ∑ x, Complex.normSq (B x (e.symm j))
  let col : Fin m → Vec ι := fun j => fun x => B x (e.symm j)
  let φ : Fin m → Vec ι := fun j => if r j = 0 then (fun x => if x = x0 then (1:ℂ) else 0)
    else ((Real.sqrt (r j))⁻¹ : ℂ) • col j
  have hr_nonneg : ∀ j, 0 ≤ r j := fun j => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hsum_r : ∑ j, r j = 1 := by
    have htraceC : ((∑ y, ∑ x, Complex.normSq (B x y) : ℝ) : ℂ) = 1 := by
      have h1 : (σ.trace : ℂ) = 1 := by rw [htr]
      rw [← hBsq] at h1
      have hdiag : ∀ x, ((B * B) x x) = ((∑ y, Complex.normSq (B x y) : ℝ) : ℂ) := by
        intro x
        simp only [Matrix.mul_apply]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hBapply x y, Complex.normSq_eq_conj_mul_self]
        ring
      have h2 : (B * B).trace = ((∑ x, ∑ y, Complex.normSq (B x y) : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hdiag x, Complex.ofReal_sum]
      rw [h2] at h1
      rw [Finset.sum_comm] at h1
      exact h1
    have h2 : ∑ j, r j = ∑ y, ∑ x, Complex.normSq (B x y) := by
      simp only [r]
      rw [Equiv.sum_comp e.symm (fun y => ∑ x, Complex.normSq (B x y))]
    rw [h2]
    exact_mod_cast htraceC
  refine ⟨m, r, φ, ?_, ?_, ?_, ?_⟩
  · intro j; exact hr_nonneg j
  · exact hsum_r
  · intro j
    by_cases hj : r j = 0
    · simp only [φ, hj, if_true]
      exact basisVec_unit x0
    · have hjpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hj)
      simp only [φ, hj, if_false]
      exact isUnitVec_scaled hjpos (col j) rfl
  · -- matrix equality
    have hterm : ∀ j, ((r j : ℂ) • proj (φ j)) = proj (col j) := by
      intro j
      by_cases hj : r j = 0
      · have hcol0 : col j = 0 := by
          funext x
          have hx : Complex.normSq (B x (e.symm j)) = 0 := by
            have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (B x (e.symm j)))).mp hj x (Finset.mem_univ x)
            exact h
          have : B x (e.symm j) = 0 := Complex.normSq_eq_zero.mp hx
          simp [col, this]
        simp [hj, hcol0, proj, vecMulVec]
        ext a b; simp
      · have hjpos : 0 < r j := lt_of_le_of_ne (hr_nonneg j) (Ne.symm hj)
        have hφj : φ j = ((Real.sqrt (r j))⁻¹ : ℂ) • col j := by simp [φ, hj]
        rw [hφj, ← scaled_proj hjpos (col j), smul_smul]
        have hc : ((r j : ℂ)) * ((r j : ℂ))⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hj)
        rw [hc, one_smul]
    have hsum_eq : σ = ∑ j, proj (col j) := by
      ext x x'
      have hσentry : σ x x' = ∑ y, B x y * starRingEnd ℂ (B x' y) := by
        have h := congrFun (congrFun hBsq x) x'
        simp only [Matrix.mul_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hBapply x' y]
      rw [hσentry, Matrix.sum_apply]
      have hreindex : (∑ y, B x y * starRingEnd ℂ (B x' y)) = ∑ j, proj (col j) x x' := by
        have hcomp := Equiv.sum_comp e.symm (fun y => B x y * starRingEnd ℂ (B x' y))
        rw [← hcomp]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [proj, vecMulVec, Matrix.of_apply, Pi.star_apply, col]
        rw [starRingEnd_apply]
      exact hreindex
    rw [hsum_eq]
    exact Finset.sum_congr rfl fun j _ => (hterm j).symm

theorem trace_proj_unit (ψ : Vec ι) (hψ : IsUnitVec ψ) : (proj ψ).trace = 1 := by
  unfold proj
  rw [trace_vecMulVec]
  unfold IsUnitVec at hψ
  have h : ((∑ x, Complex.normSq (ψ x) : ℝ) : ℂ) = 1 := by exact_mod_cast hψ
  rw [Complex.ofReal_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [dotProduct, Pi.star_apply]
  show ψ x * star (ψ x) = _
  rw [show star (ψ x) = starRingEnd ℂ (ψ x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]

theorem isDensity_proj (ψ : Vec ι) (hψ : IsUnitVec ψ) : IsDensity (proj ψ) := by
  refine ⟨?_, trace_proj_unit ψ hψ⟩
  unfold proj
  exact posSemidef_vecMulVec_self_star ψ

theorem schmidtMeasure_nonneg_of_density (σ : Op ι) (hσ : IsDensity σ) :
    0 ≤ schmidtMeasure σ := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  have hmem : (∑ j, p j * schmidtMeasurePure (φ j)) ∈ valueSet σ := ⟨m, p, φ, hdec, rfl⟩
  have hne : (valueSet σ).Nonempty := ⟨_, hmem⟩
  unfold schmidtMeasure
  apply le_csInf hne
  intro e he
  exact valueSet_nonneg σ e he

theorem isDensity_of_pureDecomp (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) : IsDensity σ := by
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  refine ⟨?_, ?_⟩
  · rw [hσeq]
    exact posSemidef_sum Finset.univ (fun j _ => by
      have h1 : ((p j : ℂ) • proj (φ j)).PosSemidef := by
        have hpsd : (proj (φ j)).PosSemidef := by
          unfold proj; exact posSemidef_vecMulVec_self_star _
        have := hpsd.smul (a := ((p j : ℝ) : ℂ)) (by
          rw [Complex.le_def]; simp [hp0 j]) 
        simpa using this
      exact h1)
  · rw [hσeq, trace_sum]
    simp only [trace_smul, smul_eq_mul]
    have ht : ∀ j, (proj (φ j)).trace = 1 := fun j => trace_proj_unit (φ j) (hunit j)
    simp [ht, ← Complex.ofReal_sum, hpsum]

theorem schmidtMeasure_of_fullySeparable (σ : Op ι) (hσ : IsFullySeparable σ) :
    schmidtMeasure σ = 0 := by
  obtain ⟨m, p, φ, hdec, hprod⟩ := hσ
  have hval : (∑ j, p j * schmidtMeasurePure (φ j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [schmidtMeasurePure_of_product (φ j) (hdec.2.2.1 j) (hprod j), mul_zero]
  have hmem : (0:ℝ) ∈ valueSet σ := ⟨m, p, φ, hdec, hval.symm⟩
  have hle : schmidtMeasure σ ≤ 0 := by
    unfold schmidtMeasure
    exact csInf_le (valueSet_bddBelow σ) hmem
  have hnn : 0 ≤ schmidtMeasure σ :=
    schmidtMeasure_nonneg_of_density σ (isDensity_of_pureDecomp σ p φ hdec)
  exact le_antisymm hle hnn


theorem valueSet_nonempty_of_density (σ : Op ι) (hσ : IsDensity σ) : (valueSet σ).Nonempty := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  exact ⟨∑ j, p j * schmidtMeasurePure (φ j), m, p, φ, hdec, rfl⟩

theorem exists_near_optimal (σ : Op ι) (hσ : IsDensity σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp σ p φ ∧
      (∑ j, p j * schmidtMeasurePure (φ j)) < schmidtMeasure σ + ε := by
  have hne := valueSet_nonempty_of_density σ hσ
  have hlt : sInf (valueSet σ) < schmidtMeasure σ + ε := by
    have : schmidtMeasure σ = sInf (valueSet σ) := rfl
    rw [← this]; linarith
  obtain ⟨e, he, hlt_e⟩ := exists_lt_of_csInf_lt hne hlt
  obtain ⟨m, p, φ, hdec, rfl⟩ := he
  exact ⟨m, p, φ, hdec, hlt_e⟩

theorem schmidtMeasure_le_of_decomp (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) :
    schmidtMeasure σ ≤ ∑ j, p j * schmidtMeasurePure (φ j) := by
  unfold schmidtMeasure
  exact csInf_le (valueSet_bddBelow σ) ⟨m, p, φ, hdec, rfl⟩

theorem schmidtMeasure_convex {n : ℕ} (p : Fin n → ℝ) (σ : Fin n → Op ι)
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hσdens : ∀ i, IsDensity (σ i)) :
    schmidtMeasure (∑ i, ((p i : ℂ)) • σ i) ≤ ∑ i, p i * schmidtMeasure (σ i) := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  have hex : ∀ i, ∃ (m : ℕ) (p' : Fin m → ℝ) (φ : Fin m → Vec ι), IsPureDecomp (σ i) p' φ ∧
      (∑ j, p' j * schmidtMeasurePure (φ j)) < schmidtMeasure (σ i) + ε := fun i =>
    exists_near_optimal (σ i) (hσdens i) hε
  choose mm pp φφ hdec hnear using hex
  let M := ∑ i, mm i
  let e := finSigmaFinEquiv (n := mm)
  let P : Fin M → ℝ := fun a => p (e.symm a).1 * pp (e.symm a).1 (e.symm a).2
  let Φ : Fin M → Vec ι := fun a => φφ (e.symm a).1 (e.symm a).2
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hp0 _) ((hdec _).1 _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : ∑ a, P a = ∑ a : Sigma (fun i : Fin n => Fin (mm i)), p a.1 * pp a.1 a.2 := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => p a.1 * pp a.1 a.2)
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => p i * pp i j)]
    calc (∑ i, ∑ j, p i * pp i j) = ∑ i, p i * (∑ j, pp i j) := by
          congr 1; ext i; rw [Finset.mul_sum]
      _ = ∑ i, p i * 1 := by congr 1; ext i; rw [(hdec i).2.1]
      _ = 1 := by simpa using hpsum
  have hΦunit : ∀ a, IsUnitVec (Φ a) := fun a => (hdec _).2.2.1 _
  have hdecomp : IsPureDecomp (∑ i, ((p i : ℂ)) • σ i) P Φ := by
    refine ⟨hP0, hPsum, hΦunit, ?_⟩
    have hσeq : ∀ i, σ i = ∑ j, ((pp i j : ℂ)) • proj (φφ i j) := fun i => (hdec i).2.2.2
    -- LHS expand
    have hexpand : (∑ i, ((p i : ℂ)) • σ i) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσeq i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast; ring
    have hRHS : (∑ a, ((P a : ℂ)) • proj (Φ a)) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      have h1 : (∑ a, ((P a : ℂ)) • proj (Φ a)) =
          ∑ a : Sigma (fun i : Fin n => Fin (mm i)), ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2) := by
        have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2))
        exact h
      rw [h1, Fintype.sum_sigma' (fun i j => ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j))]
    rw [hexpand, hRHS]
  have hle := schmidtMeasure_le_of_decomp _ P Φ hdecomp
  have hval : (∑ a, P a * schmidtMeasurePure (Φ a)) =
      ∑ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)) := by
    have h1 : (∑ a, P a * schmidtMeasurePure (Φ a)) =
        ∑ a : Sigma (fun i : Fin n => Fin (mm i)), (p a.1 * pp a.1 a.2) * schmidtMeasurePure (φφ a.1 a.2) := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => (p a.1 * pp a.1 a.2) * schmidtMeasurePure (φφ a.1 a.2))
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => (p i * pp i j) * schmidtMeasurePure (φφ i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hval] at hle
  refine hle.trans ?_
  have hbound : ∀ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)) ≤
      p i * schmidtMeasure (σ i) + p i * ε := by
    intro i
    have := mul_le_mul_of_nonneg_left (hnear i).le (hp0 i)
    calc p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j))
        ≤ p i * (schmidtMeasure (σ i) + ε) := this
      _ = p i * schmidtMeasure (σ i) + p i * ε := by ring
  calc (∑ i, p i * (∑ j, pp i j * schmidtMeasurePure (φφ i j)))
      ≤ ∑ i, (p i * schmidtMeasure (σ i) + p i * ε) := Finset.sum_le_sum fun i _ => hbound i
    _ = (∑ i, p i * schmidtMeasure (σ i)) + ε := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]

theorem fiber_sum_local (k : Fin N) (x : Config ι) (g : ι k → ℂ) :
    (∑ i : Config ι, if ∀ l, l ≠ k → x l = i l then g (i k) else 0) = ∑ z : ι k, g z := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ (α := Config ι)) (t := Finset.univ (α := ι k))
    (g := fun i : Config ι => i k) (fun i _ => Finset.mem_univ (i k))]
  refine Finset.sum_congr rfl fun z _ => ?_
  have huniq : Finset.univ.filter (fun i : Config ι => i k = z ∧ ∀ l, l ≠ k → x l = i l) =
      {Function.update x k z} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hik, hi⟩
      funext l
      by_cases hl : l = k
      · subst hl; simp [hik]
      · rw [Function.update_of_ne hl, hi l hl]
    · intro hi
      subst hi
      constructor
      · simp
      · intro l hl; simp [Function.update_of_ne hl]
  rw [← Finset.sum_filter]
  rw [show (Finset.univ.filter (fun i : Config ι => i k = z)).filter (fun i => ∀ l, l ≠ k → x l = i l)
      = Finset.univ.filter (fun i : Config ι => i k = z ∧ ∀ l, l ≠ k → x l = i l) from by ext i; simp]
  rw [huniq]
  simp

theorem localOp_mulVec_productVec (k : Fin N) (A : Matrix (ι k) (ι k) ℂ)
    (φ : (l : Fin N) → ι l → ℂ) :
    localOp k A *ᵥ productVec φ =
      productVec (Function.update φ k (fun y => ∑ z, A y z * φ k z)) := by
  classical
  funext x
  have hrhs : productVec (Function.update φ k (fun y => ∑ z, A y z * φ k z)) x =
      (∑ z, A (x k) z * φ k z) * ∏ l ∈ Finset.univ.erase k, φ l (x l) := by
    unfold productVec
    have h1 : (∏ l, Function.update φ k (fun y => ∑ z, A y z * φ k z) l (x l)) =
        (Function.update φ k (fun y => ∑ z, A y z * φ k z) k (x k)) *
          ∏ l ∈ Finset.univ.erase k, Function.update φ k (fun y => ∑ z, A y z * φ k z) l (x l) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)).symm
    rw [h1]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun l hl => ?_
      rw [Finset.mem_erase] at hl
      simp [Function.update_of_ne hl.1]
  rw [hrhs]
  simp only [mulVec, dotProduct, localOp, productVec]
  have hterm : ∀ i : Config ι,
      (if ∀ l, l ≠ k → x l = i l then A (x k) (i k) else 0) * ∏ l, φ l (i l) =
      (∏ l ∈ Finset.univ.erase k, φ l (x l)) *
        (if ∀ l, l ≠ k → x l = i l then A (x k) (i k) * φ k (i k) else 0) := by
    intro i
    by_cases hi : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi, if_pos hi]
      have h1 := (Finset.mul_prod_erase Finset.univ (fun l => φ l (i l)) (Finset.mem_univ k)).symm
      rw [h1]
      have hprod : (∏ l ∈ Finset.univ.erase k, φ l (i l)) = ∏ l ∈ Finset.univ.erase k, φ l (x l) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [Finset.mem_erase] at hl
        rw [hi l hl.1]
      rw [hprod]; ring
    · rw [if_neg hi, if_neg hi, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, fiber_sum_local k x (fun z => A (x k) z * φ k z)]
  rw [mul_comm]

theorem hasProductDecomp_card (ψ : Vec ι) : HasProductDecomp ψ (Fintype.card (Config ι)) := by
  classical
  let e := Fintype.equivFin (Config ι)
  refine ⟨fun j => ψ (e.symm j), fun j l y => if y = (e.symm j) l then 1 else 0, ?_⟩
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, productVec]
  have hcomp : (∑ j : Fin (Fintype.card (Config ι)), ψ (e.symm j) * ∏ l, (if x l = (e.symm j) l then (1:ℂ) else 0))
      = ∑ y : Config ι, ψ y * ∏ l, (if x l = y l then (1:ℂ) else 0) := by
    exact Equiv.sum_comp e.symm (fun y : Config ι => ψ y * ∏ l, (if x l = y l then (1:ℂ) else 0))
  rw [hcomp]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    have hex : ∃ l, x l ≠ y l := by
      by_contra h
      push Not at h
      exact hyx (funext fun l => (h l).symm)
    obtain ⟨l, hl⟩ := hex
    have hz : (if x l = y l then (1:ℂ) else 0) = 0 := by simp [hl]
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hz, mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem tensorRank_le_of_localOp (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    tensorRank (localOp k A *ᵥ ψ) ≤ tensorRank ψ := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    have h := Nat.sInf_mem hne
    exact h
  obtain ⟨α, φ, hφ⟩ := hmem
  have hmem2 : HasProductDecomp (localOp k A *ᵥ ψ) (tensorRank ψ) := by
    refine ⟨α, fun i => Function.update (φ i) k (fun y => ∑ z, A y z * (φ i) k z), ?_⟩
    conv_lhs => rw [hφ]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, localOp_mulVec_productVec]
  exact Nat.sInf_le hmem2

theorem schmidtMeasurePure_le_of_localOp (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    schmidtMeasurePure (localOp k A *ᵥ ψ) ≤ schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  have hle := tensorRank_le_of_localOp k A ψ
  by_cases hz : tensorRank (localOp k A *ᵥ ψ) = 0
  · rw [hz]
    simp only [Nat.cast_zero, Real.logb_zero]
    by_cases h0 : tensorRank ψ = 0
    · rw [h0]; simp
    · have h1 : (1:ℝ) ≤ (tensorRank ψ : ℝ) := by exact_mod_cast (by omega : 1 ≤ tensorRank ψ)
      exact Real.logb_nonneg (by norm_num) h1
  · have hpos : (0:ℝ) < (tensorRank (localOp k A *ᵥ ψ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ tensorRank (localOp k A *ᵥ ψ))
    exact Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hle)

theorem localOp_add (k : Fin N) (A B : Matrix (ι k) (ι k) ℂ) :
    localOp k (A + B) = localOp k A + localOp k B := by
  classical
  ext x y
  simp only [localOp, Matrix.add_apply]
  split_ifs <;> simp_all

theorem localOp_conjTranspose (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) :
    (localOp k A)ᴴ = localOp k Aᴴ := by
  classical
  ext x y
  simp only [localOp, conjTranspose_apply]
  by_cases h : ∀ l, l ≠ k → y l = x l
  · have h' : ∀ l, l ≠ k → x l = y l := fun l hl => (h l hl).symm
    rw [if_pos h, if_pos h']
  · have h' : ¬ ∀ l, l ≠ k → x l = y l := fun hh => h (fun l hl => (hh l hl).symm)
    simp [h, h']

theorem localOp_one (k : Fin N) : localOp k (1 : Matrix (ι k) (ι k) ℂ) = 1 := by
  classical
  ext x y
  simp only [localOp, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hlk : x k = y k
    · have hne : ¬ ∀ l, l ≠ k → x l = y l := by
        intro hh; apply hxy; funext l
        by_cases hl : l = k
        · subst hl; exact hlk
        · exact hh l hl
      simp [hne, hxy]
    · simp [hlk, hxy]

theorem localOp_mul (k : Fin N) (A B : Matrix (ι k) (ι k) ℂ) :
    localOp k (A * B) = localOp k A * localOp k B := by
  classical
  ext x y
  simp only [localOp, Matrix.mul_apply]
  by_cases hxy : ∀ l, l ≠ k → x l = y l
  · rw [if_pos hxy]
    -- RHS: sum over intermediate configs; fiber over z = (intermediate) k with off-k = x off-k (= y off-k)
    rw [← fiber_sum_local k x (fun z => A (x k) z * B z (y k))]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi1 : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi1]
      have hi2 : ∀ l, l ≠ k → i l = y l := fun l hl => by rw [← hi1 l hl, hxy l hl]
      rw [if_pos hi2, if_pos hi1]
    · simp [hi1]
  · rw [if_neg hxy]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi1 : ∀ l, l ≠ k → x l = i l
    · rw [if_pos hi1]
      have hi2 : ¬ ∀ l, l ≠ k → i l = y l := by
        intro hh; apply hxy; intro l hl; rw [hi1 l hl, hh l hl]
      rw [if_neg hi2, mul_zero]
    · rw [if_neg hi1, zero_mul]

theorem localOp_sum {m : Type*} [Fintype m] (k : Fin N) (A : m → Matrix (ι k) (ι k) ℂ) :
    localOp k (∑ i, A i) = ∑ i, localOp k (A i) := by
  classical
  ext x y
  simp only [localOp, Matrix.mul_apply, Matrix.sum_apply]
  split_ifs with h
  · refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  · simp [h]

theorem proj_localOp_mulVec (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    localOp k A * proj ψ * (localOp k A)ᴴ = proj (localOp k A *ᵥ ψ) := by
  unfold proj
  rw [mul_vecMulVec, vecMulVec_mul, (star_mulVec (localOp k A) ψ).symm]

theorem conjTranspose_localOp_mul (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) :
    (localOp k A)ᴴ * localOp k A = localOp k (Aᴴ * A) := by
  rw [localOp_conjTranspose, ← localOp_mul]

theorem localOp_conjTranspose_mul_self_sum_eq_one (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A) :
    (∑ i, ∑ j, (localOp k (A i j))ᴴ * localOp k (A i j)) = 1 := by
  have h1 : ∀ i j, (localOp k (A i j))ᴴ * localOp k (A i j) = localOp k ((A i j)ᴴ * A i j) :=
    fun i j => conjTranspose_localOp_mul k (A i j)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
  have h2 : (∑ i, ∑ j, localOp k ((A i j)ᴴ * A i j)) = localOp k (∑ i, ∑ j, (A i j)ᴴ * A i j) := by
    rw [localOp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [localOp_sum]
  rw [h2, hA, localOp_one]

theorem trace_localOp_conj_mul_proj (k : Fin N) (A : Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    (localOp k A * proj ψ * (localOp k A)ᴴ).trace.re =
      ∑ x, Complex.normSq ((localOp k A *ᵥ ψ) x) := by
  rw [proj_localOp_mulVec]
  have hC : (proj (localOp k A *ᵥ ψ)).trace =
      ((∑ x, Complex.normSq ((localOp k A *ᵥ ψ) x) : ℝ) : ℂ) := by
    unfold proj
    rw [trace_vecMulVec, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dotProduct, Pi.star_apply]
    show (localOp k A *ᵥ ψ) x * star ((localOp k A *ᵥ ψ) x) = _
    rw [show star ((localOp k A *ᵥ ψ) x) = starRingEnd ℂ ((localOp k A *ᵥ ψ) x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]
  rw [hC, Complex.ofReal_re]

theorem re_sum_complex {ι' : Type*} [Fintype ι'] (f : ι' → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := map_sum Complex.reAddGroupHom f Finset.univ

theorem trace_sum_localOp_proj (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (ψ : Vec ι) :
    (∑ i, ∑ j, localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace.re =
      ∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) := by
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact trace_localOp_conj_mul_proj k (A i j) ψ


theorem sum_normSq_localOp_eq_one (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (ψ : Vec ι) (hψ : IsUnitVec ψ) :
    (∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x)) = 1 := by
  have hcomp := localOp_conjTranspose_mul_self_sum_eq_one k A hA
  have htrC : ∀ i j, ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
      ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
    intro i j
    have hcyc : ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
        (localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace := by
      have h1 : ((localOp k (A i j))ᴴ * localOp k (A i j) * proj ψ).trace =
          (proj ψ * (localOp k (A i j))ᴴ * localOp k (A i j)).trace :=
        trace_mul_cycle _ _ _
      have h2 : (proj ψ * (localOp k (A i j))ᴴ * localOp k (A i j)).trace =
          (localOp k (A i j) * proj ψ * (localOp k (A i j))ᴴ).trace := by
        rw [trace_mul_cycle (proj ψ) ((localOp k (A i j))ᴴ) (localOp k (A i j))]
      rw [h1, h2]
    rw [hcyc]
    have hC : (proj (localOp k (A i j) *ᵥ ψ)).trace =
        ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
      unfold proj
      rw [trace_vecMulVec, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [dotProduct, Pi.star_apply]
      show (localOp k (A i j) *ᵥ ψ) x * star ((localOp k (A i j) *ᵥ ψ) x) = _
      rw [show star ((localOp k (A i j) *ᵥ ψ) x) = starRingEnd ℂ ((localOp k (A i j) *ᵥ ψ) x) from rfl, mul_comm, Complex.normSq_eq_conj_mul_self]
    rw [← proj_localOp_mulVec] at *
    exact hC
  have hsumC : ((∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) = 1 := by
    have h1 : ((∑ i, ∑ j, (localOp k (A i j))ᴴ * localOp k (A i j)) * proj ψ).trace = 1 := by
      rw [hcomp, Matrix.one_mul]
      exact trace_proj_unit ψ hψ
    rw [Finset.sum_mul] at h1
    rw [trace_sum] at h1
    simp_rw [Finset.sum_mul, trace_sum, htrC] at h1
    have hcast : ((∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) =
        ∑ i, ∑ j, ((∑ x, Complex.normSq ((localOp k (A i j) *ᵥ ψ) x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast]
    exact h1
  exact_mod_cast hsumC

theorem outcomeProb_eq (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    outcomeProb k A σ i = ∑ jj, p jj * (∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := by
  unfold outcomeProb
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  rw [hσeq]
  have hterm : ∀ j : Fin J, ∀ jj : Fin m,
      localOp k (A i j) * (((p jj : ℂ)) • proj (φ jj)) * (localOp k (A i j))ᴴ =
        ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ) := by
    intro j jj
    rw [Matrix.mul_smul, smul_mul]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]
  -- goal: (∑ j, ∑ jj, ...) trace .re ; push into sum
  rw [trace_sum, re_sum_complex]
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [trace_sum, re_sum_complex]
  -- per (jj,j): trace(p • ...) .re = p * normSqSum
  have hper : ∀ j : Fin J,
      (localOp k (A i j) * (((p jj : ℂ)) • proj (φ jj)) * (localOp k (A i j))ᴴ).trace.re =
        p jj * (∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := by
    intro j
    rw [hterm j jj, trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre : (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ).trace.re =
        ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) := trace_localOp_conj_mul_proj k (A i j) (φ jj)
    rw [hre]; ring
  rw [Finset.sum_congr rfl (fun j _ => hper j), ← Finset.mul_sum]

theorem outcomeProb_nonneg_of_decomp (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    0 ≤ outcomeProb k A σ i := by
  rw [outcomeProb_eq k A σ p φ hdec i]
  refine Finset.sum_nonneg fun jj _ => mul_nonneg (hdec.1 jj) ?_
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _

theorem postState_eq (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (hdec : IsPureDecomp σ p φ) (i : Fin K) :
    postState k A σ i =
      ((outcomeProb k A σ i : ℂ)⁻¹) • ∑ j, ∑ jj, ((p jj : ℂ)) •
        (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ) := by
  unfold postState
  obtain ⟨hp0, hpsum, hunit, hσeq⟩ := hdec
  rw [hσeq]
  congr 1
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [Matrix.mul_smul, smul_mul]



theorem exists_unitVec (σ : Op ι) (hσ : IsDensity σ) : ∃ ψ : Vec ι, IsUnitVec ψ := by
  classical
  have hne : Nonempty (Config ι) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    obtain ⟨hpsd, htr⟩ := hσ
    have h0 : σ.trace = 0 := by simp [Matrix.trace]
    rw [h0] at htr; exact one_ne_zero htr.symm
  obtain ⟨x0⟩ := hne
  exact ⟨fun x => if x = x0 then 1 else 0, basisVec_unit x0⟩


theorem tensorRank_smul (c : ℂ) (hc : c ≠ 0) (ψ : Vec ι) :
    tensorRank (c • ψ) = tensorRank ψ := by
  classical
  have hmem : HasProductDecomp ψ (tensorRank ψ) := by
    have hne : ({R : ℕ | HasProductDecomp ψ R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card ψ⟩
    exact Nat.sInf_mem hne
  have hmem2 : HasProductDecomp (c • ψ) (tensorRank ψ) := by
    obtain ⟨α, φ, hφ⟩ := hmem
    refine ⟨fun i => c * α i, φ, ?_⟩
    conv_lhs => rw [hφ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hmem3 : HasProductDecomp ψ (tensorRank (c • ψ)) := by
    have hne : ({R : ℕ | HasProductDecomp (c • ψ) R}).Nonempty := ⟨Fintype.card (Config ι), hasProductDecomp_card (c • ψ)⟩
    have h := Nat.sInf_mem hne
    obtain ⟨α, φ, hφ⟩ := h
    refine ⟨fun i => c⁻¹ * α i, φ, ?_⟩
    have hψeq : ψ = c⁻¹ • (c • ψ) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    conv_lhs => rw [hψeq, hφ]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  exact le_antisymm (Nat.sInf_le hmem2) (Nat.sInf_le hmem3)

theorem schmidtMeasurePure_smul (c : ℂ) (hc : c ≠ 0) (ψ : Vec ι) :
    schmidtMeasurePure (c • ψ) = schmidtMeasurePure ψ := by
  unfold schmidtMeasurePure
  rw [tensorRank_smul c hc ψ]

theorem schmidtMeasure_measurement_of_decomp (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (σ : Op ι) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι) (hdec : IsPureDecomp σ p φ) :
    (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i)) ≤
      ∑ jj, p jj * schmidtMeasurePure (φ jj) := by
  classical
  -- notation r i j jj and s i jj
  set r : Fin K → Fin J → Fin m → ℝ := fun i j jj =>
    ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) with hrdef
  set s : Fin K → Fin m → ℝ := fun i jj => ∑ j, r i j jj with hsdef
  have hr0 : ∀ i j jj, 0 ≤ r i j jj := fun i j jj =>
    Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  have hs0 : ∀ i jj, 0 ≤ s i jj := fun i jj => Finset.sum_nonneg fun j _ => hr0 i j jj
  have hcomp_jj : ∀ jj, (∑ i, s i jj) = 1 := by
    intro jj
    have h := sum_normSq_localOp_eq_one k A hA (φ jj) (hdec.2.2.1 jj)
    -- h : ∑ i, ∑ j, ∑ x, normSq = 1 ; s i jj = ∑ j, r i j jj = ∑ j, ∑ x ...
    calc (∑ i, s i jj) = ∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) := rfl
      _ = 1 := h
  have hp_i : ∀ i, outcomeProb k A σ i = ∑ jj, p jj * s i jj := by
    intro i
    rw [outcomeProb_eq k A σ p φ hdec i]
  have hp_nonneg_i : ∀ i, 0 ≤ outcomeProb k A σ i := fun i =>
    outcomeProb_nonneg_of_decomp k A σ p φ hdec i
  -- per i bound
  have hper : ∀ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i) ≤
      ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := by
    intro i
    by_cases hpi : outcomeProb k A σ i = 0
    · rw [hpi, zero_mul]
      refine Finset.sum_nonneg fun jj _ => ?_
      exact mul_nonneg (mul_nonneg (hdec.1 jj) (hs0 i jj)) (schmidtMeasurePure_nonneg _)
    · -- build pure decomp of postState with index Sigma (Fin J × Fin m) encoded Fin
      have hpi_pos : outcomeProb k A σ i ≠ 0 := hpi
      -- postState expression via postState_eq
      have hpost := postState_eq k A σ p φ hdec i
      -- weights on Sigma type
      let idx := Sigma (fun j : Fin J => Fin m)
      -- encode: use Fin (J*m) via equiv? Use finProdFinEquiv : Fin J × Fin m ≃ Fin (J*m)
      let e2 := finProdFinEquiv (m := J) (n := m)
      let M2 := J * m
      let P2 : Fin M2 → ℝ := fun a =>
        let jj := (e2.symm a).2
        let j := (e2.symm a).1
        (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)
      obtain ⟨ψ0, hψ0⟩ := exists_unitVec σ (isDensity_of_pureDecomp σ p φ hdec)
      let Φ2 : Fin M2 → Vec ι := fun a =>
        let jj := (e2.symm a).2
        let j := (e2.symm a).1
        if r i j jj = 0 then ψ0
        else ((Real.sqrt (r i j jj))⁻¹ : ℂ) • (localOp k (A i j) *ᵥ φ jj)
      -- P2 weights sum to 1
      have hP2_nonneg : ∀ a, 0 ≤ P2 a := by
        intro a
        simp only [P2]
        exact mul_nonneg (inv_nonneg.mpr (hp_nonneg_i i)) (mul_nonneg (hdec.1 _) (hr0 i _ _))
      have hP2_sum : ∑ a, P2 a = 1 := by
        have h1 : (∑ a, P2 a) = ∑ a : Fin J × Fin m,
            (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) := by
          exact Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2))
        rw [h1, Fintype.sum_prod_type]
        -- ∑ j, ∑ jj, pi⁻¹ * (p jj * r i j jj) = pi⁻¹ * ∑ jj p jj * s i jj = pi⁻¹ * pi = 1
        have h2 : (∑ j, ∑ jj, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)) =
            (outcomeProb k A σ i)⁻¹ * (∑ jj, p jj * s i jj) := by
          have step1 : (∑ j, ∑ jj, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj)) =
              ∑ jj, ∑ j, (outcomeProb k A σ i)⁻¹ * (p jj * r i j jj) :=
            Finset.sum_comm
          rw [step1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun jj _ => ?_
          have hsjj : s i jj = ∑ j, r i j jj := rfl
          rw [hsjj, Finset.mul_sum, Finset.mul_sum]
        rw [h2, ← hp_i i, inv_mul_cancel₀ hpi_pos]
      have hΦ2_unit : ∀ a, IsUnitVec (Φ2 a) := by
        intro a
        by_cases ha : r i (e2.symm a).1 (e2.symm a).2 = 0
        · simp only [Φ2, ha, if_true]; exact hψ0
        · have hpos : 0 < r i (e2.symm a).1 (e2.symm a).2 :=
            lt_of_le_of_ne (hr0 i _ _) (Ne.symm ha)
          simp only [Φ2, ha, if_false]
          exact isUnitVec_scaled hpos _ rfl
      have hterm2 : ∀ a, ((P2 a : ℂ)) • proj (Φ2 a) =
          ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
            proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
        intro a
        by_cases ha : r i (e2.symm a).1 (e2.symm a).2 = 0
        · have hr0' : r i (e2.symm a).1 (e2.symm a).2 = 0 := ha
          have hP20 : P2 a = 0 := by simp [P2, hr0']
          have hloc0 : localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2 = 0 := by
            funext x
            have hx : Complex.normSq ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x) = 0 := by
              have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x))).mp hr0' x (Finset.mem_univ x)
              exact h
            have : (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x = 0 := Complex.normSq_eq_zero.mp hx
            simpa using this
          simp [hP20, hloc0, proj, vecMulVec]
          ext a b; simp
        · have hpos : 0 < r i (e2.symm a).1 (e2.symm a).2 :=
            lt_of_le_of_ne (hr0 i _ _) (Ne.symm ha)
          have hΦ : Φ2 a = ((Real.sqrt (r i (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) •
              (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) := by simp [Φ2, ha]
          rw [hΦ]
          have hsc := scaled_proj hpos (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)
          -- P2 a = pi⁻¹ * (p * r); cast: ((P2 a:ℝ):ℂ) = pi⁻¹ * (p:ℂ) * (r:ℂ)
          have hcast : ((P2 a : ℝ) : ℂ) = ((outcomeProb k A σ i : ℂ)⁻¹) * ((p (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℝ) : ℂ) := by
            simp [P2]
            push_cast
            ring
          rw [hcast, ← scaled_proj hpos (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)]
          rw [smul_smul, smul_smul]
          have hrC : ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) ≠ 0 := by exact_mod_cast ha
          have hcoeff : ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
              ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ =
              ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by
            have hrr : ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ = 1 :=
              mul_inv_cancel₀ hrC
            calc ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
                ((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹
                = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
                    (((r i (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r i (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹) := by ring
              _ = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) * 1 := by rw [hrr]
              _ = ((outcomeProb k A σ i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by ring
          -- goal coeff form may differ in grouping; convert via smul_smul normal form both sides already combined?
          rw [hcoeff]
      have hpost_decomp : IsPureDecomp (postState k A σ i) P2 Φ2 := by
        refine ⟨hP2_nonneg, hP2_sum, hΦ2_unit, ?_⟩
        rw [hpost]
        rw [Finset.sum_congr rfl (fun a _ => hterm2 a)]
        have hL : ∀ j jj, localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ =
            proj (localOp k (A i j) *ᵥ φ jj) := fun j jj => proj_localOp_mulVec k (A i j) (φ jj)
        have hLsum : (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ)) =
            ∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun jj _ => by rw [hL j jj]
        have hcomp2 : (∑ a, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
            proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2))) =
            ∑ a : Fin J × Fin m, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p a.2 : ℂ)) •
            proj (localOp k (A i a.1) *ᵥ φ a.2)) :=
          Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => ((outcomeProb k A σ i : ℂ)⁻¹) • (((p a.2 : ℂ)) • proj (localOp k (A i a.1) *ᵥ φ a.2)))
        calc ((outcomeProb k A σ i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ))
            = ((outcomeProb k A σ i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj)) := by rw [hLsum]
          _ = ∑ a, ((outcomeProb k A σ i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
                proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
              rw [hcomp2, Fintype.sum_prod_type]
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.smul_sum]
      have hle2 := schmidtMeasure_le_of_decomp (postState k A σ i) P2 Φ2 hpost_decomp
      have hval2 : outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) ≤
          ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := by
        have hsumval : (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) =
            ∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)) := by
          have h := Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)))
          simpa [P2, Φ2] using h
        have hterm_le : ∀ a : Fin J × Fin m,
            (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) *
              schmidtMeasurePure (if r i a.1 a.2 = 0 then ψ0 else ((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2))
            ≤ (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2) := by
          intro a
          by_cases har : r i a.1 a.2 = 0
          · simp [har]
          · rw [if_neg har]
            have hnonneg_coeff : 0 ≤ (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) :=
              mul_nonneg (inv_nonneg.mpr (hp_nonneg_i i)) (mul_nonneg (hdec.1 _) (hr0 i _ _))
            refine mul_le_mul_of_nonneg_left ?_ hnonneg_coeff
            have hle_loc := schmidtMeasurePure_le_of_localOp k (A i a.1) (φ a.2)
            have heq_scaled : schmidtMeasurePure (((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ) • (localOp k (A i a.1) *ᵥ φ a.2)) =
                schmidtMeasurePure (localOp k (A i a.1) *ᵥ φ a.2) := by
              have hc : (((Real.sqrt (r i a.1 a.2))⁻¹ : ℂ)) ≠ 0 := by
                have hpos : 0 < r i a.1 a.2 := lt_of_le_of_ne (hr0 i _ _) (Ne.symm har)
                have hsqrt : Real.sqrt (r i a.1 a.2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
                simp [hsqrt]
              exact schmidtMeasurePure_smul _ hc _
            rw [heq_scaled]
            exact hle_loc
        have hpos_i : (0:ℝ) ≤ outcomeProb k A σ i := hp_nonneg_i i
        have hmul_le : outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) ≤
            outcomeProb k A σ i * (∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2)) := by
          rw [hsumval]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm_le a) hpos_i
        refine hmul_le.trans ?_
        have hcancel : outcomeProb k A σ i * (∑ a : Fin J × Fin m, (outcomeProb k A σ i)⁻¹ * (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2)) =
            ∑ a : Fin J × Fin m, (p a.2 * r i a.1 a.2) * schmidtMeasurePure (φ a.2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hpiC : outcomeProb k A σ i ≠ 0 := hpi_pos
          field_simp
        rw [hcancel, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun jj _ => ?_
        have hsjj : s i jj = ∑ j, r i j jj := rfl
        have h1 : (∑ j, (p jj * r i j jj) * schmidtMeasurePure (φ jj)) =
            p jj * s i jj * schmidtMeasurePure (φ jj) := by
          rw [hsjj, Finset.mul_sum, Finset.sum_mul]
        rw [h1]
      calc outcomeProb k A σ i * schmidtMeasure (postState k A σ i)
          ≤ outcomeProb k A σ i * (∑ a, P2 a * schmidtMeasurePure (Φ2 a)) :=
            mul_le_mul_of_nonneg_left hle2 (hp_nonneg_i i)
        _ ≤ ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) := hval2
  calc (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i))
      ≤ ∑ i, ∑ jj, p jj * s i jj * schmidtMeasurePure (φ jj) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = ∑ jj, p jj * schmidtMeasurePure (φ jj) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun jj _ => ?_
        have h1 : (∑ i, p jj * s i jj * schmidtMeasurePure (φ jj)) =
            (p jj * schmidtMeasurePure (φ jj)) * (∑ i, s i jj) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [h1, hcomp_jj jj, mul_one]

theorem schmidtMeasure_measurement (k : Fin N) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ) (hA : IsLocalMeasurement A)
    (σ : Op ι) (hσ : IsDensity σ) :
    (∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i)) ≤ schmidtMeasure σ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, p, φ, hdec, hnear⟩ := exists_near_optimal σ hσ hε
  exact (schmidtMeasure_measurement_of_decomp k A hA σ p φ hdec).trans hnear.le


theorem proposition_2_17_proved {N : ℕ} (ι : Fin N → Type*) [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] :
    IsEntanglementMonotone (schmidtMeasure (ι := ι)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (by exact ⟨fun σ hσ => schmidtMeasure_nonneg_of_density σ hσ,
    fun σ hσ => schmidtMeasure_of_fullySeparable σ hσ,
    fun n p σ hp0 hpsum hσdens => schmidtMeasure_convex p σ hp0 hpsum hσdens,
    fun k K J A hA σ hσ => schmidtMeasure_measurement k A hA σ hσ⟩ :
    (∀ σ : Op ι, IsDensity σ → 0 ≤ schmidtMeasure σ) ∧
    (∀ σ : Op ι, IsFullySeparable σ → schmidtMeasure σ = 0) ∧
    (∀ (n : ℕ) (p : Fin n → ℝ) (σ : Fin n → Op ι), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
        (∀ i, IsDensity (σ i)) → schmidtMeasure (∑ i, (p i : ℂ) • σ i) ≤ ∑ i, p i * schmidtMeasure (σ i)) ∧
    (∀ (k : Fin N) (K J : ℕ) (A : Fin K → Fin J → Matrix (ι k) (ι k) ℂ),
        IsLocalMeasurement A → ∀ σ : Op ι, IsDensity σ →
          ∑ i, outcomeProb k A σ i * schmidtMeasure (postState k A σ i) ≤ schmidtMeasure σ))
  exact ⟨h1, h2, h3, h4⟩


/-- Combined vector for systems held by same parties: party k holds (ι k × ι' k). -/

theorem exists_separable_density_two : ∃ ρs : Op TwoQubits, IsFullySeparable ρs ∧ IsDensity ρs := by
  classical
  let ψ : Vec TwoQubits := fun x => if x = (fun _ => (0 : Fin 2)) then 1 else 0
  have hψ : IsUnitVec ψ := basisVec_unit _
  have hprod : IsProductVec ψ := by
    refine ⟨fun _ y => if y = 0 then 1 else 0, ?_⟩
    funext x
    by_cases hx : x = (fun _ => (0 : Fin 2))
    · simp [ψ, productVec, hx]
    · have hex : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨k, hk⟩ := hex
      show ψ x = productVec (fun _ y => if y = 0 then (1:ℂ) else 0) x
      rw [show productVec (fun _ y => if y = 0 then (1:ℂ) else 0) x = 0 from by
        simp only [productVec]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])]
      simp [ψ, hx]
  refine ⟨proj ψ, ⟨1, fun _ => 1, fun _ => ψ, ?_, fun _ => hprod⟩, isDensity_proj ψ hψ⟩
  refine ⟨fun _ => by norm_num, by simp, fun _ => hψ, ?_⟩
  simp

theorem sepWeights_nonempty_of_density {ρ : Op TwoQubits} (hρ : IsDensity ρ) :
    (SepWeights ρ).Nonempty := by
  obtain ⟨ρs, hsep, hdens⟩ := exists_separable_density_two
  exact ⟨0, le_refl 0, by norm_num, ρs, ρ, hsep, hρ, by simp⟩

theorem sepWeights_bddAbove (ρ : Op TwoQubits) : BddAbove (SepWeights ρ) :=
  ⟨1, fun t ht => ht.2.1⟩

theorem bsaWeight_le_one_of_density {ρ : Op TwoQubits} (hρ : IsDensity ρ) : bsaWeight ρ ≤ 1 := by
  apply csSup_le (sepWeights_nonempty_of_density hρ)
  intro t ht
  exact ht.2.1

theorem zero_le_bsaWeight_of_density {ρ : Op TwoQubits} (hρ : IsDensity ρ) : 0 ≤ bsaWeight ρ := by
  obtain ⟨ρs, hsep, hdens⟩ := exists_separable_density_two
  have h0mem : (0:ℝ) ∈ SepWeights ρ := ⟨le_refl 0, by norm_num, ρs, ρ, hsep, hρ, by simp⟩
  exact le_csSup (sepWeights_bddAbove ρ) h0mem

theorem bsaWeight_eq_one_of_separable {ρ : Op TwoQubits} (hρ : IsFullySeparable ρ) : bsaWeight ρ = 1 := by
  have hdens : IsDensity ρ := by
    obtain ⟨m, p, φ, hdec, -⟩ := hρ
    exact isDensity_of_pureDecomp ρ p φ hdec
  apply le_antisymm (bsaWeight_le_one_of_density hdens)
  have h1mem : (1:ℝ) ∈ SepWeights ρ := ⟨by norm_num, le_refl 1, ρ, ρ, hρ, hdens, by simp⟩
  calc (1:ℝ) ≤ bsaWeight ρ := le_csSup (sepWeights_bddAbove ρ) h1mem

theorem one_sub_bsa_nonneg {ρ : Op TwoQubits} (hρ : IsDensity ρ) : 0 ≤ 1 - bsaWeight ρ := by
  have := bsaWeight_le_one_of_density hρ
  linarith

theorem exists_near_sepWeight {ρ : Op TwoQubits} (hρ : IsDensity ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ SepWeights ρ, bsaWeight ρ < t + ε := by
  have hne := sepWeights_nonempty_of_density hρ
  have hlt : bsaWeight ρ < bsaWeight ρ + ε := by linarith
  have hlt2 : bsaWeight ρ - ε < bsaWeight ρ := by linarith
  obtain ⟨t, ht, hgt⟩ := (lt_csSup_iff (sepWeights_bddAbove ρ) hne).mp hlt2
  exact ⟨t, ht, by linarith⟩

theorem bsaWeight_ge_of_mem {ρ : Op TwoQubits} {t : ℝ} (ht : t ∈ SepWeights ρ) : t ≤ bsaWeight ρ :=
  le_csSup (sepWeights_bddAbove ρ) ht

theorem isDensity_convex_combo {n : ℕ} {p : Fin n → ℝ} {σ : Fin n → Op TwoQubits}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hσdens : ∀ i, IsDensity (σ i)) :
    IsDensity (∑ i, ((p i : ℂ)) • σ i) := by
  classical
  have hex : ∀ i, ∃ (m : ℕ) (p' : Fin m → ℝ) (φ : Fin m → Vec TwoQubits), IsPureDecomp (σ i) p' φ := fun i =>
    exists_pureDecomp_of_density (σ i) (hσdens i)
  choose mm pp φφ hdec using hex
  let M := ∑ i, mm i
  let e := finSigmaFinEquiv (n := mm)
  let P : Fin M → ℝ := fun a => p (e.symm a).1 * pp (e.symm a).1 (e.symm a).2
  let Φ : Fin M → Vec TwoQubits := fun a => φφ (e.symm a).1 (e.symm a).2
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hp0 _) ((hdec _).1 _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : ∑ a, P a = ∑ a : Sigma (fun i : Fin n => Fin (mm i)), p a.1 * pp a.1 a.2 := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => p a.1 * pp a.1 a.2)
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => p i * pp i j)]
    calc (∑ i, ∑ j, p i * pp i j) = ∑ i, p i * (∑ j, pp i j) := by
          congr 1; ext i; rw [Finset.mul_sum]
      _ = ∑ i, p i * 1 := by congr 1; ext i; rw [(hdec i).2.1]
      _ = 1 := by simpa using hpsum
  have hdecomp : IsPureDecomp (∑ i, ((p i : ℂ)) • σ i) P Φ := by
    refine ⟨hP0, hPsum, fun a => (hdec _).2.2.1 _, ?_⟩
    have hσeq : ∀ i, σ i = ∑ j, ((pp i j : ℂ)) • proj (φφ i j) := fun i => (hdec i).2.2.2
    have hexpand : (∑ i, ((p i : ℂ)) • σ i) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσeq i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast; ring
    have hRHS : (∑ a, ((P a : ℂ)) • proj (Φ a)) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      have h1 : (∑ a, ((P a : ℂ)) • proj (Φ a)) =
          ∑ a : Sigma (fun i : Fin n => Fin (mm i)), ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2) := by
        have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2))
        exact h
      rw [h1, Fintype.sum_sigma' (fun i j => ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j))]
    rw [hexpand, hRHS]
  exact isDensity_of_pureDecomp _ P Φ hdecomp

theorem isFullySeparable_convex_combo {n : ℕ} {p : Fin n → ℝ} {σ : Fin n → Op TwoQubits}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hσsep : ∀ i, IsFullySeparable (σ i)) :
    IsFullySeparable (∑ i, ((p i : ℂ)) • σ i) := by
  classical
  have hex : ∀ i, ∃ (m : ℕ) (p' : Fin m → ℝ) (φ : Fin m → Vec TwoQubits), IsPureDecomp (σ i) p' φ ∧ ∀ j, IsProductVec (φ j) := fun i => hσsep i
  choose mm pp φφ hdec hprod using hex
  let M := ∑ i, mm i
  let e := finSigmaFinEquiv (n := mm)
  let P : Fin M → ℝ := fun a => p (e.symm a).1 * pp (e.symm a).1 (e.symm a).2
  let Φ : Fin M → Vec TwoQubits := fun a => φφ (e.symm a).1 (e.symm a).2
  have hP0 : ∀ a, 0 ≤ P a := fun a => mul_nonneg (hp0 _) ((hdec _).1 _)
  have hPsum : ∑ a, P a = 1 := by
    have h1 : ∑ a, P a = ∑ a : Sigma (fun i : Fin n => Fin (mm i)), p a.1 * pp a.1 a.2 := by
      have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => p a.1 * pp a.1 a.2)
      exact h
    rw [h1, Fintype.sum_sigma' (fun i j => p i * pp i j)]
    calc (∑ i, ∑ j, p i * pp i j) = ∑ i, p i * (∑ j, pp i j) := by
          congr 1; ext i; rw [Finset.mul_sum]
      _ = ∑ i, p i * 1 := by congr 1; ext i; rw [(hdec i).2.1]
      _ = 1 := by simpa using hpsum
  have hdecomp : IsPureDecomp (∑ i, ((p i : ℂ)) • σ i) P Φ := by
    refine ⟨hP0, hPsum, fun a => (hdec _).2.2.1 _, ?_⟩
    have hσeq : ∀ i, σ i = ∑ j, ((pp i j : ℂ)) • proj (φφ i j) := fun i => (hdec i).2.2.2
    have hexpand : (∑ i, ((p i : ℂ)) • σ i) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hσeq i, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]
      congr 1
      push_cast; ring
    have hRHS : (∑ a, ((P a : ℂ)) • proj (Φ a)) = ∑ i, ∑ j, ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j) := by
      have h1 : (∑ a, ((P a : ℂ)) • proj (Φ a)) =
          ∑ a : Sigma (fun i : Fin n => Fin (mm i)), ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2) := by
        have h := Equiv.sum_comp e.symm (fun a : Sigma (fun i : Fin n => Fin (mm i)) => ((p a.1 * pp a.1 a.2 : ℝ) : ℂ) • proj (φφ a.1 a.2))
        exact h
      rw [h1, Fintype.sum_sigma' (fun i j => ((p i * pp i j : ℝ) : ℂ) • proj (φφ i j))]
    rw [hexpand, hRHS]
  exact ⟨M, P, Φ, hdecomp, fun a => hprod _ _⟩

theorem bsaWeight_concave {n : ℕ} {p : Fin n → ℝ} {σ : Fin n → Op TwoQubits}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (hσdens : ∀ i, IsDensity (σ i)) :
    ∑ i, p i * bsaWeight (σ i) ≤ bsaWeight (∑ i, ((p i : ℂ)) • σ i) := by
  classical
  apply le_of_forall_pos_le_add
  intro ε hε
  have hmixdens : IsDensity (∑ i, ((p i : ℂ)) • σ i) := isDensity_convex_combo hp0 hpsum hσdens
  have hex : ∀ i, ∃ t ∈ SepWeights (σ i), bsaWeight (σ i) < t + ε := fun i => exists_near_sepWeight (hσdens i) hε
  choose tt htt hnear using hex
  obtain ⟨ρs0, hsep0, hdens0⟩ := exists_separable_density_two
  have htdata : ∀ i, ∃ ρs δ : Op TwoQubits, IsFullySeparable ρs ∧ IsDensity δ ∧ σ i = (tt i : ℂ) • ρs + ((1 - tt i : ℝ) : ℂ) • δ := fun i => (htt i).2.2
  choose ρs δ hsepδ hdensδ hdecomp_i using htdata
  set T : ℝ := ∑ i, p i * tt i with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (htt i).1
  have hT1 : T ≤ 1 := by
    calc T ≤ ∑ i, p i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htt i).2.1 (hp0 i)
      _ = 1 := by simp [hpsum]
  -- mixture decomposition
  have hmix_eq : (∑ i, ((p i : ℂ)) • σ i)
      = (∑ i, ((p i * tt i : ℝ) : ℂ) • ρs i) + (∑ i, ((p i * (1 - tt i) : ℝ) : ℂ) • δ i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdecomp_i i, smul_add, smul_smul, smul_smul]
    congr 1 <;> push_cast <;> ring_nf
  -- ρs_mix
  let ρsmix : Op TwoQubits := if hT : T = 0 then ρs0 else ∑ i, (((p i * tt i) / T : ℝ) : ℂ) • ρs i
  have hρsmix_sep : IsFullySeparable ρsmix := by
    by_cases hT : T = 0
    · simp [ρsmix, hT, hsep0]
    · have hTp : 0 < T := lt_of_le_of_ne hT0 (Ne.symm hT)
      have hw0 : ∀ i, 0 ≤ (p i * tt i) / T := fun i => div_nonneg (mul_nonneg (hp0 i) (htt i).1) hT0
      have hwsum : ∑ i, (p i * tt i) / T = 1 := by
        rw [← Finset.sum_div]
        have hTeq : (∑ i, p i * tt i) = T := hTdef.symm
        rw [hTeq]
        exact div_self hT
      simp only [ρsmix, hT, dif_neg]
      exact isFullySeparable_convex_combo hw0 hwsum hsepδ
  have hρsmix_eq : (T : ℂ) • ρsmix = ∑ i, ((p i * tt i : ℝ) : ℂ) • ρs i := by
    by_cases hT : T = 0
    · have hterm : ∀ i, p i * tt i = 0 := by
        have hsum0 : (∑ i, p i * tt i) = 0 := hT
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp0 j) (htt j).1)).mp hsum0 i (Finset.mem_univ i)
      simp [ρsmix, hT, hterm]
    · simp only [ρsmix, dif_neg hT]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      push_cast
      rw [mul_div_cancel₀ _ (show (T:ℂ) ≠ 0 from by exact_mod_cast hT)]
  -- δ_mix
  let δmix : Op TwoQubits := if hT1' : T = 1 then ρs0 else ∑ i, (((p i * (1 - tt i)) / (1 - T) : ℝ) : ℂ) • δ i
  have hδmix_dens : IsDensity δmix := by
    by_cases hT1' : T = 1
    · simp [δmix, hT1', hdens0]
    · have hlt : (0:ℝ) < 1 - T := by
        have : T < 1 := lt_of_le_of_ne hT1 hT1'
        linarith
      have hw0 : ∀ i, 0 ≤ (p i * (1 - tt i)) / (1 - T) := by
        intro i
        apply div_nonneg _ hlt.le
        exact mul_nonneg (hp0 i) (by have := (htt i).2.1; linarith)
      have hwsum : ∑ i, (p i * (1 - tt i)) / (1 - T) = 1 := by
        rw [← Finset.sum_div]
        have hsum_eq : (∑ i, p i * (1 - tt i)) = 1 - T := by
          have hterm : ∀ i : Fin n, p i * (1 - tt i) = p i - p i * tt i := fun i => by ring
          have : (∑ i, p i * (1 - tt i)) = (∑ i, p i) - T := by
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib]
          rw [this, hpsum]
        rw [hsum_eq]
        exact div_self (by linarith)
      simp only [δmix, hT1', dif_neg]
      exact isDensity_convex_combo hw0 hwsum hdensδ
  have hδmix_eq : ((1 - T : ℝ) : ℂ) • δmix = ∑ i, ((p i * (1 - tt i) : ℝ) : ℂ) • δ i := by
    by_cases hT1' : T = 1
    · have htt1 : ∀ i, p i * (1 - tt i) = 0 := by
        intro i
        by_cases hi : p i = 0
        · simp [hi]
        · have htle : tt i ≤ 1 := (htt i).2.1
          have hge : (0:ℝ) < p i * (1 - tt i) ∨ tt i = 1 := by
            by_cases h : tt i = 1
            · right; exact h
            · left
              have : tt i < 1 := lt_of_le_of_ne htle h
              have hppos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hi)
              positivity
          rcases hge with hgt | h1
          · exfalso
            have hsum_pos : (0:ℝ) < ∑ j, p j * (1 - tt j) := by
              apply Finset.sum_pos'
              · intro j _
                exact mul_nonneg (hp0 j) (by have := (htt j).2.1; linarith)
              · exact ⟨i, Finset.mem_univ i, hgt⟩
            have hsum_eq : (∑ j, p j * (1 - tt j)) = 0 := by
              have hterm : ∀ j : Fin n, p j * (1 - tt j) = p j - p j * tt j := fun j => by ring
              rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib, hpsum]
              have hTeq : (∑ j, p j * tt j) = T := hTdef.symm
              rw [hTeq, hT1']
              simp
            linarith
          · simp [h1]
      simp [δmix, hT1', htt1]
    · have hlt : (0:ℝ) < 1 - T := by
        have : T < 1 := lt_of_le_of_ne hT1 hT1'
        linarith
      simp only [δmix, dif_neg hT1']
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      have hne : ((1 : ℂ) - (T : ℂ)) ≠ 0 := by
        exact_mod_cast (show (1 - T : ℝ) ≠ 0 by linarith)
      push_cast
      field_simp
  have hTmem : T ∈ SepWeights (∑ i, ((p i : ℂ)) • σ i) := by
    refine ⟨hT0, hT1, ρsmix, δmix, hρsmix_sep, hδmix_dens, ?_⟩
    rw [hmix_eq, hρsmix_eq, hδmix_eq]
  have hgeT : T ≤ bsaWeight (∑ i, ((p i : ℂ)) • σ i) := bsaWeight_ge_of_mem hTmem
  have hbound : (∑ i, p i * bsaWeight (σ i)) ≤ T + ε := by
    calc (∑ i, p i * bsaWeight (σ i)) ≤ ∑ i, p i * (tt i + ε) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnear i).le (hp0 i)
      _ = T + ε := by
          rw [Finset.sum_congr rfl (g := fun i => p i * tt i + p i * ε) (fun i _ => by ring),
            Finset.sum_add_distrib, ← Finset.sum_mul, hpsum]
          simp [hTdef]
  linarith [hbound, hgeT]

theorem outcomeProb_conjTransform (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (σ : Op TwoQubits) :
    outcomeProb k A σ i =
      (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace.re := rfl

theorem outcomeProb_add_left (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (σ τ : Op TwoQubits) :
    outcomeProb k A (σ + τ) i = outcomeProb k A σ i + outcomeProb k A τ i := by
  unfold outcomeProb
  have hsum : (∑ j, localOp k (A i j) * (σ + τ) * (localOp k (A i j))ᴴ) =
      (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ) +
        (∑ j, localOp k (A i j) * τ * (localOp k (A i j))ᴴ) := by
    simp_rw [Matrix.mul_add, Matrix.add_mul]
    exact Finset.sum_add_distrib
  rw [hsum, trace_add]
  simp [Complex.add_re]

theorem outcomeProb_smul_left_real {K J : ℕ} (k : Fin 2)
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (c : ℝ) (σ : Op TwoQubits) :
    outcomeProb k A ((c : ℂ) • σ) i = c * outcomeProb k A σ i := by
  unfold outcomeProb
  have hsum : (∑ j, localOp k (A i j) * ((c : ℂ) • σ) * (localOp k (A i j))ᴴ) =
      (c : ℂ) • (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ) := by
    simp_rw [Matrix.mul_smul, smul_mul]
    rw [Finset.smul_sum]
  rw [hsum, trace_smul]
  simp [smul_eq_mul, Complex.mul_re]

theorem postStateNum_add_left (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (σ τ : Op TwoQubits) :
    (∑ j, localOp k (A i j) * (σ + τ) * (localOp k (A i j))ᴴ) =
      (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ) +
        (∑ j, localOp k (A i j) * τ * (localOp k (A i j))ᴴ) := by
  simp_rw [Matrix.mul_add, Matrix.add_mul]
  exact Finset.sum_add_distrib

theorem postStateNum_smul_left_real (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (c : ℝ) (σ : Op TwoQubits) :
    (∑ j, localOp k (A i j) * ((c : ℂ) • σ) * (localOp k (A i j))ᴴ) =
      (c : ℂ) • (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ) := by
  simp_rw [Matrix.mul_smul, smul_mul]
  rw [Finset.smul_sum]

theorem outcomeProb_sum_left (k : Fin 2) {K J n : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    (c : Fin n → ℝ) (σ : Fin n → Op TwoQubits) :
    outcomeProb k A (∑ a, ((c a : ℂ)) • σ a) i = ∑ a, c a * outcomeProb k A (σ a) i := by
  classical
  induction n with
  | zero => simp [outcomeProb]
  | succ nn ih =>
    have hsplit : (∑ a : Fin (nn + 1), ((c a : ℂ)) • σ a) =
        (∑ a : Fin nn, ((c (Fin.castSucc a) : ℂ)) • σ (Fin.castSucc a)) +
          ((c (Fin.last nn) : ℂ)) • σ (Fin.last nn) := Fin.sum_univ_castSucc _
    have hsplitR : (∑ a : Fin (nn + 1), c a * outcomeProb k A (σ a) i) =
        (∑ a : Fin nn, c (Fin.castSucc a) * outcomeProb k A (σ (Fin.castSucc a)) i) +
          c (Fin.last nn) * outcomeProb k A (σ (Fin.last nn)) i := Fin.sum_univ_castSucc _
    rw [hsplit, hsplitR, outcomeProb_add_left k A i, ← ih, outcomeProb_smul_left_real k A i]

theorem isProductVec_localOp_two (k : Fin 2)
    (B : Matrix (TwoQubits k) (TwoQubits k) ℂ) {ψ : Vec TwoQubits}
    (hψ : IsProductVec ψ) : IsProductVec (localOp k B *ᵥ ψ) := by
  obtain ⟨φ, rfl⟩ := hψ
  rw [localOp_mulVec_productVec]
  exact ⟨Function.update φ k (fun y => ∑ z, B y z * φ k z), rfl⟩

theorem isFullySeparable_transform_two_of_pos (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    {ρs : Op TwoQubits} (hρs : IsFullySeparable ρs)
    (hSpos : 0 < outcomeProb k A ρs i) :
    IsFullySeparable (postState k A ρs i) ∧
    outcomeProb k A ρs i * bsaWeight (postState k A ρs i) = outcomeProb k A ρs i := by
  classical
  obtain ⟨m, p, φ, hdec, hprod⟩ := hρs
  obtain ⟨hp0, hpsum, hunit, hρseq⟩ := hdec
  have hdec' : IsPureDecomp ρs p φ := ⟨hp0, hpsum, hunit, hρseq⟩
  set r : Fin J → Fin m → ℝ := fun j jj =>
    ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x) with hrdef
  have hr0 : ∀ j jj, 0 ≤ r j jj := fun j jj =>
    Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _
  obtain ⟨ρsep0, hsep0, hdens0⟩ := exists_separable_density_two
  obtain ⟨m0, p0, φ0, hdec0, hprod0⟩ := hsep0
  -- basis product vector for zero terms: use φ0 0-like? use first term of sep decomp
  -- instead use a product basis vector explicitly:
  let ψprod : Vec TwoQubits := fun x => if x = (fun _ => (0 : Fin 2)) then (1:ℂ) else 0
  have hψprod_unit : IsUnitVec ψprod := basisVec_unit _
  have hψprod_prod : IsProductVec ψprod := by
    refine ⟨fun _ y => if y = 0 then (1:ℂ) else 0, ?_⟩
    funext x
    by_cases hx : x = (fun _ => (0 : Fin 2))
    · simp [ψprod, productVec, hx]
    · have hex : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      obtain ⟨kk, hk⟩ := hex
      show ψprod x = productVec (fun _ y => if y = 0 then (1:ℂ) else 0) x
      rw [show productVec (fun _ y => if y = 0 then (1:ℂ) else 0) x = 0 from by
        simp only [productVec]
        exact Finset.prod_eq_zero (Finset.mem_univ kk) (by simp [hk])]
      simp [ψprod, hx]
  have hpost := postState_eq k A ρs p φ hdec' i
  have hpi : outcomeProb k A ρs i ≠ 0 := hSpos.ne'
  -- encode Fin (J*m)
  let e2 := finProdFinEquiv (m := J) (n := m)
  let M2 := J * m
  let P2 : Fin M2 → ℝ := fun a =>
    (outcomeProb k A ρs i)⁻¹ * (p (e2.symm a).2 * r (e2.symm a).1 (e2.symm a).2)
  let Φ2 : Fin M2 → Vec TwoQubits := fun a =>
    if r (e2.symm a).1 (e2.symm a).2 = 0 then ψprod
    else ((Real.sqrt (r (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) • (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)
  have hP2_nonneg : ∀ a, 0 ≤ P2 a := by
    intro a
    simp only [P2]
    exact mul_nonneg (inv_nonneg.mpr hSpos.le) (mul_nonneg (hp0 _) (hr0 _ _))
  have hP2_sum : ∑ a, P2 a = 1 := by
    have h1 : (∑ a, P2 a) = ∑ a : Fin J × Fin m,
        (outcomeProb k A ρs i)⁻¹ * (p a.2 * r a.1 a.2) := by
      exact Equiv.sum_comp e2.symm (fun a : Fin J × Fin m =>
        (outcomeProb k A ρs i)⁻¹ * (p a.2 * r a.1 a.2))
    rw [h1, Fintype.sum_prod_type]
    have h2 : (∑ j, ∑ jj, (outcomeProb k A ρs i)⁻¹ * (p jj * r j jj)) =
        (outcomeProb k A ρs i)⁻¹ * (∑ jj, p jj * (∑ j, r j jj)) := by
      have step1 : (∑ j, ∑ jj, (outcomeProb k A ρs i)⁻¹ * (p jj * r j jj)) =
          ∑ jj, ∑ j, (outcomeProb k A ρs i)⁻¹ * (p jj * r j jj) := Finset.sum_comm
      rw [step1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [h2]
    have hpi_eq : outcomeProb k A ρs i = ∑ jj, p jj * (∑ j, r j jj) := by
      rw [outcomeProb_eq k A ρs p φ hdec' i]
    rw [← hpi_eq, inv_mul_cancel₀ hpi]
  have hΦ2_unit : ∀ a, IsUnitVec (Φ2 a) := by
    intro a
    by_cases ha : r (e2.symm a).1 (e2.symm a).2 = 0
    · simp only [Φ2, ha, if_true]; exact hψprod_unit
    · have hpos : 0 < r (e2.symm a).1 (e2.symm a).2 := lt_of_le_of_ne (hr0 _ _) (Ne.symm ha)
      simp only [Φ2, ha, if_false]
      exact isUnitVec_scaled hpos _ rfl
  have hΦ2_prod : ∀ a, IsProductVec (Φ2 a) := by
    intro a
    by_cases ha : r (e2.symm a).1 (e2.symm a).2 = 0
    · simp only [Φ2, ha, if_true]; exact hψprod_prod
    · simp only [Φ2, ha, if_false]
      obtain ⟨φa, hφa⟩ := hprod (e2.symm a).2
      have hloc : IsProductVec (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) := by
        rw [hφa]
        exact isProductVec_localOp_two k (A i (e2.symm a).1) ⟨φa, rfl⟩
      obtain ⟨ψa, hψa⟩ := hloc
      refine ⟨fun l y => if l = (0 : Fin 2) then ((Real.sqrt (r (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) * ψa l y else ψa l y, ?_⟩
      funext x
      rw [hψa]
      simp only [productVec, Pi.smul_apply, smul_eq_mul]
      have h0mem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem h0mem, Finset.prod_eq_mul_prod_diff_singleton_of_mem h0mem]
      by_cases h1 : (1 : Fin 2) = 0
      · exact absurd h1 (by decide)
      · have hprod1 : ∀ l ∈ (Finset.univ \ {(0:Fin 2)} : Finset (Fin 2)), (if l = (0:Fin 2) then ((Real.sqrt (r (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) * ψa l (x l) else ψa l (x l)) = ψa l (x l) := by
          intro l hl
          by_cases hl0 : l = 0
          · exfalso; simp [hl0] at hl
          · simp [hl0]
        rw [Finset.prod_congr rfl hprod1]
        simp
        ring
  -- matrix equality (adapted from postState decomp in schmidtMeasure_measurement_of_decomp)
  have hterm2 : ∀ a, ((P2 a : ℂ)) • proj (Φ2 a) =
      ((outcomeProb k A ρs i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
        proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
    intro a
    by_cases ha : r (e2.symm a).1 (e2.symm a).2 = 0
    · have hP20 : P2 a = 0 := by simp [P2, ha]
      have hloc0 : localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2 = 0 := by
        funext x
        have hx : Complex.normSq ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x) = 0 := by
          have h := (Finset.sum_eq_zero_iff_of_nonneg
            (fun x _ => Complex.normSq_nonneg ((localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x))).mp ha x (Finset.mem_univ x)
          exact h
        have : (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) x = 0 := Complex.normSq_eq_zero.mp hx
        simpa using this
      simp [hP20, hloc0, proj, vecMulVec]
      ext a b; simp
    · have hpos : 0 < r (e2.symm a).1 (e2.symm a).2 := lt_of_le_of_ne (hr0 _ _) (Ne.symm ha)
      have hΦ : Φ2 a = ((Real.sqrt (r (e2.symm a).1 (e2.symm a).2))⁻¹ : ℂ) •
          (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2) := by simp [Φ2, ha]
      rw [hΦ]
      have hcast : ((P2 a : ℝ) : ℂ) = ((outcomeProb k A ρs i : ℂ)⁻¹) * ((p (e2.symm a).2 : ℂ)) *
          ((r (e2.symm a).1 (e2.symm a).2 : ℝ) : ℂ) := by
        simp [P2]; push_cast; ring
      rw [hcast, ← scaled_proj hpos (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)]
      rw [smul_smul, smul_smul]
      have hrC : ((r (e2.symm a).1 (e2.symm a).2 : ℂ)) ≠ 0 := by exact_mod_cast ha
      have hcoeff : ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
          ((r (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ =
          ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by
        have hrr : ((r (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹ = 1 :=
          mul_inv_cancel₀ hrC
        calc ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
            ((r (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹
            = ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) *
                (((r (e2.symm a).1 (e2.symm a).2 : ℂ)) * ((r (e2.symm a).1 (e2.symm a).2 : ℂ))⁻¹) := by ring
          _ = ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) * 1 := by rw [hrr]
          _ = ((outcomeProb k A ρs i : ℂ))⁻¹ * ((p (e2.symm a).2 : ℂ)) := by ring
      rw [hcoeff]
  have hpost_decomp : IsPureDecomp (postState k A ρs i) P2 Φ2 := by
    refine ⟨hP2_nonneg, hP2_sum, hΦ2_unit, ?_⟩
    rw [hpost]
    rw [Finset.sum_congr rfl (fun a _ => hterm2 a)]
    have hL : ∀ j jj, localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ =
        proj (localOp k (A i j) *ᵥ φ jj) := fun j jj => proj_localOp_mulVec k (A i j) (φ jj)
    have hLsum : (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ)) =
        ∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun jj _ => by rw [hL j jj]
    have hcomp2 : (∑ a, ((outcomeProb k A ρs i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
        proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2))) =
        ∑ a : Fin J × Fin m, ((outcomeProb k A ρs i : ℂ)⁻¹) • (((p a.2 : ℂ)) •
        proj (localOp k (A i a.1) *ᵥ φ a.2)) :=
      Equiv.sum_comp e2.symm (fun a : Fin J × Fin m => ((outcomeProb k A ρs i : ℂ)⁻¹) • (((p a.2 : ℂ)) •
        proj (localOp k (A i a.1) *ᵥ φ a.2)))
    calc ((outcomeProb k A ρs i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • (localOp k (A i j) * proj (φ jj) * (localOp k (A i j))ᴴ))
        = ((outcomeProb k A ρs i : ℂ)⁻¹) • (∑ j, ∑ jj, ((p jj : ℂ)) • proj (localOp k (A i j) *ᵥ φ jj)) := by rw [hLsum]
      _ = ∑ a, ((outcomeProb k A ρs i : ℂ)⁻¹) • (((p (e2.symm a).2 : ℂ)) •
            proj (localOp k (A i (e2.symm a).1) *ᵥ φ (e2.symm a).2)) := by
          rw [hcomp2, Fintype.sum_prod_type]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.smul_sum]
  have hsep_post : IsFullySeparable (postState k A ρs i) := ⟨M2, P2, Φ2, hpost_decomp, hΦ2_prod⟩
  refine ⟨hsep_post, ?_⟩
  rw [bsaWeight_eq_one_of_separable hsep_post, mul_one]

theorem outcomeProb_nonneg_two (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (i : Fin K)
    {σ : Op TwoQubits} (hσ : IsDensity σ) : 0 ≤ outcomeProb k A σ i := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  exact outcomeProb_nonneg_of_decomp k A σ p φ hdec i

theorem sum_outcomeProb_eq_one_two (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (hA : IsLocalMeasurement A)
    {σ : Op TwoQubits} (hσ : IsDensity σ) :
    (∑ i, outcomeProb k A σ i) = 1 := by
  obtain ⟨m, p, φ, hdec⟩ := exists_pureDecomp_of_density σ hσ
  have h1 : ∀ i, outcomeProb k A σ i =
      ∑ jj, p jj * (∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := fun i =>
    outcomeProb_eq k A σ p φ hdec i
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  have hcomp : ∀ jj, (∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) = 1 := fun jj =>
    sum_normSq_localOp_eq_one k A hA (φ jj) (hdec.2.2.1 jj)
  calc (∑ jj, ∑ i, p jj * (∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)))
      = ∑ jj, p jj * (∑ i, ∑ j, ∑ x, Complex.normSq ((localOp k (A i j) *ᵥ φ jj) x)) := by
        refine Finset.sum_congr rfl fun jj _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ jj, p jj * 1 := by
        refine Finset.sum_congr rfl fun jj _ => ?_
        rw [hcomp jj]
    _ = 1 := by simp [hdec.2.1]

theorem isDensity_postState_two (k : Fin 2) {K J : ℕ}
    (A : Fin K → Fin J → Matrix (TwoQubits k) (TwoQubits k) ℂ) (hA : IsLocalMeasurement A)
    {σ : Op TwoQubits} (hσ : IsDensity σ) (i : Fin K) :
    outcomeProb k A σ i = 0 ∨ IsDensity (postState k A σ i) := by
  classical
  by_cases hpi : outcomeProb k A σ i = 0
  · exact Or.inl hpi
  · right
    have hnn : 0 ≤ outcomeProb k A σ i := outcomeProb_nonneg_two k A i hσ
    constructor
    · unfold postState
      have hpsd_sum : (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).PosSemidef := by
        apply posSemidef_sum Finset.univ
        intro j _
        exact hσ.1.mul_mul_conjTranspose_same (localOp k (A i j))
      have hsmul : (((outcomeProb k A σ i : ℂ))⁻¹ • (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ)).PosSemidef := by
        have h2 := hpsd_sum.smul (a := ((outcomeProb k A σ i)⁻¹ : ℝ)) (inv_nonneg.mpr hnn)
        have hcast : ((outcomeProb k A σ i : ℂ))⁻¹ = (((outcomeProb k A σ i)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]
        exact h2
      exact hsmul
    · unfold postState
      rw [trace_smul, smul_eq_mul]
      have hpsd_sum : (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).PosSemidef := by
        apply posSemidef_sum Finset.univ
        intro j _
        exact hσ.1.mul_mul_conjTranspose_same (localOp k (A i j))
      have htr_eq : (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace =
          ((outcomeProb k A σ i : ℝ) : ℂ) := by
        have him : (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace.im = 0 := by
          have hconj : (starRingEnd ℂ) ((∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace) =
              (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace := by
            have h1 : ((∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ)ᴴ).trace =
                (∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace := by
              rw [hpsd_sum.isHermitian.eq]
            have h2 : ((∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ)ᴴ).trace =
                starRingEnd ℂ ((∑ j, localOp k (A i j) * σ * (localOp k (A i j))ᴴ).trace) := by
              simp [Matrix.trace_conjTranspose]
            rw [h2] at h1
            exact h1
          have h3 := congrArg Complex.im hconj
          simp only [Complex.conj_im] at h3
          linarith
        apply Complex.ext
        · simp only [Complex.ofReal_re]
          rfl
        · simp only [Complex.ofReal_im]
          exact him
      rw [htr_eq]
      have hC : ((outcomeProb k A σ i : ℂ))⁻¹ * ((outcomeProb k A σ i : ℝ) : ℂ) = 1 := by
        have hC2 : ((outcomeProb k A σ i : ℂ)) ≠ 0 := by exact_mod_cast hpi
        push_cast
        exact inv_mul_cancel₀ hC2
      exact hC

theorem corollary_2_25_proved :
    IsEntanglementMonotone (fun σ : Op TwoQubits => 1 - bsaWeight σ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ
    exact one_sub_bsa_nonneg hσ
  · intro σ hσ
    show (1:ℝ) - bsaWeight σ = 0
    rw [bsaWeight_eq_one_of_separable hσ]; simp
  · intro n p σ hp0 hpsum hσdens
    show 1 - bsaWeight (∑ i, ((p i : ℂ)) • σ i) ≤ ∑ i, p i * (1 - bsaWeight (σ i))
    have hconc := bsaWeight_concave hp0 hpsum hσdens
    have hsum_eq : (∑ i, p i * (1 - bsaWeight (σ i))) = 1 - ∑ i, p i * bsaWeight (σ i) := by
      have hterm : ∀ i : Fin n, p i * (1 - bsaWeight (σ i)) = p i - p i * bsaWeight (σ i) := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, hpsum]
    rw [hsum_eq]
    linarith
  · intro k K J A hA σ hσ
    have hpsum : (∑ i, outcomeProb k A σ i) = 1 := sum_outcomeProb_eq_one_two k A hA hσ
    have hnn : ∀ i, 0 ≤ outcomeProb k A σ i := fun i => outcomeProb_nonneg_two k A i hσ
    have hLHS : (∑ i, outcomeProb k A σ i * (1 - bsaWeight (postState k A σ i))) =
        1 - ∑ i, outcomeProb k A σ i * bsaWeight (postState k A σ i) := by
      have hterm : ∀ i : Fin K, outcomeProb k A σ i * (1 - bsaWeight (postState k A σ i)) =
          outcomeProb k A σ i - outcomeProb k A σ i * bsaWeight (postState k A σ i) := fun i => by ring
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_sub_distrib, hpsum]
    rw [hLHS]
    suffices hge : bsaWeight σ ≤ ∑ i, outcomeProb k A σ i * bsaWeight (postState k A σ i) by linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨t, htmem, htnear⟩ := exists_near_sepWeight hσ hε
    obtain ⟨ρs, δ, hsepρs, hdensδ, hσdecomp⟩ := htmem.2.2
    have hdensρs : IsDensity ρs := by
      obtain ⟨m, p, φ, hdec, -⟩ := hsepρs
      exact isDensity_of_pureDecomp ρs p φ hdec
    have hpis_nn : ∀ i, 0 ≤ outcomeProb k A ρs i := fun i => outcomeProb_nonneg_two k A i hdensρs
    have hpid_nn : ∀ i, 0 ≤ outcomeProb k A δ i := fun i => outcomeProb_nonneg_two k A i hdensδ
    have hsum_pis : (∑ i, outcomeProb k A ρs i) = 1 := sum_outcomeProb_eq_one_two k A hA hdensρs
    have ht0 : 0 ≤ t := htmem.1
    have ht1 : t ≤ 1 := htmem.2.1
    have hkey : ∀ i, t * outcomeProb k A ρs i ≤
        outcomeProb k A σ i * bsaWeight (postState k A σ i) := by
      intro i
      have hsplit_pi : outcomeProb k A σ i =
          t * outcomeProb k A ρs i + (1 - t) * outcomeProb k A δ i := by
        rw [hσdecomp, outcomeProb_add_left k A i,
          outcomeProb_smul_left_real k A i, outcomeProb_smul_left_real k A i]
      by_cases hpi : outcomeProb k A σ i = 0
      · rw [hpi] at hsplit_pi
        have hnn1 : 0 ≤ t * outcomeProb k A ρs i := mul_nonneg ht0 (hpis_nn i)
        have hnn2 : 0 ≤ (1 - t) * outcomeProb k A δ i := mul_nonneg (by linarith) (hpid_nn i)
        have hzero : t * outcomeProb k A ρs i = 0 := by linarith
        rw [hpi, hzero]; simp
      · have hpi_pos : 0 < outcomeProb k A σ i := lt_of_le_of_ne (hnn i) (Ne.symm hpi)
        have hpost_dens : IsDensity (postState k A σ i) := by
          rcases isDensity_postState_two k A hA hσ i with h0 | h2
          · exact absurd h0 hpi
          · exact h2
        by_cases hpis0 : outcomeProb k A ρs i = 0
        · rw [hpis0, mul_zero]
          exact mul_nonneg (hnn i) (zero_le_bsaWeight_of_density hpost_dens)
        · have hpis_pos : 0 < outcomeProb k A ρs i := lt_of_le_of_ne (hpis_nn i) (Ne.symm hpis0)
          obtain ⟨hsep_post_ρs, _hbsa_eq⟩ :=
            isFullySeparable_transform_two_of_pos k A i hsepρs hpis_pos
          have hpost_mix : postState k A σ i =
              ((t * outcomeProb k A ρs i / outcomeProb k A σ i : ℝ) : ℂ) • postState k A ρs i +
              (((1 - t) * outcomeProb k A δ i / outcomeProb k A σ i : ℝ) : ℂ) • postState k A δ i := by
            unfold postState
            rw [hσdecomp, postStateNum_add_left k A i, postStateNum_smul_left_real k A i,
              postStateNum_smul_left_real k A i]
            have hC1 : (t : ℂ) • (∑ j, localOp k (A i j) * ρs * (localOp k (A i j))ᴴ) =
                ((t * outcomeProb k A ρs i : ℝ) : ℂ) • postState k A ρs i := by
              unfold postState
              rw [smul_smul]
              congr 1
              have hne : ((outcomeProb k A ρs i : ℂ)) ≠ 0 := by exact_mod_cast hpis0
              push_cast
              field_simp
            have hC2 : (((1 - t : ℝ)) : ℂ) • (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ) =
                (((1 - t) * outcomeProb k A δ i : ℝ) : ℂ) • postState k A δ i := by
              by_cases hpid0 : outcomeProb k A δ i = 0
              · have hpsd_sum : (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).PosSemidef := by
                  apply posSemidef_sum Finset.univ
                  intro j _
                  exact hdensδ.1.mul_mul_conjTranspose_same (localOp k (A i j))
                have htr_eq : (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace =
                    ((outcomeProb k A δ i : ℝ) : ℂ) := by
                  have him : (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace.im = 0 := by
                    have hconj : (starRingEnd ℂ) ((∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace) =
                        (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace := by
                      have h1 : ((∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ)ᴴ).trace =
                          (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace := by
                        rw [hpsd_sum.isHermitian.eq]
                      have h2 : ((∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ)ᴴ).trace =
                          starRingEnd ℂ ((∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace) := by
                        simp [Matrix.trace_conjTranspose]
                      rw [h2] at h1
                      exact h1
                    have h3 := congrArg Complex.im hconj
                    simp only [Complex.conj_im] at h3
                    linarith
                  apply Complex.ext
                  · simp only [Complex.ofReal_re]; rfl
                  · simp only [Complex.ofReal_im]; exact him
                have htr0 : (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ).trace = 0 := by
                  rw [htr_eq, hpid0]; simp
                have hnum0 : (∑ j, localOp k (A i j) * δ * (localOp k (A i j))ᴴ) = 0 :=
                  (hpsd_sum.trace_eq_zero_iff).mp htr0
                simp [hnum0, hpid0]
              · unfold postState
                rw [smul_smul]
                congr 1
                have hne : ((outcomeProb k A δ i : ℂ)) ≠ 0 := by exact_mod_cast hpid0
                push_cast
                field_simp
            rw [hC1, hC2, smul_add]
            congr 1
            · rw [smul_smul]
              congr 1
              have hne : ((outcomeProb k A σ i : ℂ)) ≠ 0 := by exact_mod_cast hpi
              push_cast
              field_simp
            · rw [smul_smul]
              congr 1
              have hne : ((outcomeProb k A σ i : ℂ)) ≠ 0 := by exact_mod_cast hpi
              push_cast
              field_simp
          -- concavity with two components; choose δ-post replacement by cases in proof (not in def)
          have hpost_dens_ρs : IsDensity (postState k A ρs i) := by
            rcases isDensity_postState_two k A hA hdensρs i with h0 | h2
            · exact absurd h0 hpis0
            · exact h2
          set hw : Fin 2 → ℝ := fun a =>
            if a = 0 then t * outcomeProb k A ρs i / outcomeProb k A σ i
            else (1 - t) * outcomeProb k A δ i / outcomeProb k A σ i with hwdef
          have hw0 : ∀ a, 0 ≤ hw a := by
            intro a
            fin_cases a
            · simp only [hwdef]
              exact div_nonneg (mul_nonneg ht0 (hpis_nn i)) hpi_pos.le
            · simp only [hwdef]
              exact div_nonneg (mul_nonneg (by linarith) (hpid_nn i)) hpi_pos.le
          have hwsum : (∑ a, hw a) = 1 := by
            have hsum2 : (∑ a : Fin 2, hw a) =
                t * outcomeProb k A ρs i / outcomeProb k A σ i +
                (1 - t) * outcomeProb k A δ i / outcomeProb k A σ i := by
              simp [hwdef, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
            rw [hsum2, ← add_div, ← hsplit_pi]
            exact div_self hpi
          -- case split on pid
          by_cases hpid0 : outcomeProb k A δ i = 0
          · -- weight2 = 0; post_i = post_ρs (first weight 1 since pid=0 => pi = t*pis... careful if t=0)
            have hw2 : hw 1 = 0 := by
              simp only [hwdef]
              rw [hpid0]; simp
            have hw1 : hw 0 = 1 := by
              have h := hwsum
              simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, hw2] at h
              -- h : hw 0 + 0 = 1 or similar
              simpa [hwdef] using h
            have hpost_eq_ρs : postState k A σ i = postState k A ρs i := by
              rw [hpost_mix, hpid0]
              simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, add_zero]
              have h1w : t * outcomeProb k A ρs i / outcomeProb k A σ i = 1 := by simp only [hwdef] at hw1; exact hw1
              rw [h1w]; simp
            rw [hpost_eq_ρs, bsaWeight_eq_one_of_separable hsep_post_ρs, mul_one]
            exact le_of_eq (by rw [hsplit_pi, hpid0]; simp)
          · have hpost_dens_δ : IsDensity (postState k A δ i) := by
              rcases isDensity_postState_two k A hA hdensδ i with h0 | h2
              · exact absurd h0 hpid0
              · exact h2
            set σmix : Fin 2 → Op TwoQubits := fun a =>
              if a = 0 then postState k A ρs i else postState k A δ i with hσmixdef
            have hσmix_dens : ∀ a, IsDensity (σmix a) := by
              intro a
              fin_cases a
              · exact hpost_dens_ρs
              · exact hpost_dens_δ
            have hpost_eq_mix : postState k A σ i = ∑ a, ((hw a : ℂ)) • σmix a := by
              rw [hpost_mix]
              simp [hwdef, hσmixdef, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
              congr 1 <;> norm_cast
            have hconc2 := bsaWeight_concave hw0 hwsum hσmix_dens
            rw [← hpost_eq_mix] at hconc2
            have hbsa_ρs : bsaWeight (σmix 0) = 1 := bsaWeight_eq_one_of_separable hsep_post_ρs
            have hsum_form : (∑ a, hw a * bsaWeight (σmix a)) =
                hw 0 * 1 + hw 1 * bsaWeight (σmix 1) := by
              simp [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, hbsa_ρs]
            rw [hsum_form] at hconc2
            have hnn_term : 0 ≤ hw 1 * bsaWeight (σmix 1) :=
              mul_nonneg (hw0 1) (zero_le_bsaWeight_of_density (hσmix_dens 1))
            have hgoal_eq : outcomeProb k A σ i * (hw 0 * 1) = t * outcomeProb k A ρs i := by
              simp only [hwdef]
              simp only [if_true]
              field_simp
            have hle : outcomeProb k A σ i * (hw 0 * 1 + hw 1 * bsaWeight (σmix 1)) =
                outcomeProb k A σ i * (hw 0 * 1) + outcomeProb k A σ i * (hw 1 * bsaWeight (σmix 1)) := by ring
            have hnn2 : 0 ≤ outcomeProb k A σ i * (hw 1 * bsaWeight (σmix 1)) :=
              mul_nonneg hpi_pos.le hnn_term
            -- combine
            have hfinal : t * outcomeProb k A ρs i ≤ outcomeProb k A σ i * bsaWeight (postState k A σ i) := by
              have h1 : t * outcomeProb k A ρs i = outcomeProb k A σ i * (hw 0 * 1) := hgoal_eq.symm
              have h2 : outcomeProb k A σ i * (hw 0 * 1 + hw 1 * bsaWeight (σmix 1)) ≤
                  outcomeProb k A σ i * bsaWeight (postState k A σ i) :=
                mul_le_mul_of_nonneg_left hconc2 hpi_pos.le
              rw [hle] at h2
              linarith
            exact hfinal
    have hsum_le : (∑ i, t * outcomeProb k A ρs i) ≤
        ∑ i, outcomeProb k A σ i * bsaWeight (postState k A σ i) :=
      Finset.sum_le_sum fun i _ => hkey i
    have hsum_eq : (∑ i, t * outcomeProb k A ρs i) = t := by
      rw [← Finset.mul_sum, hsum_pis, mul_one]
    linarith [htnear.le, hsum_le, hsum_eq]


end EisertEntQIT.SchmidtMeasure


theorem solution :
    EisertEntQIT.SchmidtMeasure.IsEntanglementMonotone
      (fun σ : EisertEntQIT.SchmidtMeasure.Op EisertEntQIT.SchmidtMeasure.TwoQubits => 1 - EisertEntQIT.SchmidtMeasure.bsaWeight σ) :=
  EisertEntQIT.SchmidtMeasure.corollary_2_25_proved
