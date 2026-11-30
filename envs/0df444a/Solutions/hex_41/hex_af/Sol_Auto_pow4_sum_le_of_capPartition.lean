-- Prove2me | solution 1 for Auto.pow4_sum_le_of_capPartition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:44:15.856728+00:00
-- url     : https://prove2.me/submissions/68d8d1f2-69c5-4b07-90e5-25d6019144ac

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_e0.hex_5b.Thm_Auto_psiL1_nonneg
public import Theorems.hex_94.hex_0e.Thm_Auto_nrm4_sq_le_capFamily
public import Theorems.hex_06.hex_87.Thm_Auto_mem_classSize
public import Theorems.hex_4a.hex_5a.Thm_Auto_padSchwartz_of_lt
public import Theorems.hex_fb.hex_74.Thm_Auto_sum_split_padSchwartz
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_84.hex_b9.Thm_Auto_integrable_pow4_sqFun
public import Theorems.hex_9c.hex_69.Thm_Auto_nrm4_pow_four
public import Theorems.hex_7d.hex_98.Thm_Auto_nrmS_pow_four
public import Theorems.hex_26.hex_ca.Thm_Auto_sq_sqFun
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self


attribute [local simp] Auto.psiScaled_apply

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N : ℕ} (hN : 2 ≤ N)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ j : Fin N, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f j)) ξ)
      ⊆ capSector (1 / (N : ℝ))
          (capInterval (1 / (N : ℝ)) ((((j : ℕ) : ℝ) + 1 / 2) * (1 / (N : ℝ)))))
    {n : ℕ} (hNn : (N : ℝ) ≤ 2 ^ n) :
    pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ 1331 * (1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1))) ^ 2
          * pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by
  have hNpos : (0:ℝ) < (N : ℝ) := by
    have hpos : (0:ℕ) < N := by omega
    exact_mod_cast hpos
  set δ : ℝ := 1 / (N : ℝ) with hδ
  have hδpos : (0:ℝ) < δ := by rw [hδ]; positivity
  set K : ℝ := 1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1)) with hK
  have hKnn : (0:ℝ) ≤ K := by
    have h1 : (0:ℝ) ≤ psiL1 := psiL1_nonneg
    have h2 : (0:ℝ) ≤ Real.sqrt (7 * ((n : ℝ) + 1)) := Real.sqrt_nonneg _
    rw [hK]
    nlinarith
  set Gr : ℕ → EuclideanSpace ℝ (Fin 3) → ℂ := fun r x ↦
    ∑ m ∈ Finset.range (classSize N r), padSchwartz f (r + 11 * m) x with hGr
  set Ar : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun r x ↦
    ∑ m ∈ Finset.range (classSize N r), ‖padSchwartz f (r + 11 * m) x‖ ^ 2 with hAr
  have hsplitG : ∀ x, (∑ j, f j x) = ∑ r ∈ Finset.range 11, Gr r x := by
    intro x
    simp only [hGr]
    exact sum_split_padSchwartz f (fun h ↦ h x)
  have hsplitA : ∀ x, (∑ j : Fin N, ‖f j x‖ ^ 2) = ∑ r ∈ Finset.range 11, Ar r x := by
    intro x
    simp only [hAr]
    exact sum_split_padSchwartz f (fun h ↦ ‖h x‖ ^ 2)
  have hmemG : ∀ r : ℕ, MemLp (Gr r) 4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    intro r
    simp only [hGr]
    exact memLp_finsetSum _ fun m _ ↦ (padSchwartz f (r + 11 * m)).memLp 4
      (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hintG : ∀ r : ℕ, Integrable (fun x ↦ ‖Gr r x‖ ^ 4)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    fun r ↦ (hmemG r).integrable_norm_pow (p := 4) (by norm_num)
  -- the class bound
  have hclass : ∀ r ∈ Finset.range 11,
      pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Gr r)
        ≤ K ^ 2 * ∫ x, (Ar r x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    intro r hrmem
    have hr : r < 11 := Finset.mem_range.mp hrmem
    have hlt : ∀ m : Fin (classSize N r), r + 11 * (m : ℕ) < N :=
      fun m ↦ (mem_classSize hr).mp m.isLt
    set g : Fin (classSize N r) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
      fun m ↦ padSchwartz f (r + 11 * (m : ℕ)) with hg
    set cc : Fin (classSize N r) → ℝ :=
      fun m ↦ (((r + 11 * (m : ℕ) : ℕ) : ℝ) + 1 / 2) * δ with hcc
    have hc : ∀ i j : Fin (classSize N r),
        cc j - cc i = 11 * δ * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ) := by
      intro i j
      simp only [hcc]
      push_cast
      ring
    have hsuppc : ∀ m : Fin (classSize N r), Function.support
        (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (g m)) ξ)
        ⊆ capSector δ (capInterval δ (cc m)) := by
      intro m
      have hgm : g m = f ⟨r + 11 * (m : ℕ), hlt m⟩ := by
        simp only [hg]
        exact padSchwartz_of_lt f (hlt m)
      rw [hgm]
      have hs := hsupp ⟨r + 11 * (m : ℕ), hlt m⟩
      simpa only [hcc] using hs
    have hMn : ((classSize N r : ℕ) : ℝ) ≤ 2 ^ n := by
      have h1 : classSize N r ≤ N := by rw [classSize]; omega
      have h2 : ((classSize N r : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have hmain := nrm4_sq_le_capFamily hδpos hc g hsuppc hMn
    have hGeq : (fun x ↦ ∑ m : Fin (classSize N r), g m x) = Gr r := by
      funext x
      simp only [hGr, hg]
      exact Fin.sum_univ_eq_sum_range (fun m ↦ padSchwartz f (r + 11 * m) x) _
    have hAeq : pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun m x ↦ g m x)
        = ∫ x, (Ar r x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
      rw [pow4S]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have h2 : sqFun (fun (m : Fin (classSize N r)) x ↦ g m x) x ^ 4
          = (∑ m : Fin (classSize N r), ‖g m x‖ ^ 2) ^ 2 := by
        rw [← sq_sqFun]
        ring
      simp only []
      rw [h2]
      congr 1
      simp only [hAr, hg]
      exact Fin.sum_univ_eq_sum_range (fun m ↦ ‖padSchwartz f (r + 11 * m) x‖ ^ 2) _
    rw [hGeq] at hmain
    rw [← hAeq]
    have h4 := pow_le_pow_left₀ (sq_nonneg (nrm4 volume (Gr r))) hmain 2
    calc pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Gr r)
        = (nrm4 volume (Gr r) ^ 2) ^ 2 := by rw [← nrm4_pow_four]; ring
      _ ≤ (K * nrmS volume (fun m x ↦ g m x) ^ 2) ^ 2 := h4
      _ = K ^ 2 * pow4S volume (fun m x ↦ g m x) := by
          rw [← nrmS_pow_four]
          ring
  -- the pointwise power-mean bound
  have hpt : ∀ x, ‖∑ j, f j x‖ ^ 4 ≤ 1331 * ∑ r ∈ Finset.range 11, ‖Gr r x‖ ^ 4 := by
    intro x
    rw [hsplitG x]
    have h1 : ‖∑ r ∈ Finset.range 11, Gr r x‖ ≤ ∑ r ∈ Finset.range 11, ‖Gr r x‖ :=
      norm_sum_le _ _
    have h3 : ‖∑ r ∈ Finset.range 11, Gr r x‖ ^ 4
        ≤ (∑ r ∈ Finset.range 11, ‖Gr r x‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 4
    have h2 := _root_.pow_sum_div_card_le_sum_pow (s := Finset.range 11)
      (f := fun r ↦ ‖Gr r x‖) (fun i _ ↦ norm_nonneg _) 3
    rw [Finset.card_range] at h2
    have hcast : ((11 : ℕ) : ℝ) ^ 3 = 1331 := by norm_num
    rw [div_le_iff₀ (by positivity), hcast] at h2
    norm_num at h2
    linarith
  have hint_rhs : Integrable (fun x ↦ 1331 * ∑ r ∈ Finset.range 11, ‖Gr r x‖ ^ 4)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (integrable_finsetSum _ fun r _ ↦ hintG r).const_mul _
  have hd : pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ 1331 * ∑ r ∈ Finset.range 11,
          pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Gr r) := by
    simp only [pow4]
    calc (∫ x, ‖∑ j, f j x‖ ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))))
        ≤ ∫ x, 1331 * ∑ r ∈ Finset.range 11, ‖Gr r x‖ ^ 4
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ by positivity)
            hint_rhs (Filter.Eventually.of_forall hpt)
      _ = 1331 * ∫ x, ∑ r ∈ Finset.range 11, ‖Gr r x‖ ^ 4
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
          MeasureTheory.integral_const_mul _ _
      _ = 1331 * ∑ r ∈ Finset.range 11,
            ∫ x, ‖Gr r x‖ ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
          rw [integral_finsetSum _ fun r _ ↦ hintG r]
  -- the square functions of the eleven classes add up
  have hintA : ∀ r : ℕ, Integrable (fun x ↦ (Ar r x) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
    intro r
    have hmm : ∀ m : Fin (classSize N r),
        MemLp (fun x ↦ padSchwartz f (r + 11 * (m : ℕ)) x) 4
          (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
      fun m ↦ (padSchwartz f (r + 11 * (m : ℕ))).memLp 4 _
    have h := integrable_pow4_sqFun hmm
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have h2 : (sqFun
          (fun (m : Fin (classSize N r)) x ↦ padSchwartz f (r + 11 * (m : ℕ)) x) x ^ 2) ^ 2
        = (∑ m : Fin (classSize N r), ‖padSchwartz f (r + 11 * (m : ℕ)) x‖ ^ 2) ^ 2 := by
      rw [sq_sqFun]
    simp only []
    rw [h2]
    congr 1
    simp only [hAr]
    exact Fin.sum_univ_eq_sum_range
      (fun m ↦ ‖padSchwartz f (r + 11 * m) x‖ ^ 2) _
  have he : (∑ r ∈ Finset.range 11,
        ∫ x, (Ar r x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))))
      ≤ pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by
    have hpt2 : ∀ x, (∑ r ∈ Finset.range 11, (Ar r x) ^ 2)
        ≤ sqFun (fun (j : Fin N) x ↦ f j x) x ^ 4 := by
      intro x
      have hnn : ∀ r ∈ Finset.range 11, 0 ≤ Ar r x := by
        intro r _
        simp only [hAr]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle : ∀ r ∈ Finset.range 11,
          (Ar r x) ^ 2 ≤ Ar r x * ∑ t ∈ Finset.range 11, Ar t x := by
        intro r hrm
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn hrm) (hnn r hrm)
      have hsq : sqFun (fun (j : Fin N) x ↦ f j x) x ^ 4
          = (∑ j : Fin N, ‖f j x‖ ^ 2) ^ 2 := by
        rw [← sq_sqFun]
        ring
      rw [hsq, hsplitA x]
      calc (∑ r ∈ Finset.range 11, (Ar r x) ^ 2)
          ≤ ∑ r ∈ Finset.range 11, Ar r x * ∑ t ∈ Finset.range 11, Ar t x :=
            Finset.sum_le_sum hle
        _ = (∑ r ∈ Finset.range 11, Ar r x) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hint4 : Integrable (fun x ↦ sqFun (fun (j : Fin N) x ↦ f j x) x ^ 4)
        (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
      have h := integrable_pow4_sqFun (fun j ↦ (f j).memLp 4
        (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only []
      ring
    rw [pow4S, ← integral_finsetSum _ fun r _ ↦ hintA r]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
      hint4 (Filter.Eventually.of_forall hpt2)
  -- assemble
  have hsum : (∑ r ∈ Finset.range 11,
        pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Gr r))
      ≤ K ^ 2 * pow4S (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun j x ↦ f j x) := by
    calc (∑ r ∈ Finset.range 11, pow4 volume (Gr r))
        ≤ ∑ r ∈ Finset.range 11, K ^ 2 * ∫ x, (Ar r x) ^ 2 ∂volume :=
          Finset.sum_le_sum hclass
      _ = K ^ 2 * ∑ r ∈ Finset.range 11, ∫ x, (Ar r x) ^ 2 ∂volume := by
          rw [← Finset.mul_sum]
      _ ≤ K ^ 2 * pow4S volume (fun j x ↦ f j x) :=
          mul_le_mul_of_nonneg_left he (sq_nonneg K)
  calc pow4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ j, f j x)
      ≤ 1331 * ∑ r ∈ Finset.range 11, pow4 volume (Gr r) := hd
    _ ≤ 1331 * (K ^ 2 * pow4S volume (fun j x ↦ f j x)) := by linarith
    _ = 1331 * K ^ 2 * pow4S volume (fun j x ↦ f j x) := by ring
end Auto
