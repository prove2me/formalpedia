-- Prove2me | solution 1 for DynThreshRD.empirical_FWL
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:30:41.852679+00:00
-- url     : https://prove2.me/submissions/adc3d922-8bfa-495f-9713-32ffc58c79dd

-- Finite-sample argument from Theorem 4, accepted proof f4366a69-a820-44dd-b65d-7e3a0cf09842.
import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
open MeasureTheory ProbabilityTheory Filter Finset Matrix Set
open DynThreshRD
noncomputable section
namespace EmpiricalFWL
section CoreSec
open Finset Matrix
section core
variable {I Tt : Type*} [Fintype I] [Fintype Tt]
lemma sum_sq_decomp (w a : I → ℝ) (d : ℝ) (ha : ∑ i, w i * a i = 0) :
    ∑ i, w i * (a i + d) ^ 2 = ∑ i, w i * a i ^ 2 + (∑ i, w i) * d ^ 2 := by
  have e : ∀ i, w i * (a i + d) ^ 2 = w i * a i ^ 2 + 2 * d * (w i * a i) + d ^ 2 * w i := by
    intro i; ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, ha]; ring
lemma sum3_swap (F : I → Tt → Fin 3 → ℝ) :
    ∑ i, ∑ t, ∑ k, F i t k = ∑ k, ∑ i, ∑ t, F i t k := by
  calc ∑ i, ∑ t, ∑ k, F i t k = ∑ i, ∑ k, ∑ t, F i t k := by
        congr 1; ext i; exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ t, F i t k := Finset.sum_comm
lemma wsum_center (w y : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) = 0 := by
  by_cases hW : ∑ j, w j = 0
  · have hz : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hW i (Finset.mem_univ i)
    simp [hz]
  · have e : ∀ i, w i * (y i - (∑ j, w j * y j) / ∑ j, w j) =
        w i * y i - ((∑ j, w j * y j) / ∑ j, w j) * w i := by intro i; ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp; ring
lemma dot_center (w : I → ℝ) (X : I → Fin 3 → ℝ) (Xb : Fin 3 → ℝ)
    (hXb : ∀ k, ∑ i, w i * (X i k - Xb k) = 0) (ψ : Fin 3 → ℝ) :
    ∑ i, w i * (ψ ⬝ᵥ (X i - Xb)) = 0 := by
  have : ∀ i, w i * (ψ ⬝ᵥ (X i - Xb)) = ∑ k, ψ k * (w i * (X i k - Xb k)) := by
    intro i; simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]; congr 1; ext k; ring
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  simp [← Finset.mul_sum, hXb]
theorem wls_core (w : I → Tt → ℝ) (hw : ∀ i t, 0 ≤ w i t) (X : I → Tt → Fin 3 → ℝ)
    (Xb : Tt → Fin 3 → ℝ) (hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0)
    (y : I → Tt → ℝ) (ψs : Fin 3 → ℝ)
    (hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0)
    (hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0) :
    (∀ (ψ : Fin 3 → ℝ) (α α' : Tt → ℝ), (∀ t, (∑ i, w i t) ≠ 0 → α t = α' t) →
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 =
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α' t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2) ∧
    (∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ),
      ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 ≤
        ∑ i, ∑ t, w i t * (y i t - ψs ⬝ᵥ X i t -
          ((∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t)) ^ 2 →
      ψ = ψs ∧ ∀ t, (∑ i, w i t) ≠ 0 →
        α t = (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t) := by
  set yb : Tt → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) with hyb
  set G : (Fin 3 → ℝ) → (Tt → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set P : (Fin 3 → ℝ) → ℝ :=
    fun ψ => ∑ i, ∑ t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 with hP
  have step1 : ∀ ψ α, G ψ α = P ψ + ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 := by
    intro ψ α
    simp only [hG, hP]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i t =>
      w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2), ← Finset.sum_add_distrib]
    congr 1; ext t
    have e : ∀ i, y i t - ψ ⬝ᵥ X i t - α t =
        ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) + (yb t - ψ ⬝ᵥ Xb t - α t) := by
      intro i; rw [dotProduct_sub]; ring
    simp_rw [e]
    apply sum_sq_decomp
    have e2 : ∀ i, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) =
        w i t * (y i t - yb t) - w i t * (ψ ⬝ᵥ (X i t - Xb t)) := by intro i; ring
    simp_rw [e2, Finset.sum_sub_distrib]
    rw [dot_center (fun i => w i t) (fun i => X i t) (Xb t) (hXb t) ψ]
    simp only [hyb]
    rw [wsum_center (fun i => w i t) (fun i => y i t) (fun i => hw i t)]; ring
  have hck : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) *
      ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have e : ∀ i t, w i t * (X i t k - Xb t k) * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) =
        w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) -
          yb t * (w i t * (X i t k - Xb t k)) := by intro i t; ring
    simp_rw [e, Finset.sum_sub_distrib, hnorm k]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hXb]
  have step2 : ∀ ψ, P ψ = P ψs + ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 := by
    intro ψ
    simp only [hP]
    set v := ψ - ψs
    have e : ∀ i t, w i t * ((y i t - yb t) - ψ ⬝ᵥ (X i t - Xb t)) ^ 2 =
        w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) ^ 2 -
          2 * (w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) * (v ⬝ᵥ (X i t - Xb t))) +
          w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 := by
      intro i t
      have : ψ ⬝ᵥ (X i t - Xb t) = ψs ⬝ᵥ (X i t - Xb t) + v ⬝ᵥ (X i t - Xb t) := by
        simp only [v, sub_dotProduct]; ring
      rw [this]; ring
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hcross : ∑ i, ∑ t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
        (v ⬝ᵥ (X i t - Xb t)) = 0 := by
      have e3 : ∀ i t, w i t * ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t)) *
          (v ⬝ᵥ (X i t - Xb t)) = ∑ k, v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))) := by
        intro i t
        simp only [dotProduct, Pi.sub_apply]
        rw [Finset.mul_sum]; congr 1; ext k; ring
      simp_rw [e3]
      rw [sum3_swap (fun i t k => v k * (w i t * (X i t k - Xb t k) *
            ((y i t - yb t) - ψs ⬝ᵥ (X i t - Xb t))))]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp_rw [← Finset.mul_sum]; rw [hck k, mul_zero]
    rw [hcross]; ring
  have Qnn : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i, ∑ t, w i t * (v ⬝ᵥ (X i t - Xb t)) ^ 2 :=
    fun v => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (hw i t) (sq_nonneg _)
  have Snn : ∀ (ψ : Fin 3 → ℝ) (α : Tt → ℝ), 0 ≤ ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 :=
    fun _ _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _)
  have hmin : G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) = P ψs := by
    rw [step1]; simp
  refine ⟨?_, ?_, ?_⟩
  · intro ψ α α' hαα'
    show G ψ α = G ψ α'
    rw [step1, step1]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hW : ∑ i, w i t = 0
    · rw [hW]; ring
    · rw [hαα' t hW]
  · intro ψ α
    show G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) ≤ G ψ α
    rw [hmin, step1, step2 ψ]
    linarith [Qnn (ψ - ψs), Snn ψ α]
  · intro ψ α hle
    change G ψ α ≤ G ψs (fun t => yb t - ψs ⬝ᵥ Xb t) at hle
    rw [hmin, step1, step2 ψ] at hle
    have hQ := Qnn (ψ - ψs)
    have hS := Snn ψ α
    have hQ0 : ∑ i, ∑ t, w i t * ((ψ - ψs) ⬝ᵥ (X i t - Xb t)) ^ 2 = 0 := by linarith
    have hS0 : ∑ t, (∑ i, w i t) * (yb t - ψ ⬝ᵥ Xb t - α t) ^ 2 = 0 := by linarith
    have hv : ψ - ψs = 0 := by
      apply hpd
      intro i t
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp hQ0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
        mul_nonneg (hw i t) (sq_nonneg _))).mp h1 t (Finset.mem_univ t)
      rcases mul_eq_zero.mp h2 with h | h
      · rw [h, zero_mul]
      · rw [pow_eq_zero_iff (by norm_num)] at h; rw [h, mul_zero]
    have hψ : ψ = ψs := sub_eq_zero.mp hv
    refine ⟨hψ, fun t hW => ?_⟩
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ =>
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i t) (sq_nonneg _))).mp hS0 t
        (Finset.mem_univ t)
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hW
    · rw [pow_eq_zero_iff (by norm_num), hψ] at h
      show α t = yb t - ψs ⬝ᵥ Xb t
      linarith
end core
section app
def wF (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn : ℕ) {n : ℕ} (D : Sample n) (i : Fin n)
    (t : Fin (Tn + 1)) : ℝ :=
  γ ^ (t : ℕ) * Kh K h c (Zt (D i) t)
lemma kw_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (z : EReal) : 0 ≤ kw K h c z := by
  unfold kw; split_ifs
  · exact le_rfl
  · exact hK _
lemma Kh_nonneg (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h c : ℝ) (hh : 0 < h) (z : EReal) :
    0 ≤ Kh K h c z := div_nonneg (kw_nonneg K hK h c z) hh.le
lemma Memp_mulVec (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (D : Sample n) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    (Memp γ c K h Tn D *ᵥ u) k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
        (u ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) := by
  simp only [Matrix.mulVec, dotProduct, Memp, wF, Finset.sum_range, Pi.sub_apply]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum3_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring
lemma vemp_eq (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n) (k : Fin 3) :
    vemp γ c K h Tn R D k = (1 / (n : ℝ)) * ∑ i, ∑ t : Fin (Tn + 1),
      wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) * Gam γ Tn R (D i) t := by
  simp only [vemp, wF, Finset.sum_range]
lemma Xbar_center (γ c : ℝ) (K : ℝ → ℝ) (hK : ∀ u, 0 ≤ K u) (h : ℝ) (hh : 0 < h) (Tn n : ℕ)
    (D : Sample n) (t : Fin (Tn + 1)) (k : Fin 3) :
    ∑ i, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) = 0 := by
  simp only [wF]
  have e : ∀ i, γ ^ (t : ℕ) * Kh K h c (Zt (D i) t) * (Xreg h c (D i) t k - Xbar c K h D t k) =
      γ ^ (t : ℕ) * (Kh K h c (Zt (D i) t) * Xreg h c (D i) t k -
        Xbar c K h D t k * Kh K h c (Zt (D i) t)) := by intro i; ring
  simp_rw [e, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hS : ∑ i, Kh K h c (Zt (D i) t) = 0
  · have hz : ∀ i, Kh K h c (Zt (D i) t) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Kh_nonneg K hK h c hh _)).mp hS i
        (Finset.mem_univ i)
    simp [hz]
  · have hn : (n : ℝ) ≠ 0 := by
      rintro hn0
      have : n = 0 := by exact_mod_cast hn0
      subst this; simp at hS
    simp only [Xbar]
    rw [mul_div_mul_left _ _ (one_div_ne_zero hn)]
    field_simp
    ring
theorem fwl_emp (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n)
    (hγ : 0 < γ) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hdet : IsUnit (Memp γ c K h Tn D).det) :
    tauHat γ c K h Tn R D = ((Memp γ c K h Tn D)⁻¹ *ᵥ vemp γ c K h Tn R D) 0 := by
  set Mm := Memp γ c K h Tn D with hMm
  set ψs := Mm⁻¹ *ᵥ vemp γ c K h Tn R D with hψs
  have hn : (n : ℝ) ≠ 0 := by
    rintro hn0
    have : n = 0 := by exact_mod_cast hn0
    subst this
    have : Mm = 0 := by ext k l; simp [hMm, Memp]
    rw [this] at hdet
    simp at hdet
  have hn' : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn)
  set w := wF γ c K h Tn D with hwdef
  set X : Fin n → Fin (Tn + 1) → Fin 3 → ℝ := fun i t => Xreg h c (D i) t with hX
  set Xb : Fin (Tn + 1) → Fin 3 → ℝ := fun t => Xbar c K h D t with hXbd
  set y : Fin n → Fin (Tn + 1) → ℝ := fun i t => Gam γ Tn R (D i) t with hy
  have hw : ∀ i t, 0 ≤ w i t := fun i t =>
    mul_nonneg (pow_nonneg hγ.le _) (Kh_nonneg K hK h c hh _)
  have hXb : ∀ t k, ∑ i, w i t * (X i t k - Xb t k) = 0 := fun t k =>
    Xbar_center γ c K hK h hh Tn n D t k
  have hMψ : Mm *ᵥ ψs = vemp γ c K h Tn R D := by
    rw [hψs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hnorm : ∀ k, ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t)) = 0 := by
    intro k
    have h1 := congrFun hMψ k
    rw [hMm, Memp_mulVec, vemp_eq] at h1
    have hS : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t))) =
        ∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t :=
      mul_left_cancel₀ (one_div_ne_zero hn) h1
    have e : (∑ i, ∑ t, w i t * (X i t k - Xb t k) * (y i t - ψs ⬝ᵥ (X i t - Xb t))) =
        (∑ i, ∑ t, w i t * (X i t k - Xb t k) * y i t) -
          ∑ i, ∑ t, w i t * (X i t k - Xb t k) * (ψs ⬝ᵥ (X i t - Xb t)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [e, hS, sub_self]
  have hpd : ∀ v : Fin 3 → ℝ, (∀ i t, w i t * (v ⬝ᵥ (X i t - Xb t)) = 0) → v = 0 := by
    intro v hv
    have hMv : Mm *ᵥ v = 0 := by
      ext k
      rw [hMm, Memp_mulVec]
      simp only [Pi.zero_apply]
      have : ∀ i t, wF γ c K h Tn D i t * (Xreg h c (D i) t k - Xbar c K h D t k) *
          (v ⬝ᵥ (Xreg h c (D i) t - Xbar c K h D t)) = 0 := by
        intro i t
        have := hv i t
        simp only [hwdef, hX, hXbd] at this
        rw [mul_comm (wF γ c K h Tn D i t) _, mul_assoc, this, mul_zero]
      rw [Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun t _ => this i t)), mul_zero]
    calc v = Mm⁻¹ *ᵥ (Mm *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = 0 := by rw [hMv, Matrix.mulVec_zero]
  obtain ⟨hA, hB, hC⟩ := wls_core w hw X Xb hXb y ψs hnorm hpd
  set G : (Fin 3 → ℝ) → (Fin (Tn + 1) → ℝ) → ℝ :=
    fun ψ α => ∑ i, ∑ t, w i t * (y i t - ψ ⬝ᵥ X i t - α t) ^ 2 with hG
  set αs : Fin (Tn + 1) → ℝ := fun t => (∑ j, w j t * y j t) / (∑ j, w j t) - ψs ⬝ᵥ Xb t
  set ψof : LLRParam Tn → (Fin 3 → ℝ) := fun θ => ![θ.1, h * θ.2.2.1, h * θ.2.2.2] with hψof
  set F := llrObj γ c K h Tn R D with hF
  have hFG : ∀ θ, F θ = (h / n) * G (ψof θ) θ.2.1 := by
    intro θ
    simp only [hF, llrObj, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [hwdef, wF, hy, hX, hψof, Kh, llrResid, Xreg, Ut, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  set α0 : Fin (Tn + 1) → ℝ := fun t => if (∑ i, w i t) ≠ 0 then αs t else 0 with hα0
  set θs : LLRParam Tn := (ψs 0, α0, ψs 1 / h, ψs 2 / h) with hθs
  have hψθs : ψof θs = ψs := by
    ext j; fin_cases j <;> simp [hψof, hθs] <;> field_simp
  have hGα0 : G ψs α0 = G ψs αs := by
    apply hA; intro t ht; simp [hα0, ht]
  have hhn : 0 < h / n := div_pos hh hn'
  have hminθs : IsMinOf F θs := by
    intro θ'
    rw [hFG, hFG, hψθs, hGα0]
    exact mul_le_mul_of_nonneg_left (hB _ _) hhn.le
  have hcharθ : ∀ θ', IsMinOf F θ' → ψof θ' = ψs ∧
      ∀ t, (∑ i, w i t) ≠ 0 → θ'.2.1 t = αs t := by
    intro θ' hθ'
    have h1 := hθ' θs
    rw [hFG, hFG, hψθs, hGα0] at h1
    exact hC _ _ (le_of_mul_le_mul_left h1 hhn)
  have hmem : θs ∈ minNormArgmin F := by
    refine ⟨hminθs, fun θ' hθ' => ?_⟩
    obtain ⟨hψ', hα'⟩ := hcharθ θ' hθ'
    have e0 : θ'.1 = ψs 0 := by
      have := congrFun hψ' 0; simpa [hψof] using this
    have e1 : θ'.2.2.1 = ψs 1 / h := by
      have := congrFun hψ' 1; simp [hψof] at this; rw [← this]; field_simp
    have e2 : θ'.2.2.2 = ψs 2 / h := by
      have := congrFun hψ' 2; simp [hψof] at this; rw [← this]; field_simp
    simp only [sqNorm, hθs, e0, e1, e2]
    have : ∑ t, α0 t ^ 2 ≤ ∑ t, θ'.2.1 t ^ 2 := by
      apply Finset.sum_le_sum; intro t _
      by_cases ht : (∑ i, w i t) ≠ 0
      · simp [hα0, ht, hα' t ht]
      · have h0 : α0 t = 0 := by simp only [hα0]; exact if_neg ht
        rw [h0]; nlinarith [sq_nonneg (θ'.2.1 t)]
    linarith
  have hne : (minNormArgmin F).Nonempty := ⟨θs, hmem⟩
  have hsel : selParam (minNormArgmin F) ∈ minNormArgmin F := by
    unfold selParam; rw [dif_pos hne]; exact hne.some_mem
  have := (hcharθ _ hsel.1).1
  show (selParam (minNormArgmin F)).1 = ψs 0
  have h0 := congrFun this 0
  simpa [hψof] using h0
end app
end CoreSec
end EmpiricalFWL
theorem solution (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp) (D : Sample n)
    (hγ : 0 < γ) (hh : 0 < h) (hK : ∀ u, 0 ≤ K u)
    (hdet : IsUnit (Memp γ c K h Tn D).det) :
    tauHat γ c K h Tn R D = ((Memp γ c K h Tn D)⁻¹ *ᵥ vemp γ c K h Tn R D) 0 := EmpiricalFWL.fwl_emp _ _ _ _ _ _ _ _ hγ hh hK hdet
