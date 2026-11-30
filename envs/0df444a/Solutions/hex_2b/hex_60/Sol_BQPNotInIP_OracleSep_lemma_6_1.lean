-- Prove2me | solution 1 for BQPNotInIP.OracleSep.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:17:36.666395+00:00
-- url     : https://prove2.me/submissions/ca809089-1d92-48f0-aa87-8d8d99696d42

import Definitions.hex_0d.hex_89.Def_BQPNotInIP_OracleSep_AMCircuits
import Definitions.hex_1f.hex_fd.Def_BQPNotInIP_OracleSep_Analysis
set_option maxHeartbeats 1000000
section S61Bsec
open Real
set_option autoImplicit false
namespace S61B
lemma lse_holder {k : ℕ} (hk : 0 < k) (α β : Fin k → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    ∑ i, exp (a * α i + b * β i) ≤ (∑ i, exp (α i)) ^ a * (∑ i, exp (β i)) ^ b := by
  set A := ∑ i, exp (α i)
  set B := ∑ i, exp (β i)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hA : 0 < A := Finset.sum_pos (fun i _ => exp_pos _) hne
  have hB : 0 < B := Finset.sum_pos (fun i _ => exp_pos _) hne
  have hterm : ∀ i, exp (a * α i + b * β i) =
      A ^ a * B ^ b * ((exp (α i) / A) ^ a * (exp (β i) / B) ^ b) := by
    intro i
    rw [div_rpow (exp_pos _).le hA.le, div_rpow (exp_pos _).le hB.le, ← exp_mul, ← exp_mul,
      exp_add]
    have h1 : 0 < A ^ a := rpow_pos_of_pos hA a
    have h2 : 0 < B ^ b := rpow_pos_of_pos hB b
    field_simp
  have hle : ∀ i, (exp (α i) / A) ^ a * (exp (β i) / B) ^ b ≤
      a * (exp (α i) / A) + b * (exp (β i) / B) := fun i =>
    geom_mean_le_arith_mean2_weighted ha hb (by positivity) (by positivity) hab
  calc ∑ i, exp (a * α i + b * β i)
      = A ^ a * B ^ b * ∑ i, ((exp (α i) / A) ^ a * (exp (β i) / B) ^ b) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => hterm i
    _ ≤ A ^ a * B ^ b * ∑ i, (a * (exp (α i) / A) + b * (exp (β i) / B)) := by
        gcongr with i; exact hle i
    _ = A ^ a * B ^ b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div,
          ← Finset.sum_div, div_self hA.ne', div_self hB.ne', mul_one, mul_one, hab, mul_one]
lemma cov_identity {k : ℕ} (p : Fin k → ℝ) (hs : ∑ i, p i = 1) (g : Fin k → ℝ) (h : Fin k → ℝ) :
    ∑ i, p i * (g i - ∑ l, p l * g l) * h i =
      (1/2) * ∑ i, ∑ l, p i * p l * ((g i - g l) * (h i - h l)) := by
  have e : ∀ i l, p i * p l * ((g i - g l) * (h i - h l)) =
      p l * (p i * g i * h i) - (p i * g i) * (p l * h l) - (p l * g l) * (p i * h i)
        + p i * (p l * g l * h l) := by intros; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, hs]
  have e2 : ∀ i, p i * (g i - ∑ l, p l * g l) * h i =
      p i * g i * h i - (∑ l, p l * g l) * (p i * h i) := by intro i; ring
  simp_rw [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring
lemma swap4 {k m : ℕ} (F : Fin m → Fin m → Fin k → Fin k → ℝ) :
    ∑ a, ∑ b, ∑ i, ∑ l, F a b i l = ∑ i, ∑ l, ∑ a, ∑ b, F a b i l := by
  calc ∑ a, ∑ b, ∑ i, ∑ l, F a b i l = ∑ a, ∑ i, ∑ b, ∑ l, F a b i l :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ l, ∑ b, F a b i l :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ l, ∑ b, F a b i l := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ a, ∑ b, F a b i l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
lemma cov_bound {k m : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (g : Fin k → Fin m → ℝ) (L : ℝ) (hg : ∀ i, ∑ a, |g i a| ≤ L) :
    ∑ a, ∑ b, |∑ i, p i * (g i a - ∑ l, p l * g l a) * g i b| ≤ 2 * L ^ 2 := by
  have hd : ∀ i l, ∑ a, |g i a - g l a| ≤ 2 * L := by
    intro i l
    calc ∑ a, |g i a - g l a| ≤ ∑ a, (|g i a| + |g l a|) :=
          Finset.sum_le_sum fun a _ => abs_sub _ _
      _ ≤ 2 * L := by rw [Finset.sum_add_distrib]; linarith [hg i, hg l]
  simp_rw [cov_identity p hs]
  calc ∑ a, ∑ b, |(1/2) * ∑ i, ∑ l, p i * p l * ((g i a - g l a) * (g i b - g l b))|
      ≤ ∑ a, ∑ b, (1/2) * ∑ i, ∑ l, p i * p l * (|g i a - g l a| * |g i b - g l b|) := by
        gcongr with a _ b _
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hp i), abs_of_nonneg (hp l)]
    _ = (1/2) * ∑ i, ∑ l, p i * p l * ((∑ a, |g i a - g l a|) * (∑ b, |g i b - g l b|)) := by
        have hx : ∀ i l, p i * p l * ((∑ a, |g i a - g l a|) * (∑ b, |g i b - g l b|)) =
            ∑ a, ∑ b, p i * p l * (|g i a - g l a| * |g i b - g l b|) := by
          intro i l; rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum]
        simp_rw [hx]
        rw [← swap4 (fun a b i l => p i * p l * (|g i a - g l a| * |g i b - g l b|))]
        simp_rw [Finset.mul_sum]
    _ ≤ (1/2) * ∑ i, ∑ l, p i * p l * ((2 * L) * (2 * L)) := by
        gcongr with i _ l _
        all_goals first | exact mul_nonneg (hp i) (hp l) | exact hd i l |
          linarith [hd i l, Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (g i a - g l a))]
    _ = 2 * L ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hs]; ring
end S61B
end S61Bsec
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace BQPNotInIP.OracleSep
namespace S61
variable {m : ℕ}
abbrev Smooth (F : RVec m → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) F
lemma Smooth.diff {F : RVec m → ℝ} (hF : Smooth F) : Differentiable ℝ F :=
  hF.differentiable (by simp)
lemma Smooth.cd {F : RVec m → ℝ} (hF : Smooth F) (j : Fin m) : Smooth (coordDeriv F j) := by
  unfold coordDeriv
  exact (hF.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
lemma cd_of_hasFDerivAt {F : RVec m → ℝ} {F' : RVec m →L[ℝ] ℝ} {x : RVec m}
    (h : HasFDerivAt F F' x) (j : Fin m) : coordDeriv F j x = F' (Pi.single j 1) := by
  simp [coordDeriv, h.fderiv]
structure Good (L lam : ℝ) (h : ℕ) (F G : RVec m → ℝ) : Prop where
  smooth : Smooth F
  convex : ConvexOn ℝ Set.univ F
  lower : ∀ x, G x ≤ F x
  upper : ∀ x, F x ≤ G x + h * (L * Real.log 2 / lam)
  grad : ∀ x, gradientL1 F x ≤ L
  hess : ∀ x, hessianL1 F x ≤ 2 * lam * h * L ^ 2
lemma Good.mono {L lam : ℝ} {h h' : ℕ} {F G : RVec m → ℝ} (hg : Good L lam h F G)
    (hL : 0 ≤ L) (hlam : 0 < lam) (hh : h ≤ h') : Good L lam h' F G := by
  have hd : 0 ≤ L * Real.log 2 / lam := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num); positivity
  have hh' : (h:ℝ) ≤ h' := by exact_mod_cast hh
  refine ⟨hg.smooth, hg.convex, hg.lower, fun x => ?_, hg.grad, fun x => ?_⟩
  · have := hg.upper x; nlinarith
  · have := hg.hess x
    have : 0 ≤ 2 * lam * L ^ 2 := by positivity
    nlinarith
lemma good_leaf (L lam : ℝ) (c : ℝ) (u : Fin m → ℝ) (hu : (∑ i, |u i|) ≤ L) :
    Good L lam 0 (fun x => c + ∑ i, u i * x i) (fun x => c + ∑ i, u i * x i) := by
  have hF : ∀ x : RVec m, HasFDerivAt (fun x : RVec m => c + ∑ i, u i * x i)
      (∑ i, u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) x := by
    intro x
    have := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun i (y : RVec m) => u i * y i)
      (A' := fun i => u i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)
      (fun i _ => by
        have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).hasFDerivAt (x := x)
        simpa using this.const_mul (u i))
    simpa using this.const_add c
  have hcd : ∀ j, coordDeriv (fun x : RVec m => c + ∑ i, u i * x i) j = fun _ => u j := by
    intro j; funext x
    rw [cd_of_hasFDerivAt (hF x) j]
    simp [Pi.single_apply]
  refine ⟨?_, ?_, fun x => le_refl _, fun x => by simp, fun x => ?_, fun x => ?_⟩
  · apply ContDiff.add contDiff_const
    apply ContDiff.sum; intro i _
    exact contDiff_const.mul (contDiff_apply ℝ ℝ i)
  · refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : ∑ i, u i * (a * x i + b * y i) = a * ∑ i, u i * x i + b * ∑ i, u i * y i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; funext i; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1]; apply le_of_eq; linear_combination (-c) * hab
  · simp only [gradientL1, hcd]; exact hu
  · simp only [hessianL1, partial₂, hcd]
    have : ∀ i : Fin m, coordDeriv (fun _ : RVec m => (0:ℝ) + 0) i = fun _ => 0 := by
      intro i; funext y; simp [coordDeriv]
    simp [coordDeriv]
lemma cd_sum_div {k : ℕ} (u : Fin k → RVec m → ℝ) (hu : ∀ i, Differentiable ℝ (u i)) (c : ℝ)
    (j : Fin m) :
    coordDeriv (fun x => (∑ i, u i x) / c) j = fun x => (∑ i, coordDeriv (u i) j x) / c := by
  funext x
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (A := u) (A' := fun i => fderiv ℝ (u i) x)
    (fun i _ => (hu i x).hasFDerivAt)).mul_const c⁻¹
  have e : (fun x => (∑ i, u i x) / c) = fun y => (∑ i, u i y) * c⁻¹ := by
    funext y; rw [div_eq_mul_inv]
  rw [e, cd_of_hasFDerivAt h]
  simp [coordDeriv, div_eq_mul_inv, ContinuousLinearMap.sum_apply, mul_comm]
lemma sum_abs_avg_le {k : ℕ} (hk : 0 < k) {α : Type} [Fintype α] (f : Fin k → α → ℝ) (B : ℝ)
    (hf : ∀ i, ∑ a, |f i a| ≤ B) : ∑ a, |(∑ i, f i a) / (k:ℝ)| ≤ B := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  calc ∑ a, |(∑ i, f i a) / (k:ℝ)| ≤ ∑ a, (∑ i, |f i a|) / k := by
        apply Finset.sum_le_sum; intro a _
        rw [abs_div, abs_of_pos hk']
        exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hk'.le
    _ = (∑ i, ∑ a, |f i a|) / k := by rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ (∑ _i : Fin k, B) / k := by
        apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hf i) hk'.le
    _ = B := by simp; field_simp
lemma good_avg {L lam : ℝ} {h k : ℕ} (hk : 0 < k) (u G : Fin k → RVec m → ℝ)
    (hu : ∀ i, Good L lam h (u i) (G i)) :
    Good L lam h (fun x => (∑ i, u i x) / k) (fun x => (∑ i, G i x) / k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hdiff : ∀ i, Differentiable ℝ (u i) := fun i => (hu i).smooth.diff
  have hcd := cd_sum_div u hdiff (k:ℝ)
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · exact (ContDiff.sum fun i _ => (hu i).smooth).div_const _
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : ∀ i, u i (a • x + b • y) ≤ a * u i x + b * u i y := fun i =>
      (hu i).convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    calc (∑ i, u i (a • x + b • y)) / k ≤ (∑ i, (a * u i x + b * u i y)) / k :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h1 i) hk'.le
      _ = a * ((∑ i, u i x) / k) + b * ((∑ i, u i y) / k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hu i).lower x) hk'.le
  · calc (∑ i, u i x) / k ≤ (∑ i, (G i x + h * (L * Real.log 2 / lam))) / k :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (hu i).upper x) hk'.le
      _ = (∑ i, G i x) / k + h * (L * Real.log 2 / lam) := by
          rw [Finset.sum_add_distrib]; simp; field_simp
  · simp only [gradientL1, hcd]
    exact sum_abs_avg_le hk (fun i j => coordDeriv (u i) j x) L (fun i => (hu i).grad x)
  · have hcd2 : ∀ a b, partial₂ (fun x => (∑ i, u i x) / k) a b x =
        (∑ i, partial₂ (u i) a b x) / k := by
      intro a b
      simp only [partial₂, hcd]
      rw [cd_sum_div (fun i => coordDeriv (u i) b) (fun i => ((hu i).smooth.cd b).diff)]
    simp only [hessianL1, hcd2]
    have := sum_abs_avg_le hk (α := Fin m × Fin m) (fun i p => partial₂ (u i) p.1 p.2 x)
      (2 * lam * h * L ^ 2) (fun i => by rw [Fintype.sum_prod_type]; exact (hu i).hess x)
    rw [Fintype.sum_prod_type] at this
    simpa [Finset.sum_div] using this
end S61
end BQPNotInIP.OracleSep
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace BQPNotInIP.OracleSep
namespace S61
open S61B
variable {m : ℕ}
section MaxGate
variable {k : ℕ}
noncomputable def Zf (lam : ℝ) (u : Fin k → RVec m → ℝ) (x : RVec m) : ℝ :=
  ∑ i, Real.exp (lam * u i x)
noncomputable def Sf (lam : ℝ) (u : Fin k → RVec m → ℝ) (x : RVec m) : ℝ :=
  lam⁻¹ * Real.log (Zf lam u x)
noncomputable def pf (lam : ℝ) (u : Fin k → RVec m → ℝ) (i : Fin k) (x : RVec m) : ℝ :=
  Real.exp (lam * (u i x - Sf lam u x))
variable (lam : ℝ) (u : Fin k → RVec m → ℝ)
lemma Zf_pos (hk : 0 < k) (x : RVec m) : 0 < Zf lam u x :=
  Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
lemma lam_Sf (hlam : 0 < lam) (x : RVec m) : lam * Sf lam u x = Real.log (Zf lam u x) := by
  unfold Sf; field_simp
lemma pf_eq (hk : 0 < k) (hlam : 0 < lam) (i : Fin k) (x : RVec m) :
    pf lam u i x = Real.exp (lam * u i x) / Zf lam u x := by
  unfold pf
  rw [mul_sub, lam_Sf lam u hlam, Real.exp_sub, Real.exp_log (Zf_pos lam u hk x)]
lemma pf_nonneg (i : Fin k) (x : RVec m) : 0 ≤ pf lam u i x := (Real.exp_pos _).le
lemma pf_sum (hk : 0 < k) (hlam : 0 < lam) (x : RVec m) : ∑ i, pf lam u i x = 1 := by
  simp_rw [pf_eq lam u hk hlam, ← Finset.sum_div]
  exact div_self (Zf_pos lam u hk x).ne'
lemma hasFDerivAt_Sf (hk : 0 < k) (hlam : 0 < lam) (hd : ∀ i, Differentiable ℝ (u i))
    (x : RVec m) :
    HasFDerivAt (Sf lam u) (∑ i, pf lam u i x • fderiv ℝ (u i) x) x := by
  have hZ : HasFDerivAt (Zf lam u)
      (∑ i, Real.exp (lam * u i x) • (lam • fderiv ℝ (u i) x)) x := by
    have := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
      (A := fun i y => Real.exp (lam * u i y))
      (A' := fun i => Real.exp (lam * u i x) • (lam • fderiv ℝ (u i) x))
      (fun i _ => (((hd i x).hasFDerivAt).const_mul lam).exp)
    exact this
  have hS := (hZ.log (Zf_pos lam u hk x).ne').const_mul lam⁻¹
  refine hS.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pf_eq lam u hk hlam]
  field_simp
lemma cd_Sf (hk : 0 < k) (hlam : 0 < lam) (hd : ∀ i, Differentiable ℝ (u i)) (j : Fin m) :
    coordDeriv (Sf lam u) j = fun x => ∑ i, pf lam u i x * coordDeriv (u i) j x := by
  funext x
  rw [cd_of_hasFDerivAt (hasFDerivAt_Sf lam u hk hlam hd x)]
  simp [coordDeriv]
lemma hasFDerivAt_pf (hk : 0 < k) (hlam : 0 < lam) (hd : ∀ i, Differentiable ℝ (u i))
    (i : Fin k) (x : RVec m) :
    HasFDerivAt (pf lam u i)
      (pf lam u i x • (lam • (fderiv ℝ (u i) x - ∑ l, pf lam u l x • fderiv ℝ (u l) x))) x := by
  have := ((((hd i x).hasFDerivAt).sub (hasFDerivAt_Sf lam u hk hlam hd x)).const_mul lam).exp
  exact this
lemma cd_pf (hk : 0 < k) (hlam : 0 < lam) (hd : ∀ i, Differentiable ℝ (u i)) (i : Fin k)
    (j : Fin m) (x : RVec m) :
    coordDeriv (pf lam u i) j x = pf lam u i x * (lam * (coordDeriv (u i) j x -
      ∑ l, pf lam u l x * coordDeriv (u l) j x)) := by
  rw [cd_of_hasFDerivAt (hasFDerivAt_pf lam u hk hlam hd i x)]
  simp [coordDeriv]
lemma partial₂_Sf (hk : 0 < k) (hlam : 0 < lam) (hs : ∀ i, Smooth (u i)) (a b : Fin m)
    (x : RVec m) :
    partial₂ (Sf lam u) a b x = ∑ i, (pf lam u i x * partial₂ (u i) a b x +
      coordDeriv (u i) b x * (pf lam u i x * (lam * (coordDeriv (u i) a x -
        ∑ l, pf lam u l x * coordDeriv (u l) a x)))) := by
  have hd : ∀ i, Differentiable ℝ (u i) := fun i => (hs i).diff
  unfold partial₂
  rw [cd_Sf lam u hk hlam hd b]
  have h := HasFDerivAt.fun_sum (u := Finset.univ) (x := x)
    (A := fun i y => pf lam u i y * coordDeriv (u i) b y)
    (A' := fun i => pf lam u i x • fderiv ℝ (coordDeriv (u i) b) x +
      coordDeriv (u i) b x • (pf lam u i x • (lam • (fderiv ℝ (u i) x -
        ∑ l, pf lam u l x • fderiv ℝ (u l) x))))
    (fun i _ => (hasFDerivAt_pf lam u hk hlam hd i x).fun_mul
      (((hs i).cd b).diff x).hasFDerivAt)
  rw [cd_of_hasFDerivAt h]
  simp [partial₂, coordDeriv]
lemma hess_bound {L lam : ℝ} {h : ℕ} (p : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hps : ∑ i, p i = 1)
    (q : Fin k → Fin m → Fin m → ℝ) (g : Fin k → Fin m → ℝ) (hlam : 0 < lam)
    (hq : ∀ i, ∑ a, ∑ b, |q i a b| ≤ 2 * lam * h * L ^ 2) (hg : ∀ i, ∑ a, |g i a| ≤ L) :
    ∑ a, ∑ b, |∑ i, (p i * q i a b + g i b * (p i * (lam * (g i a -
      ∑ l, p l * g l a))))| ≤ 2 * lam * ((h + 1 : ℕ) : ℝ) * L ^ 2 := by
  have hcov := cov_bound p hp hps g L hg
  have hsplit : ∀ a b, ∑ i, (p i * q i a b +
      g i b * (p i * (lam * (g i a - ∑ l, p l * g l a)))) =
      ∑ i, p i * q i a b + lam * ∑ i, p i * (g i a - ∑ l, p l * g l a) * g i b := by
    intro a b
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  simp_rw [hsplit]
  calc ∑ a, ∑ b, |∑ i, p i * q i a b + lam * ∑ i, p i * (g i a - ∑ l, p l * g l a) * g i b|
      ≤ ∑ a, ∑ b, (∑ i, p i * |q i a b| +
        lam * |∑ i, p i * (g i a - ∑ l, p l * g l a) * g i b|) := by
        apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hlam]
        gcongr
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul, abs_of_nonneg (hp _)]
    _ = ∑ i, p i * (∑ a, ∑ b, |q i a b|) +
        lam * ∑ a, ∑ b, |∑ i, p i * (g i a - ∑ l, p l * g l a) * g i b| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp only [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ ∑ i, p i * (2 * lam * h * L ^ 2) + lam * (2 * L ^ 2) := by
        gcongr with i _
        · exact hp i
        · exact hq i
    _ = 2 * lam * ((h + 1 : ℕ) : ℝ) * L ^ 2 := by
        rw [← Finset.sum_mul, hps]; push_cast; ring
lemma good_max {L : ℝ} {h : ℕ} (hk : 0 < k) (hlam : 0 < lam) (hL : 0 ≤ L)
    (hlogk : Real.log k ≤ L * Real.log 2) (G : Fin k → RVec m → ℝ) (Gm : RVec m → ℝ)
    (hu : ∀ i, Good L lam h (u i) (G i)) (hGm1 : ∀ x i, G i x ≤ Gm x)
    (hGm2 : ∀ x z, (∀ i, G i x ≤ z) → Gm x ≤ z) :
    Good L lam (h+1) (Sf lam u) Gm := by
  have hs : ∀ i, Smooth (u i) := fun i => (hu i).smooth
  have hd : ∀ i, Differentiable ℝ (u i) := fun i => (hs i).diff
  have hZpos := Zf_pos lam u hk
  have hu_le_S : ∀ x i, u i x ≤ Sf lam u x := by
    intro x i
    have h1 : Real.exp (lam * u i x) ≤ Zf lam u x :=
      Finset.single_le_sum (f := fun i => Real.exp (lam * u i x))
        (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have h2 : lam * u i x ≤ lam * Sf lam u x := by
      rw [lam_Sf lam u hlam]
      rw [← Real.log_exp (lam * u i x)]
      exact Real.log_le_log (Real.exp_pos _) h1
    exact le_of_mul_le_mul_left h2 hlam
  refine ⟨?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · unfold Sf Zf
    exact contDiff_const.mul ((ContDiff.sum fun i _ =>
      (contDiff_const.mul (hs i)).exp).log fun x => (hZpos x).ne')
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h1 : Zf lam u (a • x + b • y) ≤
        ∑ i, Real.exp (a * (lam * u i x) + b * (lam * u i y)) := by
      apply Finset.sum_le_sum; intro i _
      apply Real.exp_le_exp.mpr
      have := (hu i).convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      simp only [smul_eq_mul] at this
      nlinarith
    have h2 := lse_holder hk (fun i => lam * u i x) (fun i => lam * u i y) a b ha hb hab
    have hA := hZpos x
    have hB := hZpos y
    have h3 : Real.log (Zf lam u (a • x + b • y)) ≤
        a * Real.log (Zf lam u x) + b * Real.log (Zf lam u y) := by
      calc Real.log (Zf lam u (a • x + b • y))
          ≤ Real.log ((Zf lam u x) ^ a * (Zf lam u y) ^ b) :=
            Real.log_le_log (hZpos _) (h1.trans h2)
        _ = a * Real.log (Zf lam u x) + b * Real.log (Zf lam u y) := by
            rw [Real.log_mul (Real.rpow_pos_of_pos hA a).ne' (Real.rpow_pos_of_pos hB b).ne',
              Real.log_rpow hA, Real.log_rpow hB]
    unfold Sf
    have hl : 0 < lam⁻¹ := inv_pos.mpr hlam
    nlinarith
  · exact hGm2 x _ fun i => ((hu i).lower x).trans (hu_le_S x i)
  · 
    set δ := L * Real.log 2 / lam
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hZle : Zf lam u x ≤ k * Real.exp (lam * (Gm x + h * δ)) := by
      calc Zf lam u x ≤ ∑ _i : Fin k, Real.exp (lam * (Gm x + h * δ)) := by
            apply Finset.sum_le_sum; intro i _
            apply Real.exp_le_exp.mpr
            have := (hu i).upper x
            have := hGm1 x i
            nlinarith
        _ = k * Real.exp (lam * (Gm x + h * δ)) := by simp
    have hlog : Real.log (Zf lam u x) ≤ Real.log k + lam * (Gm x + h * δ) := by
      calc Real.log (Zf lam u x) ≤ Real.log (k * Real.exp (lam * (Gm x + h * δ))) :=
            Real.log_le_log (hZpos x) hZle
        _ = Real.log k + lam * (Gm x + h * δ) := by
            rw [Real.log_mul hk'.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hδ : Real.log k / lam ≤ δ := by
      simp only [δ]; exact div_le_div_of_nonneg_right hlogk hlam.le
    have : Sf lam u x ≤ Real.log k / lam + (Gm x + h * δ) := by
      unfold Sf
      rw [div_add' _ _ _ hlam.ne', inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith) hlam.le
    push_cast
    nlinarith
  · simp only [gradientL1, cd_Sf lam u hk hlam hd]
    calc ∑ j, |∑ i, pf lam u i x * coordDeriv (u i) j x|
        ≤ ∑ j, ∑ i, pf lam u i x * |coordDeriv (u i) j x| := by
          apply Finset.sum_le_sum; intro j _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul, abs_of_nonneg (pf_nonneg lam u _ x)]
      _ = ∑ i, pf lam u i x * gradientL1 (u i) x := by
          rw [Finset.sum_comm]; simp [gradientL1, Finset.mul_sum]
      _ ≤ ∑ i, pf lam u i x * L := by
          gcongr with i _
          · exact pf_nonneg lam u i x
          · exact (hu i).grad x
      _ = L := by rw [← Finset.sum_mul, pf_sum lam u hk hlam, one_mul]
  · simp only [hessianL1, partial₂_Sf lam u hk hlam hs]
    exact hess_bound (fun i => pf lam u i x) (fun i => pf_nonneg lam u i x)
      (pf_sum lam u hk hlam x) (fun i a b => partial₂ (u i) a b x)
      (fun i a => coordDeriv (u i) a x) hlam (fun i => (hu i).hess x) (fun i => (hu i).grad x)
end MaxGate
end S61
end BQPNotInIP.OracleSep
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace BQPNotInIP.OracleSep
namespace S61
variable {m : ℕ}
lemma Good.congr {L lam : ℝ} {h : ℕ} {F G G' : RVec m → ℝ} (hg : Good L lam h F G)
    (hG : ∀ x, G x = G' x) : Good L lam h F G' := by
  have : G = G' := funext hG
  subst this; exact hg
lemma foldl_max_ge {α : Type} [LinearOrder α] (l : List α) (a : α) :
    a ≤ l.foldl (fun x y => max x y) a ∧ ∀ b ∈ l, b ≤ l.foldl (fun x y => max x y) a := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max a c)
    exact ⟨(le_max_left a c).trans h1, (le_max_right a c).trans h1, h2⟩
lemma foldl_max_le {α : Type} [LinearOrder α] (l : List α) (a z : α) (ha : a ≤ z)
    (hl : ∀ b ∈ l, b ≤ z) : l.foldl (fun x y => max x y) a ≤ z := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons c l ih =>
    simp only [List.foldl_cons]
    exact ih (max a c) (max_le ha (hl c (by simp))) (fun b hb => hl b (by simp [hb]))
lemma nat_max_eq : Nat.max = fun x y : ℕ => max x y := by
  funext a b; rfl
lemma depth_le_node (f : AMTree m) (fs : List (AMTree m)) :
    ∀ g ∈ f :: fs, g.depth ≤ (fs.map AMTree.depth).foldl Nat.max f.depth := by
  intro g hg
  rw [nat_max_eq]
  obtain ⟨h1, h2⟩ := foldl_max_ge (fs.map AMTree.depth) f.depth
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h1
  · exact h2 _ (List.mem_map_of_mem hg)
lemma choose_children {L lam : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (l : List (AMTree m)) (H : ℕ)
    (hH : ∀ g ∈ l, g.depth ≤ H) (hP : ∀ g ∈ l, ∃ F, Good L lam g.depth F g.eval) :
    ∃ u : Fin l.length → RVec m → ℝ, ∀ i, Good L lam H (u i) (l[i.1]).eval := by
  have : ∀ i : Fin l.length, ∃ F, Good L lam H F (l[i.1]).eval := by
    intro i
    obtain ⟨F, hF⟩ := hP _ (List.getElem_mem _)
    exact ⟨F, hF.mono hL hlam (hH _ (List.getElem_mem _))⟩
  choose u hu using this
  exact ⟨u, hu⟩
theorem tree_good (L : ℕ) {lam : ℝ} (hlam : 0 < lam) (t : AMTree m) :
    t.admissible L → ∃ F, Good (L:ℝ) lam t.depth F t.eval := by
  have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
  refine AMTree.rec
    (motive_1 := fun t => t.admissible L → ∃ F, Good (L:ℝ) lam t.depth F t.eval)
    (motive_2 := fun l => ∀ g ∈ l, g.admissible L → ∃ F, Good (L:ℝ) lam g.depth F g.eval)
    ?leaf ?avg ?max ?nil ?cons t
  case leaf =>
    intro c u hadm
    refine ⟨fun x => c + ∑ i, u i * x i, ?_⟩
    have := good_leaf (L:ℝ) lam c u (by simpa [AMTree.admissible] using hadm)
    simp only [AMTree.depth]
    exact this.congr (fun x => by simp [AMTree.eval])
  case nil => intro g hg; simp at hg
  case cons =>
    intro g gs ihg ihgs g' hg'
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact ihg
    · exact ihgs g' hg'
  case avg =>
    intro f fs ihf ihfs hadm
    simp only [AMTree.admissible] at hadm
    obtain ⟨hlen, hf, hfs⟩ := hadm
    set H := (fs.map AMTree.depth).foldl Nat.max f.depth with hHdef
    have hP : ∀ g ∈ f :: fs, ∃ F, Good (L:ℝ) lam g.depth F g.eval := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ihf hf
      · exact ihfs g hg (hfs g hg)
    obtain ⟨u, hu⟩ := choose_children hL hlam (f :: fs) H (depth_le_node f fs) hP
    have hk : 0 < (f :: fs).length := by simp
    have h1 := good_avg hk u (fun i x => (f :: fs)[i.1].eval x) hu
    have h2 := (h1.mono hL hlam (Nat.le_add_left H 1)).congr (G' := (AMTree.avg f fs).eval)
      (fun x => by
        rw [Fin.sum_univ_fun_getElem (f :: fs) (fun g => g.eval x)]
        simp [AMTree.eval, List.map_cons, List.sum_cons])
    exact ⟨_, by simpa only [AMTree.depth, hHdef, Nat.add_comm] using h2⟩
  case max =>
    intro f fs ihf ihfs hadm
    simp only [AMTree.admissible] at hadm
    obtain ⟨hlen, hf, hfs⟩ := hadm
    set H := (fs.map AMTree.depth).foldl Nat.max f.depth with hHdef
    have hP : ∀ g ∈ f :: fs, ∃ F, Good (L:ℝ) lam g.depth F g.eval := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ihf hf
      · exact ihfs g hg (hfs g hg)
    obtain ⟨u, hu⟩ := choose_children hL hlam (f :: fs) H (depth_le_node f fs) hP
    have hk : 0 < (f :: fs).length := by simp
    have hlogk : Real.log ((f :: fs).length : ℕ) ≤ (L:ℝ) * Real.log 2 := by
      have hk' : (0:ℝ) < ((f :: fs).length : ℕ) := by exact_mod_cast hk
      have : (((f :: fs).length : ℕ) : ℝ) ≤ (2:ℝ) ^ L := by
        have : (f :: fs).length ≤ 2 ^ L := by simpa using hlen
        exact_mod_cast this
      calc Real.log ((f :: fs).length : ℕ) ≤ Real.log ((2:ℝ) ^ L) := Real.log_le_log hk' this
        _ = L * Real.log 2 := by rw [Real.log_pow]
    have hmem : ∀ i : Fin (f :: fs).length, (f :: fs)[i.1] = f ∨ (f :: fs)[i.1] ∈ fs := by
      intro i; exact List.mem_cons.mp (List.getElem_mem _)
    have h1 := good_max lam u hk hlam hL hlogk (fun i x => (f :: fs)[i.1].eval x)
      (AMTree.max f fs).eval hu
      (by
        intro x i
        obtain ⟨g1, g2⟩ := foldl_max_ge (fs.map fun g => g.eval x) (f.eval x)
        simp only [AMTree.eval]
        rcases hmem i with h | h
        · rw [h]; exact g1
        · exact g2 _ (List.mem_map_of_mem h))
      (by
        intro x z hz
        simp only [AMTree.eval]
        apply foldl_max_le
        · have := hz ⟨0, hk⟩; simpa using this
        · intro b hb
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
          obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hg
          have := hz ⟨j + 1, by simp; omega⟩
          simpa [hjg] using this)
    refine ⟨Sf lam u, ?_⟩
    have e : (AMTree.max f fs).depth = H + 1 := by
      simp only [AMTree.depth, hHdef]; omega
    rw [e]; exact h1
end S61
end BQPNotInIP.OracleSep
open BQPNotInIP.OracleSep in
theorem solution {m d L : ℕ} (C : AMCircuit m d L)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ F : RVec m → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ConvexOn ℝ Set.univ F ∧
      (∀ x, 0 ≤ F x - C.eval x ∧ F x - C.eval x ≤ (d:ℝ)*L*Real.log 2/lam) ∧
      (∀ x, gradientL1 F x ≤ L) ∧
      (∀ x, hessianL1 F x ≤ 2*lam*d*(L:ℝ)^2) := by
  obtain ⟨F, hF⟩ := S61.tree_good L hlam C.tree C.admissible
  have hg := hF.mono (Nat.cast_nonneg L) hlam C.depth_le
  refine ⟨F, hg.smooth, hg.convex, fun x => ⟨?_, ?_⟩, hg.grad, hg.hess⟩
  · have := hg.lower x; simp only [AMCircuit.eval]; linarith
  · have := hg.upper x
    simp only [AMCircuit.eval]
    have e : (d:ℝ) * (L * Real.log 2 / lam) = (d:ℝ) * L * Real.log 2 / lam := by ring
    linarith
