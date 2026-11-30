-- Prove2me | Definitions.hex_58.hex_07.Def_NSP_U3b
-- name    : NSP_U3b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:17:46.923053+00:00
-- url     : https://prove2.me/theorems/5807e7c0-013c-5e64-9814-3dcb6ede7d39
-- title:
--   Exact feasibility and accuracy of the numerical Gaussian sample
-- statement:
--   Support library (part 3b). Proves that the penalized projected subgradient method with Slater repair returns an exactly feasible point of the lifted problem, within a polynomially small distance of the exact minimizer, and that the expected numerical sample is within $\varepsilon/64$ of the exact mixed-norm Gaussian center.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_33.hex_77.Def_NSP_U2

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

noncomputable def Bsg (P : NSI.SP) (dd θ nn : ℝ) : ℝ :=
  (4 * P.rho ^ 2 + P.step ^ 2 * P.K * (2 * dd * (dd * P.rho + θ + P.M * (nn + 2)) ^ 2)) /
    (2 * P.step * P.K)

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

theorem dV_add_left (x y z : Vec d) : dotV (x + y) z = dotV x z + dotV y z := by
  unfold dotV; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dV_add_right (x y z : Vec d) : dotV x (y + z) = dotV x y + dotV x z := by
  unfold dotV; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dV_sub_left (x y z : Vec d) : dotV (x - y) z = dotV x z - dotV y z := by
  unfold dotV; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem dV_sub_right (x y z : Vec d) : dotV x (y - z) = dotV x y - dotV x z := by
  unfold dotV; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem dV_smul_left (c : ℝ) (x y : Vec d) : dotV (c • x) y = c * dotV x y := by
  unfold dotV; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dV_smul_right (c : ℝ) (x y : Vec d) : dotV x (c • y) = c * dotV x y := by
  unfold dotV; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dV_comm (x y : Vec d) : dotV x y = dotV y x := by
  unfold dotV; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dV_self_nonneg (x : Vec d) : 0 ≤ dotV x x := by
  unfold dotV; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem cutVal_mix (C : ℕ → Vec d × ℝ) (i : ℕ) (t : ℝ) (p q : Vec d) :
    cutVal C i ((1 - t) • p + t • q) = (1 - t) * cutVal C i p + t * cutVal C i q := by
  unfold cutVal
  rw [dV_add_right, dV_smul_right, dV_smul_right]; ring

theorem foldl_max_ge (f : ℕ → ℝ) (l : List ℕ) (m : ℝ) :
    m ≤ l.foldl (fun m i => max m (f i)) m ∧ ∀ i ∈ l, f i ≤ l.foldl (fun m i => max m (f i)) m := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max m (f a))
    exact ⟨(le_max_left _ _).trans h1, (le_max_right _ _).trans h1, h2⟩

theorem foldl_max_le (f : ℕ → ℝ) (l : List ℕ) (m B : ℝ) (hm : m ≤ B) (hf : ∀ i ∈ l, f i ≤ B) :
    l.foldl (fun m i => max m (f i)) m ≤ B := by
  induction l generalizing m with
  | nil => simpa using hm
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hm (hf a (by simp))) (fun i hi => hf i (by simp [hi]))

theorem viol_ge (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d) :
    0 ≤ viol P n C h u v ∧ nrm 1 u - P.R1 ≤ viol P n C h u v ∧
    nrm P.b v - P.Rb ≤ viol P n C h u v ∧ nrm P.a (u + v) - 1 ≤ viol P n C h u v ∧
    ∀ i < n, cutVal C i (u + v) - h ≤ viol P n C h u v := by
  obtain ⟨h1, h2⟩ := foldl_max_ge (fun i => cutVal C i (u + v) - h) (List.range n)
    (max (max (max 0 (nrm 1 u - P.R1)) (nrm P.b v - P.Rb)) (nrm P.a (u + v) - 1))
  unfold viol
  refine ⟨le_trans ?_ h1, le_trans ?_ h1, le_trans ?_ h1, le_trans ?_ h1,
    fun i hi => h2 i (List.mem_range.2 hi)⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact le_max_right _ _

theorem posP_nonneg (x : ℝ) : 0 ≤ posP x := le_max_right _ _

theorem le_posP (x : ℝ) : x ≤ posP x := le_max_left _ _

theorem pen_nonneg (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d) :
    0 ≤ pen P n C h u v := by
  unfold pen
  have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) => posP_nonneg (cutVal C i (u + v) - h))
  linarith [posP_nonneg (nrm 1 u - P.R1), posP_nonneg (nrm P.b v - P.Rb),
    posP_nonneg (nrm P.a (u + v) - 1)]

theorem viol_le_pen (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d) :
    viol P n C h u v ≤ pen P n C h u v := by
  have h1 := posP_nonneg (nrm 1 u - P.R1)
  have h2 := posP_nonneg (nrm P.b v - P.Rb)
  have h3 := posP_nonneg (nrm P.a (u + v) - 1)
  have hS := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range n) =>
    posP_nonneg (cutVal C i (u + v) - h))
  have l1 := le_posP (nrm 1 u - P.R1)
  have l2 := le_posP (nrm P.b v - P.Rb)
  have l3 := le_posP (nrm P.a (u + v) - 1)
  unfold viol
  apply foldl_max_le
  · unfold pen
    refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;> linarith
  · intro i hi
    have hi' := List.mem_range.1 hi
    have := Finset.single_le_sum (f := fun i => posP (cutVal C i (u + v) - h))
      (fun j _ => posP_nonneg _) (Finset.mem_range.2 hi')
    have := le_posP (cutVal C i (u + v) - h)
    unfold pen
    linarith

theorem pen_eq_zero (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (u v : Vec d)
    (h1 : nrm 1 u ≤ P.R1) (h2 : nrm P.b v ≤ P.Rb) (h3 : nrm P.a (u + v) ≤ 1)
    (h4 : ∀ i < n, cutVal C i (u + v) ≤ h) : pen P n C h u v = 0 := by
  unfold pen posP
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  rw [Finset.sum_eq_zero]; · ring
  intro i hi
  exact max_eq_right (by linarith [h4 i (Finset.mem_range.1 hi)])

noncomputable def s0 (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : SGState d :=
  ⟨(slaterLift P Γ y).1, (slaterLift P Γ y).2, (slaterLift P Γ y).1, (slaterLift P Γ y).2,
    Phi P n C h g (slaterLift P Γ y).1 (slaterLift P Γ y).2⟩

noncomputable def sgIt (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) (k : ℕ) :
    SGState d :=
  (sgStep P n C h g)^[k] (s0 P n C h Γ y g)

noncomputable def Vf (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : ℝ :=
  viol P n C h (sgIt P n C h Γ y g P.K).bu (sgIt P n C h Γ y g P.K).bv

noncomputable def thR (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) : ℝ :=
  Vf P n C h Γ y g / (Vf P n C h Γ y g + P.sig)

noncomputable def mixW (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) :
    Vec d × Vec d :=
  ((1 - thR P n C h Γ y g) • (sgIt P n C h Γ y g P.K).bu +
      thR P n C h Γ y g • (slaterLift P Γ y).1,
    (1 - thR P n C h Γ y g) • (sgIt P n C h Γ y g P.K).bv +
      thR P n C h Γ y g • (slaterLift P Γ y).2)

theorem solveSample_eq (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) :
    solveSample P n C h Γ y g = (mixW P n C h Γ y g).1 + (mixW P n C h Γ y g).2 := rfl

theorem mix_le {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {p q : E} {c V σ : ℝ} (hV : 0 ≤ V) (hσ : 0 < σ) (hp : f p ≤ c + V) (hq : f q ≤ c - σ) :
    f ((1 - V / (V + σ)) • p + (V / (V + σ)) • q) ≤ c := by
  have hVs : 0 < V + σ := by linarith
  have ht0 : 0 ≤ V / (V + σ) := div_nonneg hV hVs.le
  have ht1 : V / (V + σ) ≤ 1 := (div_le_one hVs).2 (by linarith)
  have := hf.2 (Set.mem_univ p) (Set.mem_univ q) (by linarith : (0 : ℝ) ≤ 1 - V / (V + σ)) ht0
    (by ring)
  simp only [smul_eq_mul] at this
  have key : (1 - V / (V + σ)) * (c + V) + V / (V + σ) * (c - σ) = c := by
    field_simp; ring
  calc _ ≤ _ := this
    _ ≤ (1 - V / (V + σ)) * (c + V) + V / (V + σ) * (c - σ) := by
        gcongr
    _ = c := key

theorem convexOn_cut (C : ℕ → Vec d × ℝ) (i : ℕ) :
    ConvexOn ℝ Set.univ (fun x : Vec d => cutVal C i x) := by
  refine ⟨convex_univ, fun x _ z _ a b _ _ hab => ?_⟩
  have : a = 1 - b := by linarith
  subst this
  simp only [smul_eq_mul]
  rw [cutVal_mix]

theorem mixW_feasible (P : SP) (ha : 1 ≤ P.a) (hb : 1 ≤ P.b) (hsig : 0 < P.sig) (n : ℕ)
    (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) (hS : SlaterOK P n C h Γ y) :
    mixW P n C h Γ y g ∈ liftK P (levelK P n C h) := by
  obtain ⟨S1, S2, S3, S4⟩ := hS
  set s := sgIt P n C h Γ y g P.K
  obtain ⟨V0, V1, V2, V3, V4⟩ := viol_ge P n C h s.bu s.bv
  have hsum : (mixW P n C h Γ y g).1 + (mixW P n C h Γ y g).2 =
      (1 - thR P n C h Γ y g) • (s.bu + s.bv) +
        thR P n C h Γ y g • ((slaterLift P Γ y).1 + (slaterLift P Γ y).2) := by
    simp only [mixW, smul_add]; abel
  unfold thR Vf at hsum
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hsum]
    exact mix_le (nrm_convex ha) V0 hsig (by linarith) S3
  · intro i hi
    rw [hsum]
    exact mix_le (convexOn_cut C i) V0 hsig (by linarith [V4 i hi]) (S4 i hi)
  · show nrm 1 ((1 - thR P n C h Γ y g) • s.bu + thR P n C h Γ y g • (slaterLift P Γ y).1) ≤ P.R1
    unfold thR Vf
    exact mix_le (nrm_convex le_rfl) V0 hsig (by linarith) S1
  · show nrm P.b ((1 - thR P n C h Γ y g) • s.bv + thR P n C h Γ y g • (slaterLift P Γ y).2) ≤ P.Rb
    unfold thR Vf
    exact mix_le (nrm_convex hb) V0 hsig (by linarith) S2

end NSI.SOLVE

namespace NSI

variable {d : ℕ}

theorem solve_feasible (P : SP) (ha : 1 ≤ P.a) (hb : 1 ≤ P.b) (hsig : 0 < P.sig) (n : ℕ)
    (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) (hS : SlaterOK P n C h Γ y) :
    solveSample P n C h Γ y g ∈ levelK P n C h ∧
    ∃ w ∈ liftK P (levelK P n C h), solveSample P n C h Γ y g = w.1 + w.2 := by
  have hm := SOLVE.mixW_feasible P ha hb hsig n C h Γ y g hS
  exact ⟨hm.1, _, hm, rfl⟩

end NSI
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

theorem sgnR_mul_self (t : ℝ) : sgnR t * t = |t| := by
  unfold sgnR
  split_ifs with h1 h2
  · rw [abs_of_neg h1]; ring
  · rw [abs_of_pos h2]; ring
  · have : t = 0 := by linarith [not_lt.1 h1, not_lt.1 h2]
    subst this; simp

theorem abs_sgnR_le (t : ℝ) : |sgnR t| ≤ 1 := by
  unfold sgnR; split_ifs <;> norm_num

theorem sgnR_mul_le (t s : ℝ) : sgnR t * s ≤ |s| := by
  have := abs_sgnR_le t
  calc sgnR t * s ≤ |sgnR t * s| := le_abs_self _
    _ = |sgnR t| * |s| := abs_mul _ _
    _ ≤ 1 * |s| := by gcongr
    _ = |s| := one_mul _

theorem abs_sgnR_mul (t : ℝ) {e : ℝ} (he : 0 < e) : |sgnR t * |t| ^ e| = |t| ^ e := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) e)]
  by_cases ht : t = 0
  · subst ht; simp [Real.zero_rpow he.ne']
  · have : |sgnR t| = 1 := by
      unfold sgnR
      rcases lt_or_gt_of_ne ht with h | h
      · simp [h]
      · simp [h, not_lt.2 h.le]
    rw [this, one_mul]

theorem rpow_sub_one_mul (t : ℝ) (ht : 0 ≤ t) {e : ℝ} (he : 1 < e) : t ^ (e - 1) * t = t ^ e := by
  rcases ht.eq_or_lt with h | h
  · subst h; rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]; ring
  · rw [Real.rpow_sub_one h.ne']; field_simp

theorem powSum_nonneg' (e : ℝ) (x : Vec d) : 0 ≤ powSum e x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem nrm_rpow {e : ℝ} (he : e ≠ 0) (x : Vec d) : nrm e x ^ e = powSum e x := by
  unfold nrm; rw [one_div]; exact Real.rpow_inv_rpow (powSum_nonneg' e x) he

theorem nrm_one_eq (x : Vec d) : nrm 1 x = ∑ i, |x i| := by
  unfold nrm powSum; simp

theorem dV_sgn_self (x : Vec d) : dotV (fun k => sgnR (x k)) x = nrm 1 x := by
  rw [nrm_one_eq]; unfold dotV
  exact Finset.sum_congr rfl fun k _ => sgnR_mul_self _

theorem dV_sgn_le (x x' : Vec d) : dotV (fun k => sgnR (x k)) x' ≤ nrm 1 x' := by
  rw [nrm_one_eq]; unfold dotV
  exact Finset.sum_le_sum fun k _ => sgnR_mul_le _ _

theorem gradNorm_one (x : Vec d) : gradNorm 1 x = fun k => sgnR (x k) := by
  funext k; unfold gradNorm; simp

theorem dV_gradNorm_self {e : ℝ} (he : 1 ≤ e) (x : Vec d) : dotV (gradNorm e x) x = nrm e x := by
  rcases he.eq_or_lt with h | h
  · subst h; rw [gradNorm_one, dV_sgn_self]
  by_cases hx : x = 0
  · subst hx
    rw [nrm_zero (by linarith)]
    unfold dotV; simp
  have hN : 0 < nrm e x := lt_of_le_of_ne (nrm_nonneg e x)
    (fun h0 => hx ((nrm_eq_zero (by linarith) x).1 h0.symm))
  have hNe : 0 < nrm e x ^ (e - 1) := Real.rpow_pos_of_pos hN _
  unfold dotV gradNorm
  have : ∀ k, sgnR (x k) * |x k| ^ (e - 1) / nrm e x ^ (e - 1) * x k =
      |x k| ^ e / nrm e x ^ (e - 1) := by
    intro k
    rw [div_mul_eq_mul_div, mul_assoc, mul_comm (|x k| ^ (e - 1)), ← mul_assoc, sgnR_mul_self,
      mul_comm, rpow_sub_one_mul _ (abs_nonneg _) h]
  simp_rw [this, ← Finset.sum_div]
  have h2 : ∑ k, |x k| ^ e = nrm e x ^ e := (nrm_rpow (by linarith) x).symm
  rw [h2, Real.rpow_sub_one hN.ne']
  field_simp

theorem dV_gradNorm_le {e : ℝ} (he : 1 ≤ e) (x x' : Vec d) : dotV (gradNorm e x) x' ≤ nrm e x' := by
  rcases he.eq_or_lt with h | h
  · subst h; rw [gradNorm_one]; exact dV_sgn_le x x'
  by_cases hx : x = 0
  · subst hx
    have : gradNorm e (0 : Vec d) = 0 := by
      funext k; unfold gradNorm sgnR; simp
    rw [this]; unfold dotV; simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact nrm_nonneg _ _
  have hN : 0 < nrm e x := lt_of_le_of_ne (nrm_nonneg e x)
    (fun h0 => hx ((nrm_eq_zero (by linarith) x).1 h0.symm))
  have hNe : 0 < nrm e x ^ (e - 1) := Real.rpow_pos_of_pos hN _
  set w : Vec d := fun k => sgnR (x k) * |x k| ^ (e - 1)
  have hg : gradNorm e x = fun k => w k / nrm e x ^ (e - 1) := rfl
  have hc : e.HolderConjugate (e / (e - 1)) := (Real.holderConjugate_iff_eq_conjExponent h).2 rfl
  have hH := Real.inner_le_Lp_mul_Lq Finset.univ x' w hc
  have he1 : 0 < e - 1 := by linarith
  have hw : ∀ k, |w k| ^ (e / (e - 1)) = |x k| ^ e := by
    intro k
    simp only [w]
    rw [abs_sgnR_mul _ he1, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; field_simp
  simp_rw [hw] at hH
  have h2 : ∑ k, |x k| ^ e = nrm e x ^ e := (nrm_rpow (by linarith) x).symm
  rw [h2, ← Real.rpow_mul hN.le] at hH
  have h3 : e * (1 / (e / (e - 1))) = e - 1 := by field_simp
  rw [h3] at hH
  have h4 : (∑ i, |x' i| ^ e) ^ (1 / e) = nrm e x' := rfl
  rw [h4] at hH
  rw [hg]
  unfold dotV
  have : ∑ k, w k / nrm e x ^ (e - 1) * x' k = (∑ k, x' k * w k) / nrm e x ^ (e - 1) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, div_le_iff₀ hNe]
  linarith

theorem abs_gradNorm_le {e : ℝ} (he : 1 ≤ e) (x : Vec d) (k : Fin d) : |gradNorm e x k| ≤ 1 := by
  unfold gradNorm
  rw [abs_div, abs_mul]
  have h1 := abs_sgnR_le (x k)
  have h2 : |x k| ^ (e - 1) ≤ nrm e x ^ (e - 1) :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_le_nrm (by linarith) x k) (by linarith)
  have h3 : 0 ≤ |x k| ^ (e - 1) := Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg h3, abs_of_nonneg (Real.rpow_nonneg (nrm_nonneg _ _) _)]
  apply div_le_one_of_le₀ _ (Real.rpow_nonneg (nrm_nonneg _ _) _)
  calc |sgnR (x k)| * |x k| ^ (e - 1) ≤ 1 * |x k| ^ (e - 1) := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h2

theorem abs_gradHalfSq_le {e : ℝ} (he1 : 1 < e) (x : Vec d) (k : Fin d) :
    |gradHalfSq e x k| ≤ nrm e x := by
  unfold gradHalfSq
  have hN := nrm_nonneg e x
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hN _),
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h1 := abs_sgnR_le (x k)
  have h2 : |x k| ^ (e - 1) ≤ nrm e x ^ (e - 1) :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_le_nrm (by linarith) x k) (by linarith)
  have h3 : 0 ≤ |x k| ^ (e - 1) := Real.rpow_nonneg (abs_nonneg _) _
  calc nrm e x ^ (2 - e) * (|sgnR (x k)| * |x k| ^ (e - 1))
      ≤ nrm e x ^ (2 - e) * (1 * nrm e x ^ (e - 1)) := by gcongr
    _ = nrm e x := by
      rw [one_mul, ← Real.rpow_add' hN (by norm_num)]
      norm_num

theorem posP_sub (A A' L c : ℝ) (h : A + L ≤ A') :
    posP (A - c) + ind (0 < A - c) * L ≤ posP (A' - c) := by
  unfold ind posP
  split_ifs with hp
  · rw [max_eq_left hp.le]; linarith [le_max_left (A' - c) 0]
  · rw [max_eq_right (not_lt.1 hp)]; simp

theorem dV_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec d) (z : Vec d) :
    dotV (∑ i ∈ s, f i) z = ∑ i ∈ s, dotV (f i) z := by
  unfold dotV
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem subgrad_fst (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g u v : Vec d) :
    (subgrad P n C h g u v).1 = P.mu • gradHalfSq P.s u - P.eta • g +
      P.M • (ind (0 < nrm 1 u - P.R1) • (fun k => sgnR (u k)) +
        ind (0 < nrm P.a (u + v) - 1) • gradNorm P.a (u + v) +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) • (C i).1) := by
  funext k
  simp [subgrad, Finset.sum_apply]
  ring

theorem subgrad_snd (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g u v : Vec d) :
    (subgrad P n C h g u v).2 = gradHalfSq P.b v +
      P.M • (ind (0 < nrm P.b v - P.Rb) • gradNorm P.b v +
        ind (0 < nrm P.a (u + v) - 1) • gradNorm P.a (u + v) +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) • (C i).1) := by
  funext k
  simp [subgrad, Finset.sum_apply]
  ring

theorem Phi_subgrad (P : SP) (ha : 1 ≤ P.a) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s)
    (hs2 : P.s ≤ 2) (hmu : 0 ≤ P.mu) (hM : 0 ≤ P.M) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ)
    (g u v u' v' : Vec d) :
    Phi P n C h g u v + dotV (subgrad P n C h g u v).1 (u' - u) +
      dotV (subgrad P n C h g u v).2 (v' - v) ≤ Phi P n C h g u' v' := by
  set x := u + v
  set Δu := u' - u
  set Δv := v' - v
  have hx' : u' + v' = x + (Δu + Δv) := by simp only [x, Δu, Δv]; abel

  have F1 := halfsq_strong hb1 hb2 v v'
  have F2 := halfsq_strong hs1 hs2 u u'
  have F1' : nrm P.b v ^ 2 / 2 + dotV (gradHalfSq P.b v) Δv ≤ nrm P.b v' ^ 2 / 2 := by
    have := sq_nonneg (nrm P.b (v' - v))
    have : 0 ≤ (P.b - 1) / 2 * nrm P.b (v' - v) ^ 2 := by positivity
    linarith
  have F2' : P.mu / 2 * nrm P.s u ^ 2 + P.mu * dotV (gradHalfSq P.s u) Δu ≤
      P.mu / 2 * nrm P.s u' ^ 2 := by
    have : 0 ≤ (P.s - 1) / 2 * nrm P.s (u' - u) ^ 2 := by
      have := sq_nonneg (nrm P.s (u' - u)); have : 0 ≤ P.s - 1 := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left (show nrm P.s u ^ 2 / 2 + dotV (gradHalfSq P.s u) Δu ≤
      nrm P.s u' ^ 2 / 2 by linarith) hmu
    linarith
  have Flin : dotV g u' = dotV g u + dotV g Δu := by
    simp only [Δu, dV_sub_right]; ring

  have P1 := posP_sub (nrm 1 u) (nrm 1 u') (dotV (fun k => sgnR (u k)) Δu) P.R1
    (by
      have h1 := dV_sgn_le u u'
      have h2 : dotV (fun k => sgnR (u k)) Δu = dotV (fun k => sgnR (u k)) u' - nrm 1 u := by
        simp only [Δu, dV_sub_right, dV_sgn_self]
      linarith)
  have P2 := posP_sub (nrm P.b v) (nrm P.b v') (dotV (gradNorm P.b v) Δv) P.Rb
    (by
      have h1 := dV_gradNorm_le hb1.le v v'
      have h2 : dotV (gradNorm P.b v) Δv = dotV (gradNorm P.b v) v' - nrm P.b v := by
        simp only [Δv, dV_sub_right, dV_gradNorm_self hb1.le]
      linarith)
  have P3 := posP_sub (nrm P.a x) (nrm P.a (u' + v'))
    (dotV (gradNorm P.a x) Δu + dotV (gradNorm P.a x) Δv) 1
    (by
      have h1 := dV_gradNorm_le ha x (u' + v')
      have h2 : dotV (gradNorm P.a x) (u' + v') =
          nrm P.a x + (dotV (gradNorm P.a x) Δu + dotV (gradNorm P.a x) Δv) := by
        rw [hx', dV_add_right, dV_gradNorm_self ha, dV_add_right]
      linarith)
  have P4 : ∑ i ∈ Finset.range n, (posP (cutVal C i x - h) + ind (0 < cutVal C i x - h) *
      (dotV (C i).1 Δu + dotV (C i).1 Δv)) ≤
      ∑ i ∈ Finset.range n, posP (cutVal C i (u' + v') - h) := by
    refine Finset.sum_le_sum fun i _ => posP_sub _ _ _ _ ?_
    have h2 : dotV (C i).1 (u' + v') = dotV (C i).1 x + (dotV (C i).1 Δu + dotV (C i).1 Δv) := by
      rw [hx']; simp only [dV_add_right]
    unfold cutVal; linarith
  rw [Finset.sum_add_distrib] at P4
  have hpen : pen P n C h u v + (ind (0 < nrm 1 u - P.R1) * dotV (fun k => sgnR (u k)) Δu +
      ind (0 < nrm P.b v - P.Rb) * dotV (gradNorm P.b v) Δv +
      ind (0 < nrm P.a x - 1) * (dotV (gradNorm P.a x) Δu + dotV (gradNorm P.a x) Δv) +
      ∑ i ∈ Finset.range n, ind (0 < cutVal C i x - h) * (dotV (C i).1 Δu + dotV (C i).1 Δv))
      ≤ pen P n C h u' v' := by
    unfold pen; linarith
  have hpenM := mul_le_mul_of_nonneg_left hpen hM

  have hdot : dotV (subgrad P n C h g u v).1 Δu + dotV (subgrad P n C h g u v).2 Δv =
      P.mu * dotV (gradHalfSq P.s u) Δu - P.eta * dotV g Δu + dotV (gradHalfSq P.b v) Δv +
      P.M * (ind (0 < nrm 1 u - P.R1) * dotV (fun k => sgnR (u k)) Δu +
        ind (0 < nrm P.b v - P.Rb) * dotV (gradNorm P.b v) Δv +
        ind (0 < nrm P.a x - 1) * (dotV (gradNorm P.a x) Δu + dotV (gradNorm P.a x) Δv) +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i x - h) * (dotV (C i).1 Δu + dotV (C i).1 Δv)) := by
    rw [subgrad_fst, subgrad_snd]
    simp only [dV_add_left, dV_sub_left, dV_smul_left, dV_sum_left, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    ring
  unfold Phi Fobj
  rw [Flin]
  linarith

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

noncomputable def E2 (u v : Vec d) : ℝ := dotV u u + dotV v v

theorem E2_nonneg (u v : Vec d) : 0 ≤ E2 u v := by
  unfold E2; linarith [dV_self_nonneg u, dV_self_nonneg v]

theorem cs_pair (z1 z2 w1 w2 : Vec d) :
    (dotV z1 w1 + dotV z2 w2) ^ 2 ≤ E2 z1 z2 * E2 w1 w2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Sum.elim z1 z2) (Sum.elim w1 w2)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  unfold E2 dotV
  simpa [sq] using this

theorem E2_sub (a1 a2 b1 b2 : Vec d) :
    E2 (a1 - b1) (a2 - b2) = E2 a1 a2 - 2 * (dotV a1 b1 + dotV a2 b2) + E2 b1 b2 := by
  unfold E2
  simp only [dV_sub_left, dV_sub_right, dV_comm b1 a1, dV_comm b2 a2]; ring

theorem E2_smul (c : ℝ) (u v : Vec d) : E2 (c • u) (c • v) = c ^ 2 * E2 u v := by
  unfold E2; simp only [dV_smul_left, dV_smul_right]; ring

theorem E2_sub_smul (a1 a2 x1 x2 : Vec d) (t : ℝ) :
    E2 (a1 - t • x1) (a2 - t • x2) =
      E2 a1 a2 - 2 * t * (dotV x1 a1 + dotV x2 a2) + t ^ 2 * E2 x1 x2 := by
  rw [E2_sub, E2_smul]
  simp only [dV_smul_right, dV_comm a1 x1, dV_comm a2 x2]; ring

theorem projB_in {ρ : ℝ} (hρ : 0 ≤ ρ) (u v : Vec d) :
    E2 (projB ρ u v).1 (projB ρ u v).2 ≤ ρ ^ 2 := by
  unfold projB
  simp only
  split_ifs with h
  · simp only
    have hr : 0 < dotV u u + dotV v v := lt_of_le_of_lt (sq_nonneg ρ) h
    rw [E2_smul, div_pow, Real.sq_sqrt hr.le]
    unfold E2
    rw [div_mul_cancel₀ _ hr.ne']
  · exact not_lt.1 h

theorem projB_nonexp {ρ : ℝ} (hρ : 0 ≤ ρ) (u v w1 w2 : Vec d) (hw : E2 w1 w2 ≤ ρ ^ 2) :
    E2 ((projB ρ u v).1 - w1) ((projB ρ u v).2 - w2) ≤ E2 (u - w1) (v - w2) := by
  unfold projB
  simp only
  split_ifs with h
  · simp only
    set r2 := dotV u u + dotV v v
    have hr : 0 < r2 := lt_of_le_of_lt (sq_nonneg ρ) h
    set S := Real.sqrt r2
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hS2 : S ^ 2 = r2 := Real.sq_sqrt hr.le
    have hSρ : ρ < S := by
      by_contra hc
      have : S ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hS (not_lt.1 hc) 2
      linarith
    have hSpos : 0 < S := lt_of_le_of_lt hρ hSρ
    set p := dotV u w1 + dotV v w2
    have hcs := cs_pair u v w1 w2
    have hE : E2 u v = S ^ 2 := by rw [hS2]; rfl
    have hp : p ≤ S * ρ := by
      have h1 : p ^ 2 ≤ (S * ρ) ^ 2 := by
        rw [mul_pow, ← hE]
        exact hcs.trans (mul_le_mul_of_nonneg_left hw (E2_nonneg _ _))
      exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2
    rw [E2_sub, E2_sub, E2_smul, hE]
    simp only [dV_smul_left]
    have hc : ρ / S * S = ρ := div_mul_cancel₀ _ hSpos.ne'
    have key : (ρ / S) ^ 2 * S ^ 2 - 2 * (ρ / S * dotV u w1 + ρ / S * dotV v w2) ≤
        S ^ 2 - 2 * p := by
      have e1 : (ρ / S) ^ 2 * S ^ 2 = ρ ^ 2 := by rw [← mul_pow, hc]
      have e2 : ρ / S * dotV u w1 + ρ / S * dotV v w2 = ρ / S * p := by ring
      rw [e1, e2]
      have hc1 : 0 ≤ 1 - ρ / S := by
        rw [sub_nonneg, div_le_one hSpos]; exact hSρ.le
      have : (1 - ρ / S) * p ≤ (1 - ρ / S) * (S * ρ) := mul_le_mul_of_nonneg_left hp hc1
      have e3 : (1 - ρ / S) * (S * ρ) = S * ρ - ρ * ρ := by
        rw [sub_mul, one_mul, ← mul_assoc, mul_comm (ρ / S) S, mul_div_cancel₀ _ hSpos.ne']
      nlinarith [sq_nonneg (S - ρ)]
    linarith
  · exact le_rfl

theorem abs_ind_le (p : Prop) [Decidable p] : |ind p| ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_nonneg (p : Prop) [Decidable p] : 0 ≤ ind p := by
  unfold ind; split_ifs <;> norm_num

theorem coord_le_of_E2 {u v : Vec d} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : E2 u v ≤ ρ ^ 2) (k : Fin d) :
    |u k| ≤ ρ ∧ |v k| ≤ ρ := by
  have hu : u k ^ 2 ≤ dotV u u := by
    unfold dotV
    rw [sq]
    exact Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have hv : v k ^ 2 ≤ dotV v v := by
    unfold dotV
    rw [sq]
    exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  unfold E2 at h
  constructor
  · exact (sq_le_sq₀ (abs_nonneg _) hρ).1 (by rw [sq_abs]; linarith [dV_self_nonneg v])
  · exact (sq_le_sq₀ (abs_nonneg _) hρ).1 (by rw [sq_abs]; linarith [dV_self_nonneg u])

theorem nrm_one_le_of_coord {u : Vec d} {ρ : ℝ} (h : ∀ k, |u k| ≤ ρ) : nrm 1 u ≤ d * ρ := by
  rw [nrm_one_eq]
  calc ∑ i, |u i| ≤ ∑ _i : Fin d, ρ := Finset.sum_le_sum fun i _ => h i
    _ = d * ρ := by simp

theorem sum_ind_le (n : ℕ) (C : ℕ → Vec d × ℝ) (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (k : Fin d) :
    |∑ i ∈ Finset.range n, f i * (C i).1 k| ≤ n := by
  calc |∑ i ∈ Finset.range n, f i * (C i).1 k| ≤ ∑ i ∈ Finset.range n, |f i * (C i).1 k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        have := hC i (Finset.mem_range.1 hi) k
        calc |f i| * |(C i).1 k| ≤ 1 * 1 := by gcongr; exact hf i
          _ = 1 := by ring
    _ = n := by simp

theorem dV_self_le (x : Vec d) (c : ℝ) (h : ∀ k, |x k| ≤ c) : dotV x x ≤ d * c ^ 2 := by
  unfold dotV
  calc ∑ i, x i * x i ≤ ∑ _i : Fin d, c ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * c ^ 2 := by simp

structure Hyp (P : SP) : Prop where
  ha : 1 ≤ P.a
  hab : P.a ≤ P.b
  hb1 : 1 < P.b
  hb2 : P.b ≤ 2
  hs1 : 1 < P.s
  hs2 : P.s ≤ 2
  hmu0 : 0 < P.mu
  hmu1 : P.mu ≤ 1
  heta0 : 0 ≤ P.eta
  heta1 : P.eta ≤ 1
  hR1 : 0 ≤ P.R1
  hRb : 0 ≤ P.Rb
  hrho : P.R1 ^ 2 + P.Rb ^ 2 ≤ P.rho ^ 2
  hrho0 : 0 ≤ P.rho
  hsig : 0 < P.sig
  hstep : 0 < P.step
  hK : 0 < P.K
  hM0 : 0 ≤ P.M

theorem subgrad_bound (P : SP) (H : Hyp P) (n : ℕ) (C : ℕ → Vec d × ℝ)
    (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1) (h θ : ℝ) (g u v : Vec d) (hg : supAbs g ≤ θ)
    (huv : E2 u v ≤ P.rho ^ 2) :
    E2 (subgrad P n C h g u v).1 (subgrad P n C h g u v).2 ≤
      2 * d * (d * P.rho + θ + P.M * (n + 2)) ^ 2 := by
  have hco := coord_le_of_E2 H.hrho0 huv
  have hu1 : nrm 1 u ≤ d * P.rho := nrm_one_le_of_coord fun k => (hco k).1
  have hv1 : nrm 1 v ≤ d * P.rho := nrm_one_le_of_coord fun k => (hco k).2
  have hsu : nrm P.s u ≤ d * P.rho := (nrm_anti le_rfl H.hs1.le u).trans hu1
  have hbv : nrm P.b v ≤ d * P.rho := (nrm_anti le_rfl H.hb1.le v).trans hv1
  have hθ : 0 ≤ θ := (supAbs_nonneg g).trans hg
  have hM := H.hM0
  set c0 := d * P.rho + θ + P.M * (n + 2)
  have hsum := sum_ind_le n C hC (fun i => ind (0 < cutVal C i (u + v) - h))
    (fun i => abs_ind_le _)
  have h1 : ∀ k, |(subgrad P n C h g u v).1 k| ≤ c0 := by
    intro k
    simp only [subgrad]
    have a1 : |P.mu * gradHalfSq P.s u k| ≤ d * P.rho := by
      rw [abs_mul, abs_of_pos H.hmu0]
      calc P.mu * |gradHalfSq P.s u k| ≤ 1 * nrm P.s u :=
            mul_le_mul H.hmu1 (abs_gradHalfSq_le H.hs1 u k) (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hsu
    have a2 : |P.eta * g k| ≤ θ := by
      rw [abs_mul, abs_of_nonneg H.heta0]
      calc P.eta * |g k| ≤ 1 * θ :=
            mul_le_mul H.heta1 ((abs_le_supAbs g k).trans hg) (abs_nonneg _) zero_le_one
        _ = θ := one_mul _
    have a3 : |ind (0 < nrm 1 u - P.R1) * sgnR (u k) +
        ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) * (C i).1 k| ≤ n + 2 := by
      have b1 : |ind (0 < nrm 1 u - P.R1) * sgnR (u k)| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 := mul_le_mul (abs_ind_le _) (abs_sgnR_le _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      have b2 : |ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 :=
              mul_le_mul (abs_ind_le _) (abs_gradNorm_le H.ha _ k) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      have := hsum k
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ |ind (0 < nrm 1 u - P.R1) * sgnR (u k)| +
            |ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k| + n := by
          gcongr; exact abs_add_le _ _
        _ ≤ n + 2 := by linarith
    have a4 : |P.M * (ind (0 < nrm 1 u - P.R1) * sgnR (u k) +
        ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) * (C i).1 k)| ≤ P.M * (n + 2) := by
      rw [abs_mul, abs_of_nonneg hM]; exact mul_le_mul_of_nonneg_left a3 hM
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ |P.mu * gradHalfSq P.s u k| + |P.eta * g k| + _ := by gcongr; exact abs_sub _ _
      _ ≤ c0 := by linarith
  have h2 : ∀ k, |(subgrad P n C h g u v).2 k| ≤ c0 := by
    intro k
    simp only [subgrad]
    have a1 : |gradHalfSq P.b v k| ≤ d * P.rho := (abs_gradHalfSq_le H.hb1 v k).trans hbv
    have a3 : |ind (0 < nrm P.b v - P.Rb) * gradNorm P.b v k +
        ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) * (C i).1 k| ≤ n + 2 := by
      have b1 : |ind (0 < nrm P.b v - P.Rb) * gradNorm P.b v k| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 :=
              mul_le_mul (abs_ind_le _) (abs_gradNorm_le H.hb1.le _ k) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      have b2 : |ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k| ≤ 1 := by
        rw [abs_mul]
        calc _ ≤ 1 * 1 :=
              mul_le_mul (abs_ind_le _) (abs_gradNorm_le H.ha _ k) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      have := hsum k
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ |ind (0 < nrm P.b v - P.Rb) * gradNorm P.b v k| +
            |ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k| + n := by
          gcongr; exact abs_add_le _ _
        _ ≤ n + 2 := by linarith
    have a4 : |P.M * (ind (0 < nrm P.b v - P.Rb) * gradNorm P.b v k +
        ind (0 < nrm P.a (u + v) - 1) * gradNorm P.a (u + v) k +
        ∑ i ∈ Finset.range n, ind (0 < cutVal C i (u + v) - h) * (C i).1 k)| ≤ P.M * (n + 2) := by
      rw [abs_mul, abs_of_nonneg hM]; exact mul_le_mul_of_nonneg_left a3 hM
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ c0 := by linarith
  have e1 := dV_self_le _ c0 h1
  have e2 := dV_self_le _ c0 h2
  unfold E2
  linarith

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

theorem sgIt_succ (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d) (k : ℕ) :
    sgIt P n C h Γ y g (k + 1) = sgStep P n C h g (sgIt P n C h Γ y g k) := by
  unfold sgIt; rw [Function.iterate_succ_apply']

theorem sgStep_lt (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d)
    (hlt : Phi P n C h g s.u s.v < s.bval) :
    (sgStep P n C h g s).bu = s.u ∧ (sgStep P n C h g s).bv = s.v ∧
      (sgStep P n C h g s).bval = Phi P n C h g s.u s.v := by
  simp [sgStep, hlt]

theorem sgStep_ge (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d)
    (hge : ¬ Phi P n C h g s.u s.v < s.bval) :
    (sgStep P n C h g s).bu = s.bu ∧ (sgStep P n C h g s).bv = s.bv ∧
      (sgStep P n C h g s).bval = s.bval := by
  simp [sgStep, hge]

theorem sgStep_uv (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) (g : Vec d) (s : SGState d) :
    ((sgStep P n C h g s).u, (sgStep P n C h g s).v) =
      projB P.rho (s.u - P.step • (subgrad P n C h g s.u s.v).1)
        (s.v - P.step • (subgrad P n C h g s.u s.v).2) := rfl

theorem sg_inv (P : SP) (H : Hyp P) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y g : Vec d)
    (hw0 : E2 (slaterLift P Γ y).1 (slaterLift P Γ y).2 ≤ P.rho ^ 2) (k : ℕ) :
    E2 (sgIt P n C h Γ y g k).u (sgIt P n C h Γ y g k).v ≤ P.rho ^ 2 ∧
    E2 (sgIt P n C h Γ y g k).bu (sgIt P n C h Γ y g k).bv ≤ P.rho ^ 2 ∧
    (sgIt P n C h Γ y g k).bval =
      Phi P n C h g (sgIt P n C h Γ y g k).bu (sgIt P n C h Γ y g k).bv ∧
    ∀ j < k, (sgIt P n C h Γ y g k).bval ≤
      Phi P n C h g (sgIt P n C h Γ y g j).u (sgIt P n C h Γ y g j).v := by
  induction k with
  | zero => exact ⟨hw0, hw0, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    set s := sgIt P n C h Γ y g k
    rw [sgIt_succ]
    have hu : E2 (sgStep P n C h g s).u (sgStep P n C h g s).v ≤ P.rho ^ 2 := by
      have := sgStep_uv P n C h g s
      have h1 : (sgStep P n C h g s).u = (projB P.rho (s.u - P.step • (subgrad P n C h g s.u s.v).1)
          (s.v - P.step • (subgrad P n C h g s.u s.v).2)).1 := by rw [← this]
      have h2 : (sgStep P n C h g s).v = (projB P.rho (s.u - P.step • (subgrad P n C h g s.u s.v).1)
          (s.v - P.step • (subgrad P n C h g s.u s.v).2)).2 := by rw [← this]
      rw [h1, h2]; exact projB_in H.hrho0 _ _
    by_cases hlt : Phi P n C h g s.u s.v < s.bval
    · obtain ⟨b1, b2, b3⟩ := sgStep_lt P n C h g s hlt
      refine ⟨hu, by rw [b1, b2]; exact i1, by rw [b1, b2, b3], fun j hj => ?_⟩
      rw [b3]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact hlt.le.trans (i4 j hj)
      · subst hj; exact le_rfl
    · obtain ⟨b1, b2, b3⟩ := sgStep_ge P n C h g s hlt
      refine ⟨hu, by rw [b1, b2]; exact i2, by rw [b1, b2, b3]; exact i3, fun j hj => ?_⟩
      rw [b3]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact i4 j hj
      · subst hj; exact not_lt.1 hlt

theorem sg_descent (P : SP) (H : Hyp P) (n : ℕ) (C : ℕ → Vec d × ℝ)
    (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1) (h θ : ℝ) (g : Vec d) (hg : supAbs g ≤ θ)
    (s : SGState d) (hs : E2 s.u s.v ≤ P.rho ^ 2) (ws : Vec d × Vec d)
    (hws : E2 ws.1 ws.2 ≤ P.rho ^ 2) :
    E2 ((sgStep P n C h g s).u - ws.1) ((sgStep P n C h g s).v - ws.2) ≤
      E2 (s.u - ws.1) (s.v - ws.2) -
        2 * P.step * (Phi P n C h g s.u s.v - Phi P n C h g ws.1 ws.2) +
        P.step ^ 2 * (2 * d * (d * P.rho + θ + P.M * (n + 2)) ^ 2) := by
  have huv := sgStep_uv P n C h g s
  set ξ := subgrad P n C h g s.u s.v
  have h1 : (sgStep P n C h g s).u = (projB P.rho (s.u - P.step • ξ.1) (s.v - P.step • ξ.2)).1 := by
    rw [← huv]
  have h2 : (sgStep P n C h g s).v = (projB P.rho (s.u - P.step • ξ.1) (s.v - P.step • ξ.2)).2 := by
    rw [← huv]
  rw [h1, h2]
  refine (projB_nonexp H.hrho0 _ _ _ _ hws).trans ?_
  rw [sub_right_comm s.u, sub_right_comm s.v, E2_sub_smul]
  have hsg := Phi_subgrad P H.ha H.hb1 H.hb2 H.hs1 H.hs2 H.hmu0.le H.hM0 n C h g s.u s.v ws.1 ws.2
  have hb := subgrad_bound P H n C hC h θ g s.u s.v hg hs
  have e1 : dotV ξ.1 (ws.1 - s.u) = - dotV ξ.1 (s.u - ws.1) := by
    simp only [dV_sub_right]; ring
  have e2 : dotV ξ.2 (ws.2 - s.v) = - dotV ξ.2 (s.v - ws.2) := by
    simp only [dV_sub_right]; ring
  rw [e1, e2] at hsg
  have hst := H.hstep
  have : P.step ^ 2 * E2 ξ.1 ξ.2 ≤
      P.step ^ 2 * (2 * d * (d * P.rho + θ + P.M * (n + 2)) ^ 2) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have : 2 * P.step * (Phi P n C h g s.u s.v - Phi P n C h g ws.1 ws.2) ≤
      2 * P.step * (dotV ξ.1 (s.u - ws.1) + dotV ξ.2 (s.v - ws.2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem E2_dist_le (a1 a2 b1 b2 : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : E2 a1 a2 ≤ ρ ^ 2)
    (hb : E2 b1 b2 ≤ ρ ^ 2) : E2 (a1 - b1) (a2 - b2) ≤ 4 * ρ ^ 2 := by
  rw [E2_sub]
  have hcs := cs_pair a1 a2 b1 b2
  have : (dotV a1 b1 + dotV a2 b2) ^ 2 ≤ (ρ ^ 2) ^ 2 := by
    refine hcs.trans ?_
    rw [sq]
    exact mul_le_mul ha hb (E2_nonneg _ _) (by positivity)
  have := (abs_le_of_sq_le_sq' this (by positivity)).1
  linarith

theorem sg_bound (P : SP) (H : Hyp P) (n : ℕ) (C : ℕ → Vec d × ℝ)
    (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1) (h Γ θ : ℝ) (y g : Vec d) (hg : supAbs g ≤ θ)
    (hw0 : E2 (slaterLift P Γ y).1 (slaterLift P Γ y).2 ≤ P.rho ^ 2) (ws : Vec d × Vec d)
    (hws : E2 ws.1 ws.2 ≤ P.rho ^ 2) :
    (sgIt P n C h Γ y g P.K).bval - Phi P n C h g ws.1 ws.2 ≤ Bsg P d θ n := by
  set Λ2 := 2 * (d : ℝ) * (d * P.rho + θ + P.M * (n + 2)) ^ 2
  set Ps := Phi P n C h g ws.1 ws.2
  set Ph : ℕ → ℝ := fun j => Phi P n C h g (sgIt P n C h Γ y g j).u (sgIt P n C h Γ y g j).v
  set D : ℕ → ℝ := fun j => E2 ((sgIt P n C h Γ y g j).u - ws.1) ((sgIt P n C h Γ y g j).v - ws.2)
  have tele : ∀ k, D k + 2 * P.step * ∑ j ∈ Finset.range k, (Ph j - Ps) ≤
      D 0 + k * (P.step ^ 2 * Λ2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := sg_descent P H n C hC h θ g hg (sgIt P n C h Γ y g k)
        (sg_inv P H n C h Γ y g hw0 k).1 ws hws
      rw [← sgIt_succ] at hd
      simp only [D, Ph] at hd ih ⊢
      rw [Finset.sum_range_succ]
      push_cast
      nlinarith
  have hK := tele P.K
  have hDK : 0 ≤ D P.K := E2_nonneg _ _
  have hD0 : D 0 ≤ 4 * P.rho ^ 2 :=
    E2_dist_le _ _ _ _ H.hrho0 (by simpa [sgIt, s0] using hw0) hws
  obtain ⟨-, -, -, i4⟩ := sg_inv P H n C h Γ y g hw0 P.K
  have hsum : (P.K : ℝ) * ((sgIt P n C h Γ y g P.K).bval - Ps) ≤
      ∑ j ∈ Finset.range P.K, (Ph j - Ps) := by
    have : ∑ _j ∈ Finset.range P.K, ((sgIt P n C h Γ y g P.K).bval - Ps) ≤
        ∑ j ∈ Finset.range P.K, (Ph j - Ps) :=
      Finset.sum_le_sum fun j hj => by
        have := i4 j (Finset.mem_range.1 hj); simp only [Ph]; linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact this
  have hKpos : (0 : ℝ) < P.K := by exact_mod_cast H.hK
  have hst := H.hstep
  unfold Bsg
  rw [le_div_iff₀ (by positivity)]
  have : 2 * P.step * ((P.K : ℝ) * ((sgIt P n C h Γ y g P.K).bval - Ps)) ≤
      2 * P.step * ∑ j ∈ Finset.range P.K, (Ph j - Ps) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have e : P.step ^ 2 * (P.K : ℝ) * Λ2 = P.K * (P.step ^ 2 * Λ2) := by ring
  nlinarith

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

theorem dV_self_eq_nrm2 (x : Vec d) : dotV x x = nrm 2 x ^ 2 := by
  have h := nrm_rpow (e := 2) (by norm_num) x
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
  rw [h]
  unfold dotV powSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]

theorem dV_self_le_nrm {e : ℝ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (x : Vec d) :
    dotV x x ≤ nrm e x ^ 2 := by
  rw [dV_self_eq_nrm2]
  exact pow_le_pow_left₀ (nrm_nonneg _ _) (nrm_anti he1 he2 x) 2

theorem E2_le_of_nrm (P : SP) (H : Hyp P) (u v : Vec d) (h1 : nrm 1 u ≤ P.R1)
    (h2 : nrm P.b v ≤ P.Rb) : E2 u v ≤ P.rho ^ 2 := by
  have a1 := dV_self_le_nrm le_rfl (by norm_num) u
  have a2 := dV_self_le_nrm H.hb1.le H.hb2 v
  have b1 : nrm 1 u ^ 2 ≤ P.R1 ^ 2 := pow_le_pow_left₀ (nrm_nonneg _ _) h1 2
  have b2 : nrm P.b v ^ 2 ≤ P.Rb ^ 2 := pow_le_pow_left₀ (nrm_nonneg _ _) h2 2
  unfold E2; linarith [H.hrho]

theorem nrm2_le (x : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : dotV x x ≤ ρ ^ 2) : nrm 2 x ≤ ρ := by
  rw [dV_self_eq_nrm2] at h
  exact (sq_le_sq₀ (nrm_nonneg _ _) hρ).1 h

theorem nrm_le_sqrt_d {e : ℝ} (he : 1 ≤ e) (x : Vec d) :
    nrm e x ≤ Real.sqrt d * nrm 2 x := by
  have h := nrm_le_card (d := d) (le_refl (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 2) x
  rw [show (1 : ℝ) / 1 - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at h
  exact (nrm_anti le_rfl he x).trans h

theorem nrm_sq_le_d {e : ℝ} (he : 1 ≤ e) (x : Vec d) : nrm e x ^ 2 ≤ d * dotV x x := by
  have h := nrm_le_sqrt_d he x
  have := pow_le_pow_left₀ (nrm_nonneg _ _) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← dV_self_eq_nrm2] at this
  exact this

theorem Fobj_range (P : SP) (H : Hyp P) (θ : ℝ) (g : Vec d) (hg : supAbs g ≤ θ)
    (p q : Vec d × Vec d) (hp : E2 p.1 p.2 ≤ P.rho ^ 2) (hq : E2 q.1 q.2 ≤ P.rho ^ 2) :
    Fobj P g q.1 q.2 - Fobj P g p.1 p.2 ≤
      d * P.rho ^ 2 + 2 * θ * Real.sqrt d * P.rho := by
  have hθ : 0 ≤ θ := (supAbs_nonneg g).trans hg
  have lin : ∀ u v : Vec d, E2 u v ≤ P.rho ^ 2 → |P.eta * dotV g u| ≤ θ * Real.sqrt d * P.rho := by
    intro u v huv
    have hu : dotV u u ≤ P.rho ^ 2 := by unfold E2 at huv; linarith [dV_self_nonneg v]
    have h1 := holder_one u g
    rw [dV_comm] at h1
    have h2 := nrm_le_sqrt_d le_rfl u
    have h3 := nrm2_le u H.hrho0 hu
    rw [abs_mul, abs_of_nonneg H.heta0]
    calc P.eta * |dotV g u| ≤ 1 * (nrm 1 u * supAbs g) :=
          mul_le_mul H.heta1 h1 (abs_nonneg _) zero_le_one
      _ ≤ (Real.sqrt d * P.rho) * θ := by
          rw [one_mul]
          exact mul_le_mul (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))) hg
            (supAbs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) H.hrho0)
      _ = θ * Real.sqrt d * P.rho := by ring
  have Q : ∀ u v : Vec d, E2 u v ≤ P.rho ^ 2 →
      nrm P.b v ^ 2 / 2 + P.mu / 2 * nrm P.s u ^ 2 ≤ d * P.rho ^ 2 := by
    intro u v huv
    have a1 := nrm_sq_le_d H.hb1.le v
    have a2 := nrm_sq_le_d H.hs1.le u
    have a3 : P.mu * nrm P.s u ^ 2 ≤ 1 * nrm P.s u ^ 2 :=
      mul_le_mul_of_nonneg_right H.hmu1 (sq_nonneg _)
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : (d : ℝ) * (dotV u u + dotV v v) ≤ d * P.rho ^ 2 := mul_le_mul_of_nonneg_left huv hd
    have hu := dV_self_nonneg u
    have hv := dV_self_nonneg v
    nlinarith
  have l1 := lin p.1 p.2 hp
  have l2 := lin q.1 q.2 hq
  have q1 := Q q.1 q.2 hq
  have hp0 : 0 ≤ nrm P.b p.2 ^ 2 / 2 + P.mu / 2 * nrm P.s p.1 ^ 2 := by
    have := H.hmu0; positivity
  unfold Fobj
  have := abs_le.1 l1
  have := abs_le.1 l2
  linarith

theorem sq_mix {e : ℝ} (he : 1 ≤ e) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : Vec d) :
    nrm e ((1 - t) • a + t • b) ^ 2 ≤ (1 - t) * nrm e a ^ 2 + t * nrm e b ^ 2 := by
  have h := (nrm_convex (d := d) he).2 (Set.mem_univ a) (Set.mem_univ b)
    (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul] at h
  have h0 := nrm_nonneg e ((1 - t) • a + t • b)
  have hA := nrm_nonneg e a
  have hB := nrm_nonneg e b
  have h1 : nrm e ((1 - t) • a + t • b) ^ 2 ≤ ((1 - t) * nrm e a + t * nrm e b) ^ 2 :=
    pow_le_pow_left₀ h0 h 2
  have h2 : 0 ≤ t * (1 - t) * (nrm e a - nrm e b) ^ 2 := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  nlinarith

theorem Fobj_mix (P : SP) (H : Hyp P) (g : Vec d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p q : Vec d × Vec d) :
    Fobj P g ((1 - t) • p.1 + t • q.1) ((1 - t) • p.2 + t • q.2) ≤
      (1 - t) * Fobj P g p.1 p.2 + t * Fobj P g q.1 q.2 := by
  have hv := sq_mix H.hb1.le t ht0 ht1 p.2 q.2
  have hu := sq_mix H.hs1.le t ht0 ht1 p.1 q.1
  have hu' := mul_le_mul_of_nonneg_left hu H.hmu0.le
  unfold Fobj
  rw [dV_add_right, dV_smul_right, dV_smul_right]
  nlinarith

theorem sv_half_mid {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (x y : Vec d) :
    nrm r ((1 / 2 : ℝ) • (x + y)) ^ 2 / 2 + (r - 1) / 8 * nrm r (x - y) ^ 2 ≤
      (nrm r x ^ 2 / 2 + nrm r y ^ 2 / 2) / 2 := by
  set m : Vec d := (1 / 2 : ℝ) • (x + y) with hm
  have h1 := halfsq_strong hr1 hr2 m x
  have h2 := halfsq_strong hr1 hr2 m y
  have e1 : x - m = (1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have e2 : y - m = (-1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e1, dV_smul_right, nrm_smul (e := r) (by linarith) (1 / 2) (x - y)] at h1
  rw [e2, dV_smul_right, nrm_smul (e := r) (by linarith) (-1 / 2) (x - y)] at h2
  have a1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have a2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [a1] at h1
  rw [a2] at h2
  nlinarith [h1, h2]

theorem sv_liftK_mid (P : SP) (hb1 : 1 < P.b) (K : Set (Vec d)) (hKc : Convex ℝ K)
    {w w' : Vec d × Vec d} (hw : w ∈ liftK P K) (hw' : w' ∈ liftK P K) :
    ((1 / 2 : ℝ) • (w.1 + w'.1), (1 / 2 : ℝ) • (w.2 + w'.2)) ∈ liftK P K := by
  obtain ⟨hK, h1, hb⟩ := hw
  obtain ⟨hK', h1', hb'⟩ := hw'
  refine ⟨?_, ?_, ?_⟩
  · have := hKc hK hK' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    simp only [smul_add]
    abel
  · have := (nrm_convex (d := d) (le_refl (1 : ℝ))).2 (Set.mem_univ w.1) (Set.mem_univ w'.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm 1 ((1 / 2 : ℝ) • (w.1 + w'.1)) ≤ P.R1
    rw [smul_add]
    linarith
  · have := (nrm_convex (d := d) hb1.le).2 (Set.mem_univ w.2) (Set.mem_univ w'.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm P.b ((1 / 2 : ℝ) • (w.2 + w'.2)) ≤ P.Rb
    rw [smul_add]
    linarith

theorem sv_opt_gap (P : SP) (H : Hyp P) (K : Set (Vec d)) (hKc : Convex ℝ K) (g : Vec d)
    {w w' : Vec d × Vec d} (hw : IsOpt P K g w) (hw' : w' ∈ liftK P K) :
    ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2) / 4
      ≤ Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2 := by
  have hm := hw.2 _ (sv_liftK_mid P H.hb1 K hKc hw.1 hw')
  have hv := sv_half_mid H.hb1 H.hb2 w.2 w'.2
  have hu := sv_half_mid H.hs1 H.hs2 w.1 w'.1
  have hu' := mul_le_mul_of_nonneg_left hu H.hmu0.le
  simp only at hm
  unfold Fobj at hm ⊢
  rw [dV_smul_right, dV_add_right] at hm
  nlinarith [hv, hu']

theorem levelK_convex (P : SP) (ha : 1 ≤ P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    Convex ℝ (levelK P n C h) := by
  intro x hx z hz a b ha0 hb0 hab
  refine ⟨?_, fun i hi => ?_⟩
  · have := (nrm_convex (d := d) ha).2 (Set.mem_univ x) (Set.mem_univ z) ha0 hb0 hab
    simp only [smul_eq_mul] at this
    have := hx.1; have := hz.1
    nlinarith
  · have := (convexOn_cut C i).2 (Set.mem_univ x) (Set.mem_univ z) ha0 hb0 hab
    simp only [smul_eq_mul] at this
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i hi) ha0
    have h2 := mul_le_mul_of_nonneg_left (hz.2 i hi) hb0
    have : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
    linarith

theorem core (P : SP) (H : Hyp P) (n : ℕ) (C : ℕ → Vec d × ℝ)
    (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1) (h Γ θ : ℝ) (y g : Vec d) (hg : supAbs g ≤ θ)
    (hMb : (d * P.rho ^ 2 + 2 * θ * Real.sqrt d * P.rho) / P.sig + 1 ≤ P.M)
    (hS : SlaterOK P n C h Γ y) (ws : Vec d × Vec d) (hws : IsOpt P (levelK P n C h) g ws) :
    ∃ X Y : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧
      (P.b - 1) / 2 * X ^ 2 + P.mu * (P.s - 1) / 2 * Y ^ 2 ≤ 2 * Bsg P d θ n ∧
      nrm P.b (solveSample P n C h Γ y g - (ws.1 + ws.2)) ≤ X + (d : ℝ) ^ (1 - 1 / P.s) * Y := by
  have hθ : 0 ≤ θ := (supAbs_nonneg g).trans hg
  set w0 := slaterLift P Γ y
  have hw0 : E2 w0.1 w0.2 ≤ P.rho ^ 2 :=
    E2_le_of_nrm P H _ _ (by linarith [hS.1, H.hsig]) (by linarith [hS.2.1, H.hsig])
  have hwsL := hws.1
  have hwsE : E2 ws.1 ws.2 ≤ P.rho ^ 2 := E2_le_of_nrm P H _ _ hwsL.2.1 hwsL.2.2
  have hpen0 : pen P n C h ws.1 ws.2 = 0 :=
    pen_eq_zero P n C h _ _ hwsL.2.1 hwsL.2.2 hwsL.1.1 hwsL.1.2
  have hB := sg_bound P H n C hC h Γ θ y g hg hw0 ws hwsE
  obtain ⟨-, hbE, hbv, -⟩ := sg_inv P H n C h Γ y g hw0 P.K
  set s := sgIt P n C h Γ y g P.K
  set V := Vf P n C h Γ y g
  set t := thR P n C h Γ y g
  have hV0 : 0 ≤ V := (viol_ge P n C h s.bu s.bv).1
  have hVpen : V ≤ pen P n C h s.bu s.bv := viol_le_pen P n C h s.bu s.bv
  have hsig := H.hsig
  have ht0 : 0 ≤ t := div_nonneg hV0 (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have htV : t ≤ V / P.sig := div_le_div_of_nonneg_left hV0 hsig (by linarith)

  have hmF := mixW_feasible P H.ha H.hb1.le hsig n C h Γ y g hS
  have hopt := hws.2 _ hmF

  have hmix := Fobj_mix P H g t ht0 ht1 (s.bu, s.bv) w0
  have hrange := Fobj_range P H θ g hg (s.bu, s.bv) w0 hbE hw0
  set Fr := (d : ℝ) * P.rho ^ 2 + 2 * θ * Real.sqrt d * P.rho
  have hFr0 : 0 ≤ Fr := by have := H.hrho0; positivity
  have hFrM : Fr / P.sig ≤ P.M - 1 := by linarith
  have htFr : t * Fr ≤ V * (P.M - 1) := by
    calc t * Fr ≤ V / P.sig * Fr := mul_le_mul_of_nonneg_right htV hFr0
      _ = V * (Fr / P.sig) := by ring
      _ ≤ V * (P.M - 1) := mul_le_mul_of_nonneg_left hFrM hV0
  have hMV : P.M * V ≤ P.M * pen P n C h s.bu s.bv := mul_le_mul_of_nonneg_left hVpen H.hM0
  have hPhi : Phi P n C h g s.bu s.bv = Fobj P g s.bu s.bv + P.M * pen P n C h s.bu s.bv := rfl
  have hPhis : Phi P n C h g ws.1 ws.2 = Fobj P g ws.1 ws.2 := by
    unfold Phi; rw [hpen0]; ring
  have hmixeq : mixW P n C h Γ y g = ((1 - t) • s.bu + t • w0.1, (1 - t) • s.bv + t • w0.2) := rfl
  have hgap : Fobj P g (mixW P n C h Γ y g).1 (mixW P n C h Γ y g).2 - Fobj P g ws.1 ws.2 ≤
      Bsg P d θ n := by
    rw [hmixeq]
    simp only at hmix ⊢
    have : t * (Fobj P g w0.1 w0.2 - Fobj P g s.bu s.bv) ≤ t * Fr :=
      mul_le_mul_of_nonneg_left hrange ht0
    nlinarith
  have hsc := sv_opt_gap P H _ (levelK_convex P H.ha n C h) g hws hmF
  set m := mixW P n C h Γ y g
  refine ⟨nrm P.b (m.2 - ws.2), nrm P.s (m.1 - ws.1), nrm_nonneg _ _, nrm_nonneg _ _, ?_, ?_⟩
  · have e1 : nrm P.b (ws.2 - m.2) = nrm P.b (m.2 - ws.2) := by
      rw [← nrm_neg (m.2 - ws.2), neg_sub]
    have e2 : nrm P.s (ws.1 - m.1) = nrm P.s (m.1 - ws.1) := by
      rw [← nrm_neg (m.1 - ws.1), neg_sub]
    rw [e1, e2] at hsc
    linarith
  · have hsplit : solveSample P n C h Γ y g - (ws.1 + ws.2) = (m.1 - ws.1) + (m.2 - ws.2) := by
      rw [solveSample_eq]; abel
    rw [hsplit]
    have a1 := nrm_add_le H.hb1.le (m.1 - ws.1) (m.2 - ws.2)
    have a2 := nrm_anti le_rfl H.hb1.le (m.1 - ws.1)
    have a3 := nrm_le_card (d := d) (le_refl (1 : ℝ)) H.hs1.le (m.1 - ws.1)
    rw [div_one] at a3
    linarith

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE.P

section
variable (c : NSI.Consts) (d T : ℕ) (G R δ : ℝ)

theorem prmP_L : (NSI.mkNat c d T δ).L = ⌈Real.log (2 * (d : ℝ) + 2)⌉₊ := rfl
theorem prmP_D : (NSI.mkNat c d T δ).D = c.D0 * T * (NSI.mkNat c d T δ).L := rfl
theorem prmP_na : (NSI.mkNat c d T δ).na = ⌊c.pr * ((NSI.mkNat c d T δ).D : ℝ)⌋₊ := rfl
theorem prmP_nb : (NSI.mkNat c d T δ).nb = if c.q2 then 2 * (NSI.mkNat c d T δ).D
    else ⌊c.qr * ((NSI.mkNat c d T δ).D : ℝ)⌋₊ := rfl
theorem prmP_LD : (NSI.mkNat c d T δ).LD = ⌈Real.log (1 / δ)⌉₊ := rfl
theorem prmP_Ns : (NSI.mkNat c d T δ).Ns =
    2 ^ 20 * d * T ^ 2 * (T + (NSI.mkNat c d T δ).LD + 2) := rfl
theorem prmP_BIG : (NSI.mkNat c d T δ).BIG = 16 * (T + 1) * (d + 1) * ((NSI.mkNat c d T δ).LD + 1) *
    ((NSI.mkNat c d T δ).Ns + 1) * (c.D0 + 1) := rfl
theorem prmP_K2 : (NSI.mkNat c d T δ).K2 = (NSI.mkNat c d T δ).BIG ^ c.kSG := rfl

theorem prmP_a : (NSI.mkAP c d T G R δ).sp.a =
    ((NSI.mkNat c d T δ).na : ℝ) / (NSI.mkNat c d T δ).D := rfl
theorem prmP_b : (NSI.mkAP c d T G R δ).sp.b =
    ((NSI.mkNat c d T δ).nb : ℝ) / (NSI.mkNat c d T δ).D := rfl
theorem prmP_s : (NSI.mkAP c d T G R δ).sp.s = 1 + 1 / ((NSI.mkNat c d T δ).L : ℝ) := rfl
theorem prmP_R1 : (NSI.mkAP c d T G R δ).sp.R1 =
    (T : ℝ) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.a) := rfl
theorem prmP_Rb : (NSI.mkAP c d T G R δ).sp.Rb =
    (T : ℝ) ^ (1 / (NSI.mkAP c d T G R δ).sp.b - 1 / (NSI.mkAP c d T G R δ).sp.a) := rfl
theorem prmP_mu : (NSI.mkAP c d T G R δ).sp.mu =
    (NSI.mkAP c d T G R δ).sp.Rb ^ 2 / (NSI.mkAP c d T G R δ).sp.R1 ^ 2 := rfl
theorem prmP_eta : (NSI.mkAP c d T G R δ).sp.eta =
    (NSI.mkAP c d T G R δ).sp.Rb ^ 2 /
      ((NSI.mkAP c d T G R δ).sp.R1 * Real.sqrt ((NSI.mkNat c d T δ).L : ℝ)) := rfl
theorem prmP_rho : (NSI.mkAP c d T G R δ).sp.rho = 2 * (NSI.mkAP c d T G R δ).sp.R1 := rfl
theorem prmP_eps : (NSI.mkAP c d T G R δ).eps =
    c.cE * ((T : ℝ) ^ (-(1 / (NSI.mkAP c d T G R δ).sp.a)) * (T : ℝ) ^ (1 / (NSI.mkAP c d T G R δ).sp.b) *
      (T : ℝ) ^ (-(1 / 2 : ℝ))) *
      (1 + Real.sqrt ((NSI.mkNat c d T δ).L : ℝ) *
        (Real.log (2 * (T : ℝ))) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.b)) := rfl
theorem prmP_theta : (NSI.mkAP c d T G R δ).theta =
    Real.sqrt (2 * (Real.log (4 * ((T : ℝ) * ((NSI.mkNat c d T δ).Ns : ℝ) * (d : ℝ))) +
      Real.log (1 / δ))) := rfl
theorem prmP_sig : (NSI.mkAP c d T G R δ).sp.sig =
    (NSI.mkAP c d T G R δ).eps * (NSI.mkAP c d T G R δ).sp.Rb / 64 := rfl
theorem prmP_M : (NSI.mkAP c d T G R δ).sp.M =
    ((d : ℝ) * (NSI.mkAP c d T G R δ).sp.rho ^ 2 +
        2 * (NSI.mkAP c d T G R δ).theta * Real.sqrt d * (NSI.mkAP c d T G R δ).sp.rho) /
        (NSI.mkAP c d T G R δ).sp.sig + 1 := rfl
theorem prmP_K : (NSI.mkAP c d T G R δ).sp.K = (NSI.mkNat c d T δ).K2 := rfl
theorem prmP_step : (NSI.mkAP c d T G R δ).sp.step =
    2 * (NSI.mkAP c d T G R δ).sp.rho /
      ((2 * (d : ℝ) * (NSI.mkAP c d T G R δ).sp.rho + Real.sqrt d * (NSI.mkAP c d T G R δ).theta +
        (NSI.mkAP c d T G R δ).sp.M * ((T : ℝ) + 4) * Real.sqrt (2 * (d : ℝ))) *
        Real.sqrt ((NSI.mkNat c d T δ).K2 : ℝ)) := rfl

end

theorem prmP_L1 (c : NSI.Consts) (d T : ℕ) (δ : ℝ) :
    1 ≤ (NSI.mkNat c d T δ).L ∧ ((NSI.mkNat c d T δ).L : ℝ) ≤ 2 * d + 2 := by
  rw [prmP_L]
  have h1 : (1 : ℝ) < 2 * (d : ℝ) + 2 := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hlog : 0 < Real.log (2 * (d : ℝ) + 2) := Real.log_pos (by linarith)
  refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, ?_⟩
  · exact (Nat.ceil_pos.mpr hlog).ne'
  · have := Nat.ceil_lt_add_one hlog.le
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 * d + 2 by linarith)
    linarith

theorem prmP_D0 (c : NSI.Consts) (hc : c.WF) : (2 : ℝ) ≤ c.D0 := by
  have h1 := hc.D0
  have h2 := hc.qr2
  have h3 : (0 : ℝ) ≤ c.D0 := Nat.cast_nonneg _
  nlinarith

theorem prmP_Dge (c : NSI.Consts) (d T : ℕ) (hT : 2 ≤ T) (δ : ℝ) :
    (c.D0 : ℝ) ≤ (NSI.mkNat c d T δ).D := by
  rw [prmP_D]
  have hL := (prmP_L1 c d T δ).1
  have h1 : c.D0 ≤ c.D0 * T * (NSI.mkNat c d T δ).L :=
    Nat.le_mul_of_pos_right _ hL |>.trans' (Nat.le_mul_of_pos_right _ (by omega))
  exact_mod_cast h1

theorem prmP_nat (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (hT : 2 ≤ T) (δ : ℝ) :
    0 < (NSI.mkNat c d T δ).D ∧ (NSI.mkNat c d T δ).D ≤ (NSI.mkNat c d T δ).na ∧
    (NSI.mkNat c d T δ).na ≤ (NSI.mkNat c d T δ).nb ∧
    (NSI.mkNat c d T δ).D + 1 ≤ (NSI.mkNat c d T δ).nb ∧
    ((NSI.mkNat c d T δ).nb : ℝ) ≤ 2 * (NSI.mkNat c d T δ).D := by
  have hD0 := prmP_D0 c hc
  have hDge := prmP_Dge c d T hT δ
  have hDr : (0 : ℝ) < (NSI.mkNat c d T δ).D := by linarith
  have hDpos : 0 < (NSI.mkNat c d T δ).D := by exact_mod_cast hDr
  have hp1 := hc.pr1
  have hpq := hc.prq
  have hq2 := hc.qr2
  have hq1 := hc.qr1
  have hna1 : (NSI.mkNat c d T δ).D ≤ (NSI.mkNat c d T δ).na := by
    rw [prmP_na]; apply Nat.le_floor
    nlinarith
  have hnale : ((NSI.mkNat c d T δ).na : ℝ) ≤ c.pr * (NSI.mkNat c d T δ).D := by
    rw [prmP_na]; apply Nat.floor_le; positivity
  have hqD : ((NSI.mkNat c d T δ).D : ℝ) + 1 ≤ c.qr * (NSI.mkNat c d T δ).D := by
    have := hc.D0
    nlinarith
  refine ⟨hDpos, hna1, ?_, ?_, ?_⟩
  · rw [prmP_nb]
    split_ifs with h
    · have : ((NSI.mkNat c d T δ).na : ℝ) ≤ ((2 * (NSI.mkNat c d T δ).D : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast this
    · rw [prmP_na]; apply Nat.floor_le_floor; nlinarith
  · rw [prmP_nb]
    split_ifs with h
    · omega
    · apply Nat.le_floor; push_cast; exact hqD
  · rw [prmP_nb]
    split_ifs with h
    · push_cast; rfl
    · have := Nat.floor_le (show 0 ≤ c.qr * ((NSI.mkNat c d T δ).D : ℝ) by positivity)
      nlinarith

theorem prmP_rpow (Tr A Bb : ℝ) (hT : 1 ≤ Tr) (hA : 1 ≤ A) (hAB : A ≤ Bb) (hB2 : Bb ≤ 2) :
    1 ≤ Tr ^ (1 - 1 / A) ∧ Tr ^ (1 - 1 / A) ≤ Tr ∧ 1 / Tr ≤ Tr ^ (1 / Bb - 1 / A) ∧
    Tr ^ (1 / Bb - 1 / A) ≤ 1 ∧
    1 / Tr ≤ Tr ^ (-(1 / A)) * Tr ^ (1 / Bb) * Tr ^ (-(1 / 2 : ℝ)) := by
  have hT0 : 0 < Tr := by linarith
  have hiA : 1 / A ≤ 1 := by rw [div_le_one (by linarith)]; exact hA
  have hiA0 : 0 < 1 / A := by positivity
  have hiB : 1 / Bb ≤ 1 / A := one_div_le_one_div_of_le (by linarith) hAB
  have hiB2 : 1 / 2 ≤ 1 / Bb := one_div_le_one_div_of_le (by linarith) hB2
  have hTinv : 1 / Tr = Tr ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  refine ⟨Real.one_le_rpow hT (by linarith), ?_, ?_, ?_, ?_⟩
  · calc Tr ^ (1 - 1 / A) ≤ Tr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
      _ = Tr := Real.rpow_one _
  · rw [hTinv]; exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  · exact Real.rpow_le_one_of_one_le_of_nonpos hT (by linarith)
  · rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, hTinv]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)

theorem prmP_eps_ge (Tr cE P Lr lg x : ℝ) (hT : 1 ≤ Tr) (hcE : 1 ≤ cE) (hP : 1 / Tr ≤ P)
    (hlg : 0 ≤ lg) :
    1 / Tr ≤ cE * P * (1 + Real.sqrt Lr * lg ^ x) := by
  have h1 : 1 ≤ 1 + Real.sqrt Lr * lg ^ x := by
    have := Real.rpow_nonneg hlg x
    have := Real.sqrt_nonneg Lr
    nlinarith
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  calc 1 / Tr ≤ P := hP
    _ = 1 * P * 1 := by ring
    _ ≤ cE * P * (1 + Real.sqrt Lr * lg ^ x) := by gcongr

theorem prmP_bigfac (t e l s z : ℝ) (ht : 1 ≤ t) (he : 1 ≤ e) (hl : 1 ≤ l) (hs : 1 ≤ s)
    (hz : 1 ≤ z) :
    16 * t ≤ 16 * t * e * l * s * z ∧ 16 * e ≤ 16 * t * e * l * s * z ∧
    16 * l ≤ 16 * t * e * l * s * z ∧ 16 * s ≤ 16 * t * e * l * s * z ∧
    16 * z ≤ 16 * t * e * l * s * z := by
  have k : ∀ a b c d : ℝ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → 1 ≤ a * b * c * d :=
    fun a b c d ha hb hc hd => one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc) hd
  have m : ∀ x y : ℝ, 0 ≤ x → 1 ≤ y → 16 * x ≤ 16 * x * y := fun x y hx hy => by
    have : 0 ≤ 16 * x := by linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := m t (e * l * s * z) (by linarith) (k _ _ _ _ he hl hs hz); linarith [show
      16 * t * (e * l * s * z) = 16 * t * e * l * s * z by ring]
  · have := m e (t * l * s * z) (by linarith) (k _ _ _ _ ht hl hs hz); linarith [show
      16 * e * (t * l * s * z) = 16 * t * e * l * s * z by ring]
  · have := m l (t * e * s * z) (by linarith) (k _ _ _ _ ht he hs hz); linarith [show
      16 * l * (t * e * s * z) = 16 * t * e * l * s * z by ring]
  · have := m s (t * e * l * z) (by linarith) (k _ _ _ _ ht he hl hz); linarith [show
      16 * s * (t * e * l * z) = 16 * t * e * l * s * z by ring]
  · have := m z (t * e * l * s) (by linarith) (k _ _ _ _ ht he hl hs); linarith [show
      16 * z * (t * e * l * s) = 16 * t * e * l * s * z by ring]

theorem prmP_theta_le (Tr Ns dr δ LD B : ℝ) (hM : 0 < Tr * Ns * dr)
    (hLD : Real.log (1 / δ) ≤ LD) (hMB : 4 * (Tr * Ns * dr) ≤ B ^ 3) (hLDB : LD ≤ B)
    (hB : 16 ≤ B) :
    Real.sqrt (2 * (Real.log (4 * (Tr * Ns * dr)) + Real.log (1 / δ))) ≤ B ^ 2 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 4 * (Tr * Ns * dr) by linarith)
  have hB1 : 1 ≤ B := by linarith
  have hB3 : B ≤ B ^ 3 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 3 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB4 : 16 * B ^ 3 ≤ B ^ 4 := by
    rw [show B ^ 4 = B * B ^ 3 by ring]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have h2 : 2 * (Real.log (4 * (Tr * Ns * dr)) + Real.log (1 / δ)) ≤ (B ^ 2) ^ 2 := by
    rw [show (B ^ 2) ^ 2 = B ^ 4 by ring]; linarith
  calc Real.sqrt (2 * (Real.log (4 * (Tr * Ns * dr)) + Real.log (1 / δ)))
      ≤ Real.sqrt ((B ^ 2) ^ 2) := Real.sqrt_le_sqrt h2
    _ = B ^ 2 := Real.sqrt_sq (by positivity)

theorem prmP_tail_gen (Tr Ns dr δ e : ℝ) (hT : 1 ≤ Tr) (hNs : 2 ^ 20 ≤ Ns) (hd : 1 ≤ dr)
    (hδ : 0 < δ) (hδ1 : δ < 1) (he : 1 / Tr ≤ e) :
    4 * dr * Real.exp (-(Real.sqrt (2 * (Real.log (4 * (Tr * Ns * dr)) + Real.log (1 / δ)))) ^ 2 / 2)
      ≤ e / 128 := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (by norm_num) hNs
  have hT0 : 0 < Tr := by linarith
  have hd0 : 0 < dr := by linarith
  have hA : 1 ≤ 4 * (Tr * Ns * dr) := by
    have : 1 ≤ Tr * Ns := by nlinarith
    nlinarith
  have hl1 : 0 ≤ Real.log (4 * (Tr * Ns * dr)) := Real.log_nonneg hA
  have hl2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  rw [Real.sq_sqrt (by positivity)]
  have hex : -(2 * (Real.log (4 * (Tr * Ns * dr)) + Real.log (1 / δ))) / 2 =
      -Real.log (4 * (Tr * Ns * dr) * (1 / δ)) := by
    have hm := Real.log_mul (x := 4 * (Tr * Ns * dr)) (y := 1 / δ) (by positivity) (by positivity)
    rw [hm]; ring
  rw [hex, Real.exp_neg, Real.exp_log (by positivity)]
  have heq : 4 * dr * (4 * (Tr * Ns * dr) * (1 / δ))⁻¹ = δ / (Tr * Ns) := by
    field_simp
  rw [heq]
  calc δ / (Tr * Ns) ≤ 1 / (Tr * Ns) := div_le_div_of_nonneg_right hδ1.le (by positivity)
    _ ≤ 1 / (Tr * 128) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = (1 / Tr) / 128 := by ring
    _ ≤ e / 128 := by linarith

theorem prmP_bsg_eq (ρ LP s Λ : ℝ) (hρ : 0 < ρ) (hLP : 0 < LP) (hs : 0 < s) :
    (4 * ρ ^ 2 + (2 * ρ / (LP * s)) ^ 2 * s ^ 2 * Λ) / (2 * (2 * ρ / (LP * s)) * s ^ 2) =
      ρ * LP / s + ρ * Λ / (LP * s) := by
  field_simp
  ring

theorem prmP_powmono (B : ℝ) (hB : 1 ≤ B) (m n : ℕ) (h : m ≤ n) : B ^ m ≤ B ^ n :=
  pow_le_pow_right₀ hB h

theorem prmP_core (B ρ θ dr Tr nr sig M LPhi step Kr : ℝ) (hB : 16 ≤ B) (hρ0 : 0 < ρ)
    (hρ : ρ ≤ B) (hθ0 : 0 ≤ θ) (hθ : θ ≤ B ^ 2) (hd1 : 1 ≤ dr) (hdB : 2 * dr ≤ B)
    (hn0 : 0 ≤ nr) (hnT : nr ≤ Tr) (hTB : Tr + 4 ≤ B) (hsig0 : 0 < sig)
    (hsig : 1 ≤ B ^ 3 * sig)
    (hM : M = (dr * ρ ^ 2 + 2 * θ * Real.sqrt dr * ρ) / sig + 1)
    (hL : LPhi = 2 * dr * ρ + Real.sqrt dr * θ + M * (Tr + 4) * Real.sqrt (2 * dr))
    (hK : B ^ 100 ≤ Kr) (hstep : step = 2 * ρ / (LPhi * Real.sqrt Kr)) :
    (4 * ρ ^ 2 + step ^ 2 * Kr * (2 * dr * (dr * ρ + θ + M * (nr + 2)) ^ 2)) / (2 * step * Kr)
      ≤ 1 / B ^ 24 := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hBB : B ≤ B ^ 2 := by simpa using prmP_powmono B hB1 1 2 (by norm_num)
  have hsd : Real.sqrt dr ≤ B := by
    calc Real.sqrt dr ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = B := Real.sqrt_sq hB0.le
  have hs2d : Real.sqrt (2 * dr) ≤ B := by
    calc Real.sqrt (2 * dr) ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = B := Real.sqrt_sq hB0.le
  have hs1 : 1 ≤ Real.sqrt (2 * dr) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsd0 := Real.sqrt_nonneg dr
  have hdB' : dr ≤ B := by linarith

  have hFr0 : 0 ≤ dr * ρ ^ 2 + 2 * θ * Real.sqrt dr * ρ := by positivity
  have hFr : dr * ρ ^ 2 + 2 * θ * Real.sqrt dr * ρ ≤ B ^ 5 := by
    have h1 : dr * ρ ^ 2 ≤ B ^ 3 := by
      calc dr * ρ ^ 2 ≤ B * B ^ 2 := by gcongr
        _ = B ^ 3 := by ring
    have h2 : 2 * θ * Real.sqrt dr * ρ ≤ 2 * B ^ 4 := by
      calc 2 * θ * Real.sqrt dr * ρ ≤ 2 * B ^ 2 * B * B := by gcongr
        _ = 2 * B ^ 4 := by ring
    have h3 : B ^ 3 ≤ B ^ 4 := prmP_powmono B hB1 3 4 (by norm_num)
    have h4 : 16 * B ^ 4 ≤ B ^ 5 := by
      rw [show B ^ 5 = B * B ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  have hinv : 1 / sig ≤ B ^ 3 := by rw [div_le_iff₀ hsig0]; linarith
  have hM1 : 1 ≤ M := by rw [hM]; have := div_nonneg hFr0 hsig0.le; linarith
  have hMB : M ≤ B ^ 9 := by
    have h1 : (dr * ρ ^ 2 + 2 * θ * Real.sqrt dr * ρ) / sig ≤ B ^ 8 := by
      rw [div_eq_mul_one_div]
      calc (dr * ρ ^ 2 + 2 * θ * Real.sqrt dr * ρ) * (1 / sig) ≤ B ^ 5 * B ^ 3 := by gcongr
        _ = B ^ 8 := by ring
    have h2 : 16 * B ^ 8 ≤ B ^ 9 := by
      rw [show B ^ 9 = B * B ^ 8 by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    have h3 : 1 ≤ B ^ 8 := one_le_pow₀ hB1
    rw [hM]; linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ Tr := by linarith

  have hLP1 : 1 ≤ LPhi := by
    have h1 : 1 ≤ M * (Tr + 4) * Real.sqrt (2 * dr) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith)) hs1
    have : 0 ≤ 2 * dr * ρ + Real.sqrt dr * θ := by positivity
    rw [hL]; linarith
  have hLP0 : 0 < LPhi := by linarith
  have hLPB : LPhi ≤ B ^ 12 := by
    have h1 : 2 * dr * ρ ≤ B ^ 2 := by
      calc 2 * dr * ρ ≤ B * B := by gcongr
        _ = B ^ 2 := by ring
    have h2 : Real.sqrt dr * θ ≤ B ^ 3 := by
      calc Real.sqrt dr * θ ≤ B * B ^ 2 := by gcongr
        _ = B ^ 3 := by ring
    have h3 : M * (Tr + 4) * Real.sqrt (2 * dr) ≤ B ^ 11 := by
      calc M * (Tr + 4) * Real.sqrt (2 * dr) ≤ B ^ 9 * B * B := by gcongr
        _ = B ^ 11 := by ring
    have h4 : B ^ 2 ≤ B ^ 11 := prmP_powmono B hB1 2 11 (by norm_num)
    have h5 : B ^ 3 ≤ B ^ 11 := prmP_powmono B hB1 3 11 (by norm_num)
    have h6 : 16 * B ^ 11 ≤ B ^ 12 := by
      rw [show B ^ 12 = B * B ^ 11 by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    rw [hL]; linarith

  have hI0 : 0 ≤ dr * ρ + θ + M * (nr + 2) := by positivity
  have hI : dr * ρ + θ + M * (nr + 2) ≤ B ^ 11 := by
    have h1 : dr * ρ ≤ B ^ 2 := by
      calc dr * ρ ≤ B * B := by gcongr
        _ = B ^ 2 := by ring
    have h3 : M * (nr + 2) ≤ B ^ 10 := by
      calc M * (nr + 2) ≤ B ^ 9 * B := by gcongr; linarith
        _ = B ^ 10 := by ring
    have h4 : B ^ 2 ≤ B ^ 10 := prmP_powmono B hB1 2 10 (by norm_num)
    have h6 : 16 * B ^ 10 ≤ B ^ 11 := by
      rw [show B ^ 11 = B * B ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right hB (by positivity)
    linarith
  have hΛ0 : 0 ≤ 2 * dr * (dr * ρ + θ + M * (nr + 2)) ^ 2 := by positivity
  have hΛ : 2 * dr * (dr * ρ + θ + M * (nr + 2)) ^ 2 ≤ B ^ 23 := by
    calc 2 * dr * (dr * ρ + θ + M * (nr + 2)) ^ 2 ≤ B * (B ^ 11) ^ 2 := by gcongr
      _ = B ^ 23 := by ring

  have hsK : B ^ 50 ≤ Real.sqrt Kr := by
    calc B ^ 50 = Real.sqrt ((B ^ 50) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt Kr := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hK)
  have hs0 : 0 < Real.sqrt Kr := lt_of_lt_of_le (by positivity) hsK
  have hKr : Kr = Real.sqrt Kr ^ 2 := (Real.sq_sqrt (le_trans (by positivity) hK)).symm
  rw [hstep]
  generalize Real.sqrt Kr = s at hKr hsK hs0 ⊢
  subst hKr
  rw [prmP_bsg_eq ρ LPhi _ _ hρ0 hLP0 hs0]
  set Λ := 2 * dr * (dr * ρ + θ + M * (nr + 2)) ^ 2
  have e1 : ρ * Λ / (LPhi * s) ≤ ρ * Λ / s := by
    apply div_le_div_of_nonneg_left (by positivity) hs0
    exact le_mul_of_one_le_left hs0.le hLP1
  have e2 : ρ * LPhi + ρ * Λ ≤ 2 * B ^ 24 := by
    have h1 : ρ * LPhi ≤ B ^ 13 := by
      calc ρ * LPhi ≤ B * B ^ 12 := by gcongr
        _ = B ^ 13 := by ring
    have h2 : ρ * Λ ≤ B ^ 24 := by
      calc ρ * Λ ≤ B * B ^ 23 := by gcongr
        _ = B ^ 24 := by ring
    have h3 : B ^ 13 ≤ B ^ 24 := prmP_powmono B hB1 13 24 (by norm_num)
    linarith
  have e3 : ρ * LPhi / s + ρ * Λ / s ≤ 2 * B ^ 24 / B ^ 50 := by
    rw [← add_div]
    calc (ρ * LPhi + ρ * Λ) / s ≤ 2 * B ^ 24 / s :=
          div_le_div_of_nonneg_right e2 hs0.le
      _ ≤ 2 * B ^ 24 / B ^ 50 := div_le_div_of_nonneg_left (by positivity) (by positivity) hsK
  have e4 : 2 * B ^ 24 / B ^ 50 ≤ 1 / B ^ 24 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 ≤ B ^ 2 := by
      have : (16 : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
      norm_num at this; linarith
    have h2 : 0 ≤ B ^ 48 := by positivity
    calc 2 * B ^ 24 * B ^ 24 = 2 * B ^ 48 := by ring
      _ ≤ B ^ 2 * B ^ 48 := by gcongr
      _ = 1 * B ^ 50 := by ring
  linarith

theorem prmP_fin (B Bs bm1 Dr mu sm1 X Y e df : ℝ) (hB : 16 ≤ B) (hBs : Bs ≤ 1 / B ^ 24)
    (hbm : 1 ≤ Dr * bm1) (hDr : Dr ≤ B ^ 3) (hD0 : 0 < Dr) (hmu : 1 ≤ B ^ 5 * (mu * sm1))
    (hmu0 : 0 ≤ mu * sm1)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hXY : bm1 / 2 * X ^ 2 + mu * sm1 / 2 * Y ^ 2 ≤ 2 * Bs)
    (hdf : df ≤ B) (he : 1 ≤ B * e) : X + df * Y ≤ e / 128 := by
  have hB0 : 0 < B := by linarith
  have hbm0 : 0 ≤ bm1 := by
    by_contra h
    have := not_le.mp h
    nlinarith
  have hBs' : Bs * B ^ 24 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hBs; exact hBs
  have hX2 : bm1 * X ^ 2 ≤ 4 * Bs := by nlinarith [mul_nonneg hmu0 (sq_nonneg Y)]
  have hY2 : mu * sm1 * Y ^ 2 ≤ 4 * Bs := by nlinarith [mul_nonneg hbm0 (sq_nonneg X)]
  have hBs0 : 0 ≤ Bs := by nlinarith [mul_nonneg hbm0 (sq_nonneg X)]

  have hXa : X ^ 2 ≤ 4 * Dr * Bs := by
    have : X ^ 2 ≤ Dr * bm1 * X ^ 2 := le_mul_of_one_le_left (sq_nonneg X) hbm
    nlinarith
  have hXb : (X * B ^ 10) ^ 2 * B ^ 4 ≤ 1 * B ^ 4 := by
    have h1 : (X * B ^ 10) ^ 2 * B ^ 4 = X ^ 2 * B ^ 24 := by ring
    have h2 : 4 * Dr * Bs * B ^ 24 ≤ 4 * B ^ 3 * 1 := by
      have : Dr * (Bs * B ^ 24) ≤ B ^ 3 * 1 := by
        apply mul_le_mul hDr hBs' (by positivity) (by positivity)
      nlinarith
    have h3 : 4 * B ^ 3 ≤ 1 * B ^ 4 := by
      rw [show B ^ 4 = B * B ^ 3 by ring]; nlinarith [pow_pos hB0 3]
    rw [h1]
    calc X ^ 2 * B ^ 24 ≤ 4 * Dr * Bs * B ^ 24 :=
          mul_le_mul_of_nonneg_right hXa (by positivity)
      _ ≤ 4 * B ^ 3 * 1 := h2
      _ ≤ 1 * B ^ 4 := by linarith
  have hXc : X * B ^ 10 ≤ 1 := by
    have := le_of_mul_le_mul_right hXb (by positivity)
    have h0 : 0 ≤ X * B ^ 10 := by positivity
    nlinarith

  have hYa : Y ^ 2 ≤ 4 * B ^ 5 * Bs := by
    have : Y ^ 2 ≤ B ^ 5 * (mu * sm1) * Y ^ 2 := le_mul_of_one_le_left (sq_nonneg Y) hmu
    have h2 : B ^ 5 * (mu * sm1) * Y ^ 2 = B ^ 5 * (mu * sm1 * Y ^ 2) := by ring
    have h3 : B ^ 5 * (mu * sm1 * Y ^ 2) ≤ B ^ 5 * (4 * Bs) :=
      mul_le_mul_of_nonneg_left hY2 (by positivity)
    linarith
  have hYb : (Y * B ^ 9) ^ 2 * B ^ 6 ≤ 1 * B ^ 6 := by
    have h1 : (Y * B ^ 9) ^ 2 * B ^ 6 = Y ^ 2 * B ^ 24 := by ring
    have h3 : 4 * B ^ 5 ≤ 1 * B ^ 6 := by
      rw [show B ^ 6 = B * B ^ 5 by ring]; nlinarith [pow_pos hB0 5]
    rw [h1]
    calc Y ^ 2 * B ^ 24 ≤ 4 * B ^ 5 * Bs * B ^ 24 :=
          mul_le_mul_of_nonneg_right hYa (by positivity)
      _ = 4 * B ^ 5 * (Bs * B ^ 24) := by ring
      _ ≤ 4 * B ^ 5 * 1 := mul_le_mul_of_nonneg_left hBs' (by positivity)
      _ ≤ 1 * B ^ 6 := by linarith
  have hYc : Y * B ^ 9 ≤ 1 := by
    have := le_of_mul_le_mul_right hYb (by positivity)
    have h0 : 0 ≤ Y * B ^ 9 := by positivity
    nlinarith

  have hB9 : 256 ≤ B ^ 7 := by
    calc (256 : ℝ) ≤ 16 ^ 7 := by norm_num
      _ ≤ B ^ 7 := pow_le_pow_left₀ (by norm_num) hB 7
  have k1 : 128 * B * X * B ^ 9 ≤ 1 / 2 * B ^ 9 := by
    have : 128 * B * X * B ^ 9 = 128 * (X * B ^ 10) := by ring
    rw [this]
    have h2 : B ^ 9 = B ^ 2 * B ^ 7 := by ring
    have h3 : 1 ≤ B ^ 2 := by nlinarith
    nlinarith [pow_pos hB0 7]
  have k1' : 128 * B * X ≤ 1 / 2 := le_of_mul_le_mul_right k1 (by positivity)
  have k2 : 128 * B * (df * Y) * B ^ 7 ≤ 1 / 2 * B ^ 7 := by
    have : 128 * B * (df * Y) * B ^ 7 = 128 * df * (Y * B ^ 9) / B := by
      rw [eq_div_iff hB0.ne']; ring
    rw [this, div_le_iff₀ hB0]
    have : df * (Y * B ^ 9) ≤ B * 1 := mul_le_mul hdf hYc (by positivity) (by positivity)
    nlinarith
  have k2' : 128 * B * (df * Y) ≤ 1 / 2 := le_of_mul_le_mul_right k2 (by positivity)
  have : 128 * B * (X + df * Y) ≤ B * e := by nlinarith
  have := le_of_mul_le_mul_left (show B * (128 * (X + df * Y)) ≤ B * e by linarith) hB0
  linarith

theorem prmP_ab (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (hT : 2 ≤ T) (G R δ : ℝ) :
    1 ≤ (NSI.mkAP c d T G R δ).sp.a ∧ (NSI.mkAP c d T G R δ).sp.a ≤ (NSI.mkAP c d T G R δ).sp.b ∧
    1 < (NSI.mkAP c d T G R δ).sp.b ∧ (NSI.mkAP c d T G R δ).sp.b ≤ 2 ∧
    1 ≤ ((NSI.mkNat c d T δ).D : ℝ) * ((NSI.mkAP c d T G R δ).sp.b - 1) := by
  obtain ⟨hD, h1, h2, h3, h4⟩ := prmP_nat c hc d T hT δ
  have hDr : (0 : ℝ) < (NSI.mkNat c d T δ).D := by exact_mod_cast hD
  have h1r : ((NSI.mkNat c d T δ).D : ℝ) ≤ (NSI.mkNat c d T δ).na := by exact_mod_cast h1
  have h2r : ((NSI.mkNat c d T δ).na : ℝ) ≤ (NSI.mkNat c d T δ).nb := by exact_mod_cast h2
  have h3r : ((NSI.mkNat c d T δ).D : ℝ) + 1 ≤ (NSI.mkNat c d T δ).nb := by exact_mod_cast h3
  rw [prmP_a, prmP_b]
  refine ⟨(one_le_div hDr).mpr h1r, div_le_div_of_nonneg_right h2r hDr.le,
    (one_lt_div hDr).mpr (by linarith), (div_le_iff₀ hDr).mpr (by linarith), ?_⟩
  rw [mul_sub, mul_div_cancel₀ _ hDr.ne']
  linarith

theorem prmP_R (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (hT : 2 ≤ T) (G R δ : ℝ) :
    1 ≤ (NSI.mkAP c d T G R δ).sp.R1 ∧ (NSI.mkAP c d T G R δ).sp.R1 ≤ T ∧
    1 / (T : ℝ) ≤ (NSI.mkAP c d T G R δ).sp.Rb ∧ (NSI.mkAP c d T G R δ).sp.Rb ≤ 1 ∧
    1 / (T : ℝ) ≤ (NSI.mkAP c d T G R δ).eps := by
  obtain ⟨ha1, hab, -, hb2, -⟩ := prmP_ab c hc d T hT G R δ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  obtain ⟨r1, r2, r3, r4, r5⟩ := prmP_rpow (T : ℝ) _ _ hT1 ha1 hab hb2
  rw [prmP_R1, prmP_Rb, prmP_eps]
  refine ⟨r1, r2, r3, r4, prmP_eps_ge _ _ _ _ _ _ hT1 hc.cE r5 ?_⟩
  exact Real.log_nonneg (by linarith)

theorem prmP_B (c : NSI.Consts) (d T : ℕ) (δ : ℝ) :
    16 * ((T : ℝ) + 1) ≤ (NSI.mkNat c d T δ).BIG ∧ 16 * ((d : ℝ) + 1) ≤ (NSI.mkNat c d T δ).BIG ∧
    16 * (((NSI.mkNat c d T δ).LD : ℝ) + 1) ≤ (NSI.mkNat c d T δ).BIG ∧
    16 * (((NSI.mkNat c d T δ).Ns : ℝ) + 1) ≤ (NSI.mkNat c d T δ).BIG ∧
    16 * ((c.D0 : ℝ) + 1) ≤ (NSI.mkNat c d T δ).BIG := by
  have hBe : ((NSI.mkNat c d T δ).BIG : ℝ) = 16 * ((T : ℝ) + 1) * ((d : ℝ) + 1) *
      (((NSI.mkNat c d T δ).LD : ℝ) + 1) * (((NSI.mkNat c d T δ).Ns : ℝ) + 1) *
      ((c.D0 : ℝ) + 1) := by
    rw [prmP_BIG]; push_cast; ring
  rw [hBe]
  have k : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact prmP_bigfac _ _ _ _ _ (k _) (k _) (k _) (k _) (k _)

theorem prmP_Ns_ge (c : NSI.Consts) (d T : ℕ) (hd : 0 < d) (hT : 2 ≤ T) (δ : ℝ) :
    (2 : ℝ) ^ 20 ≤ (NSI.mkNat c d T δ).Ns := by
  have h : 2 ^ 20 ≤ (NSI.mkNat c d T δ).Ns := by
    rw [prmP_Ns]
    have h0 : 0 < d * T ^ 2 * (T + (NSI.mkNat c d T δ).LD + 2) :=
      Nat.mul_pos (Nat.mul_pos hd (pow_pos (by omega) 2)) (by omega)
    calc 2 ^ 20 = 2 ^ 20 * 1 := by ring
      _ ≤ 2 ^ 20 * (d * T ^ 2 * (T + (NSI.mkNat c d T δ).LD + 2)) := Nat.mul_le_mul_left _ h0
      _ = 2 ^ 20 * d * T ^ 2 * (T + (NSI.mkNat c d T δ).LD + 2) := by ring
  exact_mod_cast h

theorem prmP_sig_ge (B Tr ep Rb : ℝ) (hT : 1 ≤ Tr) (hTB : Tr ≤ B) (h64 : 64 ≤ B)
    (hep : 1 / Tr ≤ ep) (hRb : 1 / Tr ≤ Rb) : 1 ≤ B ^ 3 * (ep * Rb / 64) := by
  have hT0 : 0 < Tr := by linarith
  have h1 : 1 / Tr ^ 2 ≤ ep * Rb := by
    calc 1 / Tr ^ 2 = (1 / Tr) * (1 / Tr) := by ring
      _ ≤ ep * Rb := mul_le_mul hep hRb (by positivity) (le_trans (by positivity) hep)
  have h2 : 64 * Tr ^ 2 ≤ B ^ 3 := by
    calc 64 * Tr ^ 2 ≤ B * B ^ 2 := by gcongr
      _ = B ^ 3 := by ring
  have h3 : 1 ≤ B ^ 3 * (1 / Tr ^ 2) / 64 := by
    rw [le_div_iff₀ (by norm_num), mul_one_div, le_div_iff₀ (by positivity)]; linarith
  calc 1 ≤ B ^ 3 * (1 / Tr ^ 2) / 64 := h3
    _ ≤ B ^ 3 * (ep * Rb) / 64 := by gcongr
    _ = B ^ 3 * (ep * Rb / 64) := by ring

theorem prmP_musm (B Tr Rb R1 Lr : ℝ) (hT : 1 ≤ Tr) (hTB : Tr ≤ B) (hL1 : 1 ≤ Lr)
    (hLB : Lr ≤ B) (hRb : 1 / Tr ≤ Rb) (hR1 : 1 ≤ R1) (hR1T : R1 ≤ Tr) :
    1 ≤ B ^ 5 * (Rb ^ 2 / R1 ^ 2 * (1 + 1 / Lr - 1)) := by
  have hT0 : 0 < Tr := by linarith
  have hRb0 : 0 < Rb := lt_of_lt_of_le (by positivity) hRb
  have hRT : 1 ≤ Rb * Tr := by rw [div_le_iff₀ hT0] at hRb; linarith
  have hRT2 : 1 ≤ Rb ^ 2 * Tr ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le hRT hRT
    calc (1 : ℝ) ≤ Rb * Tr * (Rb * Tr) := this
      _ = Rb ^ 2 * Tr ^ 2 := by ring
  have key : R1 ^ 2 * Lr ≤ B ^ 5 * Rb ^ 2 := by
    calc R1 ^ 2 * Lr ≤ Tr ^ 2 * Lr := by gcongr
      _ ≤ Tr ^ 2 * Lr * (Rb ^ 2 * Tr ^ 2) := le_mul_of_one_le_right (by positivity) hRT2
      _ = Tr ^ 4 * Lr * Rb ^ 2 := by ring
      _ ≤ B ^ 4 * B * Rb ^ 2 := by gcongr
      _ = B ^ 5 * Rb ^ 2 := by ring
  have heq : B ^ 5 * (Rb ^ 2 / R1 ^ 2 * (1 + 1 / Lr - 1)) = B ^ 5 * Rb ^ 2 / (R1 ^ 2 * Lr) := by
    ring
  rw [heq, le_div_iff₀ (by positivity)]
  linarith

theorem prmP_basic (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ (NSI.mkAP c d T G R δ).sp.a ∧ (NSI.mkAP c d T G R δ).sp.a ≤ (NSI.mkAP c d T G R δ).sp.b ∧
    1 < (NSI.mkAP c d T G R δ).sp.b ∧ (NSI.mkAP c d T G R δ).sp.b ≤ 2 ∧
    1 < (NSI.mkAP c d T G R δ).sp.s ∧ (NSI.mkAP c d T G R δ).sp.s ≤ 2 ∧
    0 < (NSI.mkAP c d T G R δ).sp.mu ∧ (NSI.mkAP c d T G R δ).sp.mu ≤ 1 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.eta ∧ (NSI.mkAP c d T G R δ).sp.eta ≤ 1 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.R1 ∧ 0 ≤ (NSI.mkAP c d T G R δ).sp.Rb ∧
    (NSI.mkAP c d T G R δ).sp.R1 ^ 2 + (NSI.mkAP c d T G R δ).sp.Rb ^ 2 ≤
      (NSI.mkAP c d T G R δ).sp.rho ^ 2 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.rho ∧
    0 < (NSI.mkAP c d T G R δ).sp.sig ∧ 0 < (NSI.mkAP c d T G R δ).sp.step ∧
    0 < (NSI.mkAP c d T G R δ).sp.K ∧ 0 ≤ (NSI.mkAP c d T G R δ).theta ∧
    ((d : ℝ) * (NSI.mkAP c d T G R δ).sp.rho ^ 2 +
        2 * (NSI.mkAP c d T G R δ).theta * Real.sqrt d * (NSI.mkAP c d T G R δ).sp.rho) /
        (NSI.mkAP c d T G R δ).sp.sig + 1 ≤ (NSI.mkAP c d T G R δ).sp.M := by
  obtain ⟨ha1, hab, hb1, hb2, -⟩ := prmP_ab c hc d T hT G R δ
  obtain ⟨hR1, -, hRb, hRb1, heps⟩ := prmP_R c hc d T hT G R δ
  obtain ⟨hL1, -⟩ := prmP_L1 c d T δ
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hLr : (1 : ℝ) ≤ (NSI.mkNat c d T δ).L := by exact_mod_cast hL1
  have hRb0 : 0 < (NSI.mkAP c d T G R δ).sp.Rb := lt_of_lt_of_le (by positivity) hRb
  have hR10 : 0 < (NSI.mkAP c d T G R δ).sp.R1 := by linarith
  have heps0 : 0 < (NSI.mkAP c d T G R δ).eps := lt_of_lt_of_le (by positivity) heps
  have hsig : 0 < (NSI.mkAP c d T G R δ).sp.sig := by rw [prmP_sig]; positivity
  have hθ : 0 ≤ (NSI.mkAP c d T G R δ).theta := by rw [prmP_theta]; exact Real.sqrt_nonneg _
  have hρ : 0 < (NSI.mkAP c d T G R δ).sp.rho := by rw [prmP_rho]; positivity
  have hRb2 : (NSI.mkAP c d T G R δ).sp.Rb ^ 2 ≤ 1 := pow_le_one₀ hRb0.le hRb1
  have hR12 : 1 ≤ (NSI.mkAP c d T G R δ).sp.R1 ^ 2 := one_le_pow₀ hR1
  have hBIG : 0 < (NSI.mkNat c d T δ).BIG := by
    rw [prmP_BIG]; positivity
  have hK : 0 < (NSI.mkNat c d T δ).K2 := by rw [prmP_K2]; exact pow_pos hBIG _
  have hM : 0 < (NSI.mkAP c d T G R δ).sp.M := by
    rw [prmP_M]; positivity
  refine ⟨ha1, hab, hb1, hb2, ?_, ?_, ?_, ?_, ?_, ?_, hR10.le, hRb0.le, ?_, hρ.le, hsig, ?_, ?_, hθ,
    (prmP_M c d T G R δ).ge⟩
  · rw [prmP_s]; have : (0 : ℝ) < 1 / ((NSI.mkNat c d T δ).L : ℝ) := by positivity
    linarith
  · rw [prmP_s]; have : 1 / ((NSI.mkNat c d T δ).L : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hLr
    linarith
  · rw [prmP_mu]; positivity
  · rw [prmP_mu, div_le_one (by positivity)]; linarith
  · rw [prmP_eta]; positivity
  · rw [prmP_eta, div_le_one (by positivity)]
    have : 1 ≤ Real.sqrt ((NSI.mkNat c d T δ).L : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hLr
    have := one_le_mul_of_one_le_of_one_le hR1 this
    linarith
  · rw [prmP_rho]; nlinarith
  · rw [prmP_step]; positivity
  · rw [prmP_K]; exact hK

theorem prmP_tail (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    4 * (d : ℝ) * Real.exp (-(NSI.mkAP c d T G R δ).theta ^ 2 / 2) ≤
      (NSI.mkAP c d T G R δ).eps / 128 := by
  obtain ⟨-, -, -, -, heps⟩ := prmP_R c hc d T hT G R δ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [prmP_theta]
  exact prmP_tail_gen _ _ _ _ _ hT1 (prmP_Ns_ge c d T hd hT δ) hd1 hδ hδ1 heps

theorem prmP_err (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) (hnT : n ≤ T) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : ((NSI.mkAP c d T G R δ).sp.b - 1) / 2 * X ^ 2 +
        (NSI.mkAP c d T G R δ).sp.mu * ((NSI.mkAP c d T G R δ).sp.s - 1) / 2 * Y ^ 2 ≤
      2 * Bsg (NSI.mkAP c d T G R δ).sp d (NSI.mkAP c d T G R δ).theta n) :
    X + (d : ℝ) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.s) * Y ≤ (NSI.mkAP c d T G R δ).eps / 128 := by
  obtain ⟨hD, -, -, -, -⟩ := prmP_nat c hc d T hT δ
  obtain ⟨-, -, -, -, hbm⟩ := prmP_ab c hc d T hT G R δ
  obtain ⟨hR1, hR1T, hRb, -, heps⟩ := prmP_R c hc d T hT G R δ
  obtain ⟨hL1, hL2⟩ := prmP_L1 c d T δ
  obtain ⟨bT, bd, bLD, bNs, bD0⟩ := prmP_B c d T δ
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnT' : (n : ℝ) ≤ T := by exact_mod_cast hnT
  have hLr : (1 : ℝ) ≤ (NSI.mkNat c d T δ).L := by exact_mod_cast hL1
  have hLD0 : (0 : ℝ) ≤ (NSI.mkNat c d T δ).LD := Nat.cast_nonneg _
  have hNs0 : (0 : ℝ) ≤ (NSI.mkNat c d T δ).Ns := Nat.cast_nonneg _
  have hD00 : (0 : ℝ) ≤ c.D0 := Nat.cast_nonneg _
  have hNs20 := prmP_Ns_ge c d T hd hT δ
  set B : ℝ := ((NSI.mkNat c d T δ).BIG : ℝ) with hBdef
  have hB16 : 16 ≤ B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hTB : (T : ℝ) ≤ B := by linarith
  have h64 : 64 ≤ B := by linarith
  have hLB : ((NSI.mkNat c d T δ).L : ℝ) ≤ B := by linarith

  have hρ0 : 0 < (NSI.mkAP c d T G R δ).sp.rho := by rw [prmP_rho]; linarith
  have hρB : (NSI.mkAP c d T G R δ).sp.rho ≤ B := by rw [prmP_rho]; linarith
  have hθ0 : 0 ≤ (NSI.mkAP c d T G R δ).theta := by rw [prmP_theta]; exact Real.sqrt_nonneg _
  have hθB : (NSI.mkAP c d T G R δ).theta ≤ B ^ 2 := by
    rw [prmP_theta]
    have hM0 : 0 < (T : ℝ) * (NSI.mkNat c d T δ).Ns * d := by
      have : (0 : ℝ) < (NSI.mkNat c d T δ).Ns := lt_of_lt_of_le (by norm_num) hNs20
      positivity
    have hMB : 4 * ((T : ℝ) * (NSI.mkNat c d T δ).Ns * d) ≤ B ^ 3 := by
      calc 4 * ((T : ℝ) * (NSI.mkNat c d T δ).Ns * d)
          = (T : ℝ) * (NSI.mkNat c d T δ).Ns * (4 * d) := by ring
        _ ≤ B * B * B := by gcongr <;> linarith
        _ = B ^ 3 := by ring
    have hLD : Real.log (1 / δ) ≤ (NSI.mkNat c d T δ).LD := by
      rw [prmP_LD]; exact Nat.le_ceil _
    exact prmP_theta_le _ _ _ _ _ _ hM0 hLD hMB (by linarith) hB16

  have hsig0 : 0 < (NSI.mkAP c d T G R δ).sp.sig := by
    rw [prmP_sig]
    have : 0 < (NSI.mkAP c d T G R δ).eps := lt_of_lt_of_le (by positivity) heps
    have : 0 < (NSI.mkAP c d T G R δ).sp.Rb := lt_of_lt_of_le (by positivity) hRb
    positivity
  have hsig : 1 ≤ B ^ 3 * (NSI.mkAP c d T G R δ).sp.sig := by
    rw [prmP_sig]; exact prmP_sig_ge _ _ _ _ hT1 hTB h64 heps hRb

  have hK : B ^ 100 ≤ ((NSI.mkNat c d T δ).K2 : ℝ) := by
    rw [prmP_K2, Nat.cast_pow]
    exact pow_le_pow_right₀ hB1 hc.kSG
  have hBs := prmP_core B _ _ (d : ℝ) (T : ℝ) (n : ℝ) _ _ _ _ _ hB16 hρ0 hρB hθ0 hθB hd1
    (by linarith) hn0 hnT' (by linarith) hsig0 hsig (prmP_M c d T G R δ) rfl hK
    (prmP_step c d T G R δ)

  have hDr0 : (0 : ℝ) < (NSI.mkNat c d T δ).D := by exact_mod_cast hD
  have hDB : ((NSI.mkNat c d T δ).D : ℝ) ≤ B ^ 3 := by
    rw [prmP_D]; push_cast
    calc (c.D0 : ℝ) * T * (NSI.mkNat c d T δ).L ≤ B * B * B := by gcongr; linarith
      _ = B ^ 3 := by ring
  have hmu : 1 ≤ B ^ 5 * ((NSI.mkAP c d T G R δ).sp.mu * ((NSI.mkAP c d T G R δ).sp.s - 1)) := by
    rw [prmP_mu, prmP_s]; exact prmP_musm _ _ _ _ _ hT1 hTB hLr hLB hRb hR1 hR1T
  have hmu0 : 0 ≤ (NSI.mkAP c d T G R δ).sp.mu * ((NSI.mkAP c d T G R δ).sp.s - 1) := by
    rw [prmP_mu, prmP_s]
    have : (0 : ℝ) ≤ 1 / ((NSI.mkNat c d T δ).L : ℝ) := by positivity
    have : 1 + 1 / ((NSI.mkNat c d T δ).L : ℝ) - 1 = 1 / ((NSI.mkNat c d T δ).L : ℝ) := by ring
    rw [this]; positivity
  have hdf : (d : ℝ) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.s) ≤ B := by
    have hs0 : 0 < (NSI.mkAP c d T G R δ).sp.s := by rw [prmP_s]; positivity
    calc (d : ℝ) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.s) ≤ (d : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hd1 (by have := one_div_pos.mpr hs0; linarith)
      _ ≤ B := by rw [Real.rpow_one]; linarith
  have he : 1 ≤ B * (NSI.mkAP c d T G R δ).eps := by
    rw [div_le_iff₀ (by linarith)] at heps
    nlinarith
  unfold Bsg at hXY
  rw [prmP_K] at hXY
  exact prmP_fin B _ _ _ _ _ X Y _ _ hB16 hBs hbm hDB hDr0 hmu hmu0 hX hY hXY hdf he

end NSI.SOLVE.P

namespace NSI.SOLVE

theorem prm_basic (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 ≤ (NSI.mkAP c d T G R δ).sp.a ∧ (NSI.mkAP c d T G R δ).sp.a ≤ (NSI.mkAP c d T G R δ).sp.b ∧
    1 < (NSI.mkAP c d T G R δ).sp.b ∧ (NSI.mkAP c d T G R δ).sp.b ≤ 2 ∧
    1 < (NSI.mkAP c d T G R δ).sp.s ∧ (NSI.mkAP c d T G R δ).sp.s ≤ 2 ∧
    0 < (NSI.mkAP c d T G R δ).sp.mu ∧ (NSI.mkAP c d T G R δ).sp.mu ≤ 1 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.eta ∧ (NSI.mkAP c d T G R δ).sp.eta ≤ 1 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.R1 ∧ 0 ≤ (NSI.mkAP c d T G R δ).sp.Rb ∧
    (NSI.mkAP c d T G R δ).sp.R1 ^ 2 + (NSI.mkAP c d T G R δ).sp.Rb ^ 2 ≤
      (NSI.mkAP c d T G R δ).sp.rho ^ 2 ∧
    0 ≤ (NSI.mkAP c d T G R δ).sp.rho ∧
    0 < (NSI.mkAP c d T G R δ).sp.sig ∧ 0 < (NSI.mkAP c d T G R δ).sp.step ∧
    0 < (NSI.mkAP c d T G R δ).sp.K ∧ 0 ≤ (NSI.mkAP c d T G R δ).theta ∧
    ((d : ℝ) * (NSI.mkAP c d T G R δ).sp.rho ^ 2 +
        2 * (NSI.mkAP c d T G R δ).theta * Real.sqrt d * (NSI.mkAP c d T G R δ).sp.rho) /
        (NSI.mkAP c d T G R δ).sp.sig + 1 ≤ (NSI.mkAP c d T G R δ).sp.M :=
  P.prmP_basic c hc d T G R δ hd hT hδ hδ1

theorem prm_err (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) (hnT : n ≤ T) (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hXY : ((NSI.mkAP c d T G R δ).sp.b - 1) / 2 * X ^ 2 +
        (NSI.mkAP c d T G R δ).sp.mu * ((NSI.mkAP c d T G R δ).sp.s - 1) / 2 * Y ^ 2 ≤
      2 * Bsg (NSI.mkAP c d T G R δ).sp d (NSI.mkAP c d T G R δ).theta n) :
    X + (d : ℝ) ^ (1 - 1 / (NSI.mkAP c d T G R δ).sp.s) * Y ≤ (NSI.mkAP c d T G R δ).eps / 128 :=
  P.prmP_err c hc d T G R δ hd hT hδ hδ1 n hnT X Y hX hY hXY

theorem prm_tail (c : NSI.Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    4 * (d : ℝ) * Real.exp (-(NSI.mkAP c d T G R δ).theta ^ 2 / 2) ≤
      (NSI.mkAP c d T G R δ).eps / 128 :=
  P.prmP_tail c hc d T G R δ hd hT hδ hδ1

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE.M

variable {α : Type*} [MeasurableSpace α] {d : ℕ}

@[fun_prop] theorem msM_sgnR : Measurable NSI.sgnR := by
  unfold NSI.sgnR
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

@[fun_prop] theorem msM_nrm (e : ℝ) : Measurable (NSI.nrm e : Vec d → ℝ) := by
  unfold NSI.nrm NSI.powSum
  fun_prop

@[fun_prop] theorem msM_dotV {U V : α → Vec d} (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => NSI.dotV (U x) (V x)) := by
  unfold NSI.dotV
  fun_prop

@[fun_prop] theorem msM_posP : Measurable NSI.posP := by
  unfold NSI.posP
  fun_prop

theorem msM_ind {f : α → ℝ} (hf : Measurable f) : Measurable (fun x => NSI.ind (0 < f x)) := by
  unfold NSI.ind
  exact Measurable.ite (measurableSet_lt measurable_const hf) measurable_const measurable_const

@[fun_prop] theorem msM_smul {c : α → ℝ} {U : α → Vec d} (hc : Measurable c) (hU : Measurable U) :
    Measurable (fun x => c x • U x) := by
  fun_prop

@[fun_prop] theorem msM_cutVal (C : ℕ → Vec d × ℝ) (i : ℕ) {U : α → Vec d} (hU : Measurable U) :
    Measurable (fun x => NSI.cutVal C i (U x)) := by
  unfold NSI.cutVal
  fun_prop

@[fun_prop] theorem msM_gradNorm (e : ℝ) {U : α → Vec d} (hU : Measurable U) :
    Measurable (fun x => NSI.gradNorm e (U x)) := by
  unfold NSI.gradNorm
  fun_prop

@[fun_prop] theorem msM_gradHalfSq (e : ℝ) {U : α → Vec d} (hU : Measurable U) :
    Measurable (fun x => NSI.gradHalfSq e (U x)) := by
  unfold NSI.gradHalfSq
  fun_prop

@[fun_prop] theorem msM_Phi (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) {G U V : α → Vec d}
    (hG : Measurable G) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => NSI.Phi P n C h (G x) (U x) (V x)) := by
  unfold NSI.Phi NSI.Fobj NSI.pen
  fun_prop

theorem msM_foldl_max (l : List ℕ) (F : ℕ → α → ℝ) (hF : ∀ i, Measurable (F i)) :
    ∀ (I : α → ℝ), Measurable I → Measurable (fun x => l.foldl (fun m i => max m (F i x)) (I x)) := by
  induction l with
  | nil => intro I hI; simpa using hI
  | cons a l ih => intro I hI; simp only [List.foldl_cons]; exact ih _ (hI.max (hF a))

@[fun_prop] theorem msM_viol (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) {U V : α → Vec d}
    (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => NSI.viol P n C h (U x) (V x)) := by
  unfold NSI.viol
  exact msM_foldl_max (List.range n) (fun i x => NSI.cutVal C i (U x + V x) - h)
    (fun i => by fun_prop) _ (by fun_prop)

theorem msM_subgrad (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) {G U V : α → Vec d}
    (hG : Measurable G) (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => NSI.subgrad P n C h (G x) (U x) (V x)) := by
  unfold NSI.subgrad
  dsimp only
  have hc : ∀ i, Measurable (fun x => NSI.ind (0 < NSI.cutVal C i (U x + V x) - h)) :=
    fun i => msM_ind (by fun_prop)
  have h1 : Measurable (fun x => NSI.ind (0 < NSI.nrm 1 (U x) - P.R1)) := msM_ind (by fun_prop)
  have h2 : Measurable (fun x => NSI.ind (0 < NSI.nrm P.a (U x + V x) - 1)) := msM_ind (by fun_prop)
  have h3 : Measurable (fun x => NSI.ind (0 < NSI.nrm P.b (V x) - P.Rb)) := msM_ind (by fun_prop)
  refine Measurable.prodMk ?_ ?_ <;> fun_prop

theorem msM_projB (ρ : ℝ) {U V : α → Vec d} (hU : Measurable U) (hV : Measurable V) :
    Measurable (fun x => NSI.projB ρ (U x) (V x)) := by
  unfold NSI.projB
  dsimp only
  refine Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) ?_ ?_
  · refine Measurable.prodMk ?_ ?_ <;> fun_prop
  · exact hU.prodMk hV

def msM_SGM (F : α → NSI.SGState d) : Prop :=
  Measurable (fun x => (F x).u) ∧ Measurable (fun x => (F x).v) ∧
    Measurable (fun x => (F x).bu) ∧ Measurable (fun x => (F x).bv) ∧
    Measurable (fun x => (F x).bval)

theorem msM_step (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) {G : α → Vec d}
    (hG : Measurable G) {F : α → NSI.SGState d} (hF : msM_SGM F) :
    msM_SGM (fun x => NSI.sgStep P n C h (G x) (F x)) := by
  obtain ⟨hu, hv, hbu, hbv, hb⟩ := hF
  have hφ : Measurable (fun x => NSI.Phi P n C h (G x) (F x).u (F x).v) := msM_Phi P n C h hG hu hv
  have hξ := msM_subgrad P n C h hG hu hv
  have hw : Measurable (fun x => NSI.projB P.rho
      ((F x).u - P.step • (NSI.subgrad P n C h (G x) (F x).u (F x).v).1)
      ((F x).v - P.step • (NSI.subgrad P n C h (G x) (F x).u (F x).v).2)) :=
    msM_projB P.rho (hu.sub (hξ.fst.const_smul P.step)) (hv.sub (hξ.snd.const_smul P.step))
  have hset : MeasurableSet
      {x | decide (NSI.Phi P n C h (G x) (F x).u (F x).v < (F x).bval) = true} := by
    simp only [decide_eq_true_eq]
    exact measurableSet_lt hφ hb
  exact ⟨hw.fst, hw.snd, Measurable.ite hset hu hbu, Measurable.ite hset hv hbv,
    Measurable.ite hset hφ hb⟩

theorem msM_iter (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) {s0 : Vec d → NSI.SGState d}
    (hs0 : msM_SGM s0) : ∀ k : ℕ, msM_SGM (fun g => (NSI.sgStep P n C h g)^[k] (s0 g)) := by
  intro k
  induction k with
  | zero => exact hs0
  | succ k ih =>
    have e : (fun g => (NSI.sgStep P n C h g)^[k + 1] (s0 g)) =
        fun g => NSI.sgStep P n C h g ((NSI.sgStep P n C h g)^[k] (s0 g)) :=
      funext fun g => Function.iterate_succ_apply' _ _ _
    rw [e]
    exact msM_step P n C h measurable_id ih

theorem msM_solveSample (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (fun g => NSI.solveSample P n C h Γ y g) := by
  set w0 := NSI.slaterLift P Γ y
  have hs0 : msM_SGM (fun g : Vec d =>
      (⟨w0.1, w0.2, w0.1, w0.2, NSI.Phi P n C h g w0.1 w0.2⟩ : NSI.SGState d)) :=
    ⟨measurable_const, measurable_const, measurable_const, measurable_const,
      msM_Phi P n C h measurable_id measurable_const measurable_const⟩
  obtain ⟨-, -, hbu, hbv, -⟩ := msM_iter P n C h hs0 P.K
  have hV := msM_viol P n C h hbu hbv
  unfold NSI.solveSample
  dsimp only
  fun_prop

theorem msM_tail1 (θ : ℝ) (hθ : 0 ≤ θ) :
    (gaussianReal 0 1).real {x : ℝ | θ < |x|} ≤ 2 * Real.exp (-θ ^ 2 / 2) := by
  set μ := gaussianReal 0 1
  have hsub : {x : ℝ | θ < |x|} ⊆ {x | θ ≤ id x} ∪ {x | θ ≤ (fun x : ℝ => -x) x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_total 0 x with h | h
    · left; simp only [Set.mem_ofPred_eq, id]; rw [abs_of_nonneg h] at hx; linarith
    · right; simp only [Set.mem_ofPred_eq]; rw [abs_of_nonpos h] at hx; linarith
  have h1 : μ.real {x | θ ≤ id x} ≤ Real.exp (-θ ^ 2 / 2) := by
    have := measure_ge_le_exp_mul_mgf (μ := μ) (X := id) θ hθ
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) θ)
    rw [mgf_id_gaussianReal] at this
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : μ.real {x | θ ≤ (fun x : ℝ => -x) x} ≤ Real.exp (-θ ^ 2 / 2) := by
    have hi : Integrable (fun x : ℝ => Real.exp (θ * -x)) μ := by
      simpa [mul_neg, neg_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-θ)
    have := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun x : ℝ => -x) θ hθ hi
    have hm : mgf (fun x : ℝ => -x) μ θ = mgf id μ (-θ) := by
      simp only [mgf, id, mul_neg, neg_mul]
    rw [hm, mgf_id_gaussianReal] at this
    refine this.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; push_cast; ring
  calc μ.real {x : ℝ | θ < |x|} ≤ μ.real ({x | θ ≤ id x} ∪ {x | θ ≤ (fun x : ℝ => -x) x}) :=
        measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

theorem msM_isProb {d : ℕ} : IsProbabilityMeasure (gaussian d) := by
  unfold gaussian; infer_instance

theorem msM_gauss_tail {d : ℕ} (θ : ℝ) (hθ : 0 ≤ θ) :
    ((gaussian d) {g : Vec d | θ < NSI.supAbs g}).toReal ≤ 2 * d * Real.exp (-θ ^ 2 / 2) := by
  have := msM_isProb (d := d)
  have hsub : {g : Vec d | θ < NSI.supAbs g} ⊆ ⋃ k, {g : Vec d | θ < |g k|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg
    by_contra hc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hc
    have : NSI.supAbs g ≤ θ := Real.iSup_le hc hθ
    linarith
  have hk : ∀ k : Fin d, (gaussian d).real {g : Vec d | θ < |g k|} ≤ 2 * Real.exp (-θ ^ 2 / 2) := by
    intro k
    have hmp := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) k
    have hpre : {g : Vec d | θ < |g k|} = Function.eval k ⁻¹' {x : ℝ | θ < |x|} := rfl
    have hms : MeasurableSet {x : ℝ | θ < |x|} := measurableSet_lt measurable_const measurable_abs
    rw [hpre, gaussian, measureReal_def, hmp.measure_preimage hms.nullMeasurableSet]
    exact msM_tail1 θ hθ
  calc ((gaussian d) {g : Vec d | θ < NSI.supAbs g}).toReal
      = (gaussian d).real {g : Vec d | θ < NSI.supAbs g} := rfl
    _ ≤ (gaussian d).real (⋃ k, {g : Vec d | θ < |g k|}) := measureReal_mono hsub
    _ ≤ ∑ k, (gaussian d).real {g : Vec d | θ < |g k|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin d, 2 * Real.exp (-θ ^ 2 / 2) := Finset.sum_le_sum (fun k _ => hk k)
    _ = 2 * d * Real.exp (-θ ^ 2 / 2) := by simp; ring

theorem msM_supAbs_meas {d : ℕ} : Measurable (NSI.supAbs : Vec d → ℝ) := by
  unfold NSI.supAbs
  exact Measurable.iSup (fun i => (measurable_pi_apply i).abs)

theorem msM_bad_meas {d : ℕ} (θ : ℝ) : MeasurableSet {g : Vec d | θ < NSI.supAbs g} :=
  measurableSet_lt measurable_const msM_supAbs_meas

theorem msM_integrable {d : ℕ} {a : ℝ} (ha : 1 ≤ a) (f : Vec d → Vec d) (hf : Measurable f)
    (h : ∀ g, NSI.nrm a (f g) ≤ 1) : Integrable f (gaussian d) := by
  have := msM_isProb (d := d)
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (fun g => ?_))
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => ?_)
  rw [Real.norm_eq_abs]
  exact (NSI.abs_le_nrm (by linarith) (f g) i).trans (h g)

theorem msM_nrm_eq_norm {d : ℕ} {b : ℝ} (hb : 1 ≤ b) [Fact (1 ≤ ENNReal.ofReal b)] (x : Vec d) :
    NSI.nrm b x = ‖(PiLp.continuousLinearEquiv (ENNReal.ofReal b) ℝ (fun _ : Fin d => ℝ)).symm x‖ := by
  rw [NSI.nrm_eq_lpNorm hb]
  rfl

theorem msM_integral_close {d : ℕ} {a b A θ : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hA : 0 ≤ A)
    (f1 f2 : Vec d → Vec d) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (h1 : ∀ g, NSI.nrm a (f1 g) ≤ 1) (h2 : ∀ g, NSI.nrm a (f2 g) ≤ 1)
    (hgood : ∀ g, NSI.supAbs g ≤ θ → NSI.nrm b (f1 g - f2 g) ≤ A) :
    NSI.nrm b ((∫ g, f1 g ∂(gaussian d)) - ∫ g, f2 g ∂(gaussian d)) ≤
      A + 2 * ((gaussian d) {g : Vec d | θ < NSI.supAbs g}).toReal := by
  have := msM_isProb (d := d)
  have hb : 1 ≤ b := ha.trans hab
  have : Fact (1 ≤ ENNReal.ofReal b) := ⟨ENNReal.one_le_ofReal.2 hb⟩
  set L := (PiLp.continuousLinearEquiv (ENNReal.ofReal b) ℝ (fun _ : Fin d => ℝ)).symm
  set S := {g : Vec d | θ < NSI.supAbs g}
  have hS : MeasurableSet S := msM_bad_meas θ
  rw [← integral_sub (msM_integrable ha f1 hf1 h1) (msM_integrable ha f2 hf2 h2),
    msM_nrm_eq_norm hb, ← ContinuousLinearEquiv.integral_comp_comm]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ g, ‖L (f1 g - f2 g)‖ ≤ A + 2 * S.indicator 1 g := by
    intro g
    rw [← msM_nrm_eq_norm hb]
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem hg, Pi.one_apply, sub_eq_add_neg]
      have e1 := NSI.nrm_add_le hb (f1 g) (-f2 g)
      rw [NSI.nrm_neg] at e1
      have e2 := NSI.nrm_anti ha hab (f1 g)
      have e3 := NSI.nrm_anti ha hab (f2 g)
      linarith [h1 g, h2 g]
    · rw [Set.indicator_of_notMem hg]
      simp only [S, Set.mem_ofPred_eq, not_lt] at hg
      linarith [hgood g hg]
  have hI : Integrable (fun g => 2 * S.indicator (1 : Vec d → ℝ) g) (gaussian d) :=
    ((integrable_const (1 : ℝ)).indicator hS).const_mul 2
  have hint : Integrable (fun g => A + 2 * S.indicator 1 g) (gaussian d) :=
    (integrable_const A).add hI
  refine (integral_mono_of_nonneg (ae_of_all _ (fun g => norm_nonneg _)) hint
    (ae_of_all _ hpt)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const A) hI,
    integral_const_mul, integral_indicator_one hS]
  simp [measureReal_def]

end NSI.SOLVE.M

namespace NSI.SOLVE

variable {d : ℕ}

theorem meas_solveSample (P : NSI.SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) :
    Measurable (fun g => NSI.solveSample P n C h Γ y g) :=
  M.msM_solveSample P n C h Γ y

theorem gauss_tail (θ : ℝ) (hθ : 0 ≤ θ) :
    ((gaussian d) {g : Vec d | θ < NSI.supAbs g}).toReal ≤ 2 * d * Real.exp (-θ ^ 2 / 2) :=
  M.msM_gauss_tail θ hθ

theorem integral_close {a b A θ : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hA : 0 ≤ A)
    (f1 f2 : Vec d → Vec d) (hf1 : Measurable f1) (hf2 : Measurable f2)
    (h1 : ∀ g, NSI.nrm a (f1 g) ≤ 1) (h2 : ∀ g, NSI.nrm a (f2 g) ≤ 1)
    (hgood : ∀ g, NSI.supAbs g ≤ θ → NSI.nrm b (f1 g - f2 g) ≤ A) :
    NSI.nrm b ((∫ g, f1 g ∂(gaussian d)) - ∫ g, f2 g ∂(gaussian d)) ≤
      A + 2 * ((gaussian d) {g : Vec d | θ < NSI.supAbs g}).toReal :=
  M.msM_integral_close ha hab hA f1 f2 hf1 hf2 h1 h2 hgood

end NSI.SOLVE
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.SOLVE

open NSI

variable {d : ℕ}

theorem cutVal_cont (C : ℕ → Vec d × ℝ) (i : ℕ) : Continuous (fun x : Vec d => cutVal C i x) := by
  unfold cutVal dotV; fun_prop

theorem levelK_compact (P : SP) (ha : 1 ≤ P.a) (n : ℕ) (C : ℕ → Vec d × ℝ) (h : ℝ) :
    IsCompact (levelK P n C h) := by
  have hB : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hB.of_isClosed_subset ?_ ?_
  · have e : levelK P n C h =
        {x : Vec d | nrm P.a x ≤ 1} ∩ ⋂ i : ℕ, ⋂ (_ : i < n), {x | cutVal C i x ≤ h} := by
      ext x; simp [levelK]
    rw [e]
    refine IsClosed.inter (isClosed_le (nrm_continuous (by linarith)) continuous_const) ?_
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le (cutVal_cont C i) continuous_const
  · intro x hx i _
    exact abs_le.1 ((abs_le_nrm (by linarith) x i).trans hx.1)

theorem slater_mem (P : SP) (n : ℕ) (C : ℕ → Vec d × ℝ) (h Γ : ℝ) (y : Vec d) (hsig : 0 < P.sig)
    (hS : SlaterOK P n C h Γ y) : slaterLift P Γ y ∈ liftK P (levelK P n C h) := by
  obtain ⟨S1, S2, S3, S4⟩ := hS
  exact ⟨⟨by linarith, fun i hi => by linarith [S4 i hi]⟩, by linarith, by linarith⟩

theorem hyp_of (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hδ : 0 < δ) (hδ1 : δ < 1) : Hyp (mkAP c d T G R δ).sp := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, -, a19⟩ :=
    prm_basic c hc d T G R δ hd hT hδ hδ1
  have hM0 : 0 ≤ (mkAP c d T G R δ).sp.M := by
    have : 0 ≤ ((d : ℝ) * (mkAP c d T G R δ).sp.rho ^ 2 +
        2 * (mkAP c d T G R δ).theta * Real.sqrt d * (mkAP c d T G R δ).sp.rho) /
        (mkAP c d T G R δ).sp.sig := by
      have := prm_basic c hc d T G R δ hd hT hδ hδ1
      have h18 := this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      apply div_nonneg _ a15.le
      positivity
    linarith
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, hM0⟩

end NSI.SOLVE

namespace NSI

variable {d : ℕ}

theorem chat_close (c : Consts) (hc : c.WF) (d T : ℕ) (G R δ : ℝ) (hd : 0 < d) (hT : 2 ≤ T)
    (hG : 0 < G) (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1) (n : ℕ) (C : ℕ → Vec d × ℝ)
    (h Γ : ℝ) (y : Vec d) (hn : 1 ≤ n) (hnT : n ≤ T) (hC : ∀ i < n, ∀ k, |(C i).1 k| ≤ 1)
    (hS : SlaterOK (mkAP c d T G R δ).sp n C h Γ y) :
    (∀ g, supAbs g ≤ (mkAP c d T G R δ).theta →
      nrm (mkAP c d T G R δ).sp.b (solveSample (mkAP c d T G R δ).sp n C h Γ y g -
        xstar (mkAP c d T G R δ).sp (levelK (mkAP c d T G R δ).sp n C h) g) ≤
          (mkAP c d T G R δ).eps / 128) ∧
    nrm (mkAP c d T G R δ).sp.b (chat (mkAP c d T G R δ).sp n C h Γ y -
      cK (mkAP c d T G R δ).sp (levelK (mkAP c d T G R δ).sp n C h)) ≤
        (mkAP c d T G R δ).eps / 64 := by
  set A := mkAP c d T G R δ
  set P := A.sp
  have H : SOLVE.Hyp P := SOLVE.hyp_of c hc d T G R δ hd hT hδ hδ1
  have hMb := (SOLVE.prm_basic c hc d T G R δ hd hT hδ hδ1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hθ := (SOLVE.prm_basic c hc d T G R δ hd hT hδ hδ1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set K := levelK P n C h
  have hKc : IsCompact K := SOLVE.levelK_compact P H.ha n C h
  have hKv : Convex ℝ K := SOLVE.levelK_convex P H.ha n C h
  have hne : (liftK P K).Nonempty := ⟨_, SOLVE.slater_mem P n C h Γ y H.hsig hS⟩
  obtain ⟨hopt, -, hcont⟩ :=
    wstar_spec P H.ha H.hb1 H.hb2 H.hs1 H.hs2 H.hmu0 K hKc hKv hne
  have part1 : ∀ g, supAbs g ≤ A.theta →
      nrm P.b (solveSample P n C h Γ y g - xstar P K g) ≤ A.eps / 128 := by
    intro g hg
    obtain ⟨X, Y, hX, hY, hXY, hle⟩ :=
      SOLVE.core P H n C hC h Γ A.theta y g hg hMb hS (wstar P K g) (hopt g)
    exact hle.trans (SOLVE.prm_err c hc d T G R δ hd hT hδ hδ1 n hnT X Y hX hY hXY)
  refine ⟨part1, ?_⟩
  have htail := SOLVE.prm_tail c hc d T G R δ hd hT hδ hδ1
  have hexp : 0 < 4 * (d : ℝ) * Real.exp (-A.theta ^ 2 / 2) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have heps : 0 ≤ A.eps / 128 := by linarith
  have hmeas2 : Measurable (fun g => xstar P K g) := by
    unfold xstar
    exact ((continuous_fst.comp hcont).add (continuous_snd.comp hcont)).measurable
  have hI := SOLVE.integral_close (d := d) (θ := A.theta) H.ha H.hab heps
    (fun g => solveSample P n C h Γ y g) (fun g => xstar P K g)
    (SOLVE.meas_solveSample P n C h Γ y) hmeas2
    (fun g => (solve_feasible P H.ha H.hb1.le H.hsig n C h Γ y g hS).1.1)
    (fun g => (hopt g).1.1.1) part1
  have hG := SOLVE.gauss_tail (d := d) A.theta hθ
  unfold chat cK
  refine hI.trans ?_
  linarith

end NSI
end


