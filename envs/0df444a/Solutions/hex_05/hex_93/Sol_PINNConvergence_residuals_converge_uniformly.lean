-- Prove2me | solution 1 for PINNConvergence.residuals_converge_uniformly
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:33:17.776125+00:00
-- url     : https://prove2.me/submissions/a403fd6f-6b9f-4b10-a45c-6863e7148634

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PINNConvergence_Basic

open MeasureTheory Filter Topology

namespace PINNConvergence

theorem _root_.solution {d : ℕ} (hd : 2 ≤ d) (U Gam : Set (Rd d))
    (μr μb : Measure (Rd d)) (cr Cr cb Cb : ℝ) (hA1 : DataDistAssumption U Gam μr μb cr Cr cb Cb)
    (α : ℝ) (k : ℕ) (Lop Bop : (Rd d → ℝ) → Rd d → ℝ) (f g : Rd d → ℝ)
    (lr lb : ℝ) (hl : 0 < lr ∧ 0 < lb) (mb : ℕ → ℕ) (hmb : ∀ m, 1 ≤ mb m)
    (hrate : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ K * (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)))
    (hrate' : ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → (mb m : ℝ) ^ ((d : ℝ) / ((d : ℝ) - 1)) ≤ K * m)
    (lrR lbR : ℕ → ℝ) (hR : RegWeightCondition d α lr lb cr Cr cb Cb mb lrR lbR)
    {Smp : Type*} [MeasurableSpace Smp] (P : Measure Smp) [IsProbabilityMeasure P]
    (XR : ∀ m : ℕ, Smp → Fin m → Rd d) (XB : ∀ m : ℕ, Smp → Fin (mb m) → Rd d)
    (hX : IsIIDSampling P μr μb mb XR XB)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) σ) (H : ℕ → Smp → Set (Rd d → ℝ))
    (hA2 : NetClassAssumption σ k α U Gam Lop Bop f g lr lb mb XR XB H)
    (h : ℕ → Smp → Rd d → ℝ)
    (hmin : ∀ m : ℕ, 1 ≤ m → ∀ ω, h m ω ∈ H m ω ∧ ∀ h' ∈ H m ω,
      holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
        holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) h') :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun m => Lop (h m ω)) f atTop U ∧
      TendstoUniformlyOn (fun m => Bop (h m ω)) g atTop Gam := by
  classical
  have cmp (ω : Smp) : ∃ R B : ENNReal, R < ⊤ ∧ B < ⊤ ∧ ∀ m : ℕ, 1 ≤ m →
      holderRegLoss α U Gam Lop Bop f g lr lb (lrR m) (lbR m) (XR m ω) (XB m ω) (h m ω) ≤
      ENNReal.ofReal (lrR m)*R^2 + ENNReal.ofReal (lbR m)*B^2 := by
    obtain ⟨us,hm,hr,hb⟩ := hA2.2.2.2.2.2 ω
    refine ⟨_,_,hr,hb,?_⟩
    intro m hp
    apply ((hmin m hp ω).2 _ (hm m hp).1).trans
    simp only [holderRegLoss,(hm m hp).2,ENNReal.ofReal_zero,zero_add]
    apply add_le_add <;> apply mul_le_mul_right <;> apply pow_le_pow_left' <;>
      exact le_iSup_of_le m (le_iSup_of_le hp le_rfl)
  have upgrade {S : Set (Rd d)} {μ : Measure (Rd d)} {t : ℕ} {c : ℝ}
      (part : HasCubePartitions S μ c t) (hc : 0 < c) (v : ℕ → Rd d → ℝ)
      (f₀ : Rd d → ℝ)
      (small : Tendsto (fun m => ∫⁻ x, ENNReal.ofReal ((v m x-f₀ x)^2) ∂μ) atTop (𝓝 0))
      (osc : ∀ ε > 0, ∃ r > 0, c*r^t ≤ 1 ∧ ∀ᶠ m in atTop,
        ∀ z x y, x ∈ S → y ∈ S → x ∈ cube z r → y ∈ cube z r →
        |(v m x-f₀ x)-(v m y-f₀ y)| ≤ ε/2) :
      TendstoUniformlyOn v f₀ atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    obtain ⟨r,hr,hcr,ho⟩ := osc ε he
    obtain ⟨K,A,z,hmeas,-,hunion,hcell⟩ := part r hr hcr
    have hp : 0 < ENNReal.ofReal ((ε/2)^2) * ENNReal.ofReal (c*r^t) := by positivity
    filter_upwards [ho,small.eventually (gt_mem_nhds hp)] with m hm hsmall x hx
    by_contra! hbad
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hunion ▸ hx)
    have hsub : A i ⊆ S := hunion ▸ Set.subset_iUnion A i
    have lower : ∀ y ∈ A i, (ε/2)^2 ≤ (v m y-f₀ y)^2 := by
      intro y hy
      have hos := hm (z i) x y hx (hsub hy) ((hcell i).2.1 hi) ((hcell i).2.1 hy)
      rw [Real.dist_eq,abs_sub_comm] at hbad
      have htri := abs_sub_le (v m x-f₀ x) (v m y-f₀ y) 0
      simp only [sub_zero] at htri
      simpa using (sq_le_sq₀ (show 0 ≤ ε/2 by positivity) (abs_nonneg (v m y-f₀ y))).2 (by linarith)
    have point (y : Rd d) : (A i).indicator (fun _ => ENNReal.ofReal ((ε/2)^2)) y ≤
        ENNReal.ofReal ((v m y-f₀ y)^2) := by
      by_cases hy : y ∈ A i
      · simpa [hy] using ENNReal.ofReal_le_ofReal (lower y hy)
      · simp [hy]
    have integ := lintegral_mono (μ := μ) point
    rw [lintegral_indicator (hmeas i),lintegral_const,Measure.restrict_apply_univ] at integ
    exact (not_le_of_gt hsmall) ((mul_le_mul_right (hcell i).2.2 _).trans integ)
  have ds : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have dt : 0 < (d : ℝ) - 1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let p := -α / (d : ℝ)
  let q := (d : ℝ) / ((d : ℝ)-1)
  have hp : p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA2.1.le) ds.le
  have hqp : q*p = -α/((d : ℝ)-1) := by dsimp [p,q]; field_simp <;> ring
  have compare (x y K : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x ≤ K*y) :
      y^p ≤ (K^p)⁻¹*x^p := by
    have hK : 0<K := pos_of_mul_pos_left (hx.trans_le hxy) hy.le
    have hh := Real.rpow_le_rpow_of_nonpos hx hxy hp
    rw [Real.mul_rpow hK.le hy.le] at hh
    rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hK p),mul_comm]
    exact hh
  obtain ⟨K₁,H₁⟩ := hrate
  obtain ⟨K₂,H₂⟩ := hrate'
  have rates (m : ℕ) (hm : 1 ≤ m) :
      (mb m : ℝ)^(-α/((d:ℝ)-1)) ≤ (K₁^p)⁻¹*(m:ℝ)^p ∧
      (m:ℝ)^p ≤ (K₂^p)⁻¹*(mb m:ℝ)^(-α/((d:ℝ)-1)) := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmb m)
    have hbq := Real.rpow_pos_of_pos hb' q
    simpa only [← Real.rpow_mul hb'.le,hqp] using
      And.intro (compare _ _ _ hm' hbq (H₁ m hm)) (compare _ _ _ hbq hm' (H₂ m hm))
  obtain ⟨_,_,_,_,_,_,_,hcr,hCr,hcb,hCb,partR,partB,_,_⟩ := id hA1
  let A := 3 * lr * Real.sqrt d ^ (2*α) * cr ^ (-(2*α)/(d:ℝ))
  let B := 3 * lb * Real.sqrt d ^ (2*α) * cb ^ (-(2*α)/((d:ℝ)-1))
  have Ap : 0 < A := by dsimp [A]; have := hl.1; positivity
  have Bp : 0 < B := by dsimp [B]; have := hl.2; positivity
  obtain ⟨low, K, upper⟩ := hR
  have weight (a b x y C D u v : ℝ) (ha : 0<a) (hb : 0<b) (hx : 0<x)
      (hy : 0<y) (hc : 0<C) (hxy : y ≤ D*x) (hu : a/C*x ≤ u)
      (hv : v ≤ K * max (a/C*x) (b/C*y)) :
      0<u ∧ v ≤ |K| * max 1 (b*D/a) * u := by
    have hu' : 0 < a/C*x := by positivity
    have hmax : 0 ≤ max (a/C*x) (b/C*y) := hu'.le.trans (le_max_left _ _)
    have hT : 0 ≤ max 1 (b*D/a) := zero_le_one.trans (le_max_left _ _)
    refine ⟨hu'.trans_le hu, hv.trans ?_⟩
    calc
      K * _ ≤ |K| * max (a/C*x) (b/C*y) := mul_le_mul_of_nonneg_right (le_abs_self _) hmax
      _ ≤ |K| * (max 1 (b*D/a) * (a/C*x)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply max_le
        · exact le_mul_of_one_le_left hu'.le (le_max_left _ _)
        · calc
            b/C*y ≤ b/C*(D*x) := mul_le_mul_of_nonneg_left hxy (by positivity)
            _ = b*D/a*(a/C*x) := by field_simp <;> ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hu'.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg _) hT)
  let DR := |K| * max 1 (B*(K₁^p)⁻¹/A)
  let DB := |K| * max 1 (A*(K₂^p)⁻¹/B)
  have weights (m : ℕ) (hm : 1 ≤ m) :
      (0 < lrR m ∧ lbR m ≤ DR * lrR m) ∧ (0 < lbR m ∧ lrR m ≤ DB * lbR m) := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
    have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmb m)
    have hc : 0 < constCm d cr Cr cb Cb m (mb m) := by dsimp [constCm]; positivity
    have lo := low m hm
    have hi := upper m hm
    refine ⟨weight A B _ _ _ _ _ _ Ap Bp (Real.rpow_pos_of_pos hm' _) (Real.rpow_pos_of_pos hb' _)
      hc (rates m hm).1 lo.1 ((le_max_right _ _).trans hi), ?_⟩
    apply weight B A _ _ _ _ _ _ Bp Ap (Real.rpow_pos_of_pos hb' _) (Real.rpow_pos_of_pos hm' _)
      hc (rates m hm).2 lo.2
    rw [max_comm (B / _ * _)]
    exact (le_max_left _ _).trans hi
  have cancel (a b D : ℝ) (ha : 0<a) (hb : b ≤ D*a) (X R B : ENNReal)
      (hh : ENNReal.ofReal a * X ≤ ENNReal.ofReal a * R + ENNReal.ofReal b * B) :
      X ≤ R + ENNReal.ofReal D * B := by
    apply (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal a) (by positivity) ENNReal.ofReal_ne_top).mp
    apply hh.trans
    rw [mul_add,← mul_assoc,← ENNReal.ofReal_mul ha.le]
    exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_comm D a ▸ hb)) _)
  have seminorms (ω : Smp) : ∃ SR SB : ENNReal, SR < ⊤ ∧ SB < ⊤ ∧ ∀ m, 1 ≤ m →
      holderConst α U (Lop (h m ω))^2 ≤ SR ∧ holderConst α Gam (Bop (h m ω))^2 ≤ SB := by
    obtain ⟨R,B,hr,hb,hcmp⟩ := cmp ω
    refine ⟨R^2+ENNReal.ofReal DR*B^2,B^2+ENNReal.ofReal DB*R^2,by finiteness,by finiteness,?_⟩
    intro m hm
    obtain ⟨⟨hrp,hbr⟩,⟨hbp,hrb⟩⟩ := weights m hm
    have hi := hcmp m hm
    unfold holderRegLoss at hi
    constructor
    · apply cancel _ _ _ hrp hbr
      exact ((le_add_self).trans (le_self_add)).trans hi
    · apply cancel _ _ _ hbp hrb
      rw [add_comm (ENNReal.ofReal (lbR m)*_)]
      exact (le_add_self).trans hi
  let failP (N : ℕ) := Real.sqrt N * (1 - 1 / Real.sqrt N)^N
  have fail_le (N : ℕ) (hN : 1 ≤ N) : failP N ≤ 362880 / (N:ℝ)^4 := by
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hn : 0 < (N:ℝ) := zero_lt_one.trans_le hN1
    let s := Real.sqrt N
    have hs : 0<s := Real.sqrt_pos.mpr hn
    have h1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hN1
    have hsq : s^2 = N := Real.sq_sqrt hn.le
    have hsN : s ≤ N := by nlinarith only [hsq, mul_nonneg hs.le (sub_nonneg.mpr h1)]
    have hpow := Real.one_sub_div_pow_le_exp_neg hsN
    have hdiv : s/(N:ℝ) = 1/s := by rw [←hsq]; field_simp
    rw [hdiv,Real.exp_neg] at hpow
    have hfac := Real.pow_div_factorial_le_exp s hs.le 9
    norm_num [Nat.factorial] at hfac
    change s*_ ≤ _
    apply (mul_le_mul_of_nonneg_left hpow hs.le).trans
    rw [←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),←hsq]
    nlinarith only [hfac]
  have q2 : q ≤ 2 := by
    apply (div_le_iff₀ dt).2
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have fail_mb (m : ℕ) (hm : 1 ≤ m) : failP (mb m) ≤ (362880 * K₁^2) / (m:ℝ)^2 := by
    have hmb1 : (1:ℝ) ≤ mb m := by exact_mod_cast hmb m
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hK := pos_of_mul_pos_left (hm'.trans_le (H₁ m hm)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsq := (H₁ m hm).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hmb1 q2) hK.le)
    rw [Real.rpow_two] at hsq
    apply (fail_le _ (hmb m)).trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [(sq_le_sq₀ hm'.le (hm'.le.trans hsq)).2 hsq]
  have dataHolder {S : Set (Rd d)} {v : Rd d → ℝ} (hv : IsHolderCk 0 α S v) :
      holderConst α S v < ⊤ := by
    simpa only [holderConst, ← dist_eq_norm, dist_iteratedFDerivWithin_zero] using hv.2.2
  let rad (c : ℝ) (s N : ℕ) := Real.sqrt d * c ^ (-(1:ℝ)/s) * (N:ℝ)^(-(1:ℝ)/(2*s))
  let factor (N : ℕ) := 1 - Real.sqrt N * (1 - 1 / Real.sqrt N)^N
  let Good (S : Set (Rd d)) (c : ℝ) (s N : ℕ) := {xs : Fin N → Rd d |
    (∀ i, xs i ∈ S) ∧ ∀ x ∈ S, ∃ j, dist x (xs j) ≤ rad c s N}
  have h_cube_dist (ε : ℝ) (hε_pos : 0<ε) : ∀ (z₀ x y : Rd d), x ∈ cube z₀ ε → y ∈ cube z₀ ε →
      dist x y ≤ Real.sqrt d * ε := by
    intro z₀ x y hx hy
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have h_coord : ∀ i : Fin d, ‖(x - y) i‖ ^ 2 ≤ ε ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      have hxi : |x i - z₀ i| ≤ ε / 2 := hx i
      have hyi : |y i - z₀ i| ≤ ε / 2 := hy i
      have h_abs : |x i - y i| ≤ ε := by
        calc |x i - y i| = |(x i - z₀ i) - (y i - z₀ i)| := by rw [sub_sub_sub_cancel_right]
          _ ≤ |x i - z₀ i| + |y i - z₀ i| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hxi hyi
          _ = ε := add_halves ε
      exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    calc Real.sqrt (∑ i : Fin d, ‖(x - y) i‖ ^ 2)
      _ ≤ Real.sqrt (∑ _i : Fin d, ε ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => h_coord i)
      _ = Real.sqrt ((d : ℝ) * ε ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = Real.sqrt d * Real.sqrt (ε ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) (ε ^ 2)
      _ = Real.sqrt d * ε := by rw [Real.sqrt_sq hε_pos.le]
  have prob {s : ℕ} (hs : 1 ≤ s) (X : Set (Rd d)) (μ : Measure (Rd d))
      (hμ1 : IsProbabilityMeasure μ) (hsupp : ∀ᵐ x ∂μ, x ∈ X)
      (c : ℝ) (hc : 0 < c) (hpart : HasCubePartitions X μ c s) (N : ℕ) (hN : 1 ≤ N) :
      ENNReal.ofReal (factor N) ≤ Measure.pi (fun _ : Fin N => μ) (Good X c s N) := by
    haveI : IsProbabilityMeasure μ := hμ1
    let ε : ℝ := c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsqrtN_ge_one : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hN_ge_one
    have hε_pos : 0 < ε := mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hN_pos _)
    have hp_eq : c * ε ^ s = 1 / Real.sqrt N := by
      rw [← Real.rpow_natCast ε s]
      dsimp [ε]
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul hN_pos.le]
      have hexp1 : -(1 : ℝ) / s * s = -1 := div_mul_cancel₀ (-1) hs_ne
      have hexp2 : -(1 : ℝ) / (2 * s) * s = -(1 : ℝ) / 2 := by
        rw [← div_div, div_mul_cancel₀ _ hs_ne]
      rw [hexp1, hexp2, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        neg_div, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hp_pos : 0 < c * ε ^ s := by
      rw [hp_eq]
      positivity
    have hp_le_one : c * ε ^ s ≤ 1 := by
      rw [hp_eq]
      exact div_le_one_of_le₀ hsqrtN_ge_one hsqrtN_pos.le
    obtain ⟨K, P, z, hP_meas, hP_disj, hP_union, hP_prop⟩ := hpart ε hε_pos hp_le_one
    have hK_mul : ENNReal.ofReal ((K : ℝ) * (c * ε ^ s)) ≤ 1 := by
      calc ENNReal.ofReal ((K : ℝ) * (c * ε ^ s))
        _ = ∑ _j : Fin K, ENNReal.ofReal (c * ε ^ s) := by
          simp [ENNReal.ofReal_mul (Nat.cast_nonneg K), nsmul_eq_mul]
        _ ≤ ∑ j : Fin K, μ (P j) := Finset.sum_le_sum fun j _ => (hP_prop j).2.2
        _ = μ (⋃ j ∈ (Finset.univ : Finset (Fin K)), P j) :=
            (measure_biUnion_finset (fun i _ j _ hij => hP_disj hij) (fun j _ => hP_meas j)).symm
        _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hK_le : (K : ℝ) ≤ Real.sqrt N := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one, hp_eq, mul_one_div,
        div_le_one hsqrtN_pos] at hK_mul
      exact hK_mul
    let ν : Measure (Fin N → Rd d) := Measure.pi (fun _ : Fin N => μ)
    let B : Fin K → Set (Fin N → Rd d) := fun k => Set.pi Set.univ (fun _ : Fin N => (P k)ᶜ)
    have hB_meas : ∀ k : Fin K, MeasurableSet (B k) :=
      fun k => MeasurableSet.univ_pi fun _ => (hP_meas k).compl
    have hB_prob : ∀ k : Fin K, ν (B k) ≤ ENNReal.ofReal ((1 - c * ε ^ s) ^ N) := by
      intro k
      dsimp [ν, B]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h_compl : μ ((P k)ᶜ) ≤ ENNReal.ofReal (1 - c * ε ^ s) := by
        rw [prob_compl_eq_one_sub (hP_meas k), ENNReal.ofReal_sub _ hp_pos.le, ENNReal.ofReal_one]
        exact tsub_le_tsub_left (hP_prop k).2.2 1
      rw [ENNReal.ofReal_pow (sub_nonneg.mpr hp_le_one)]
      gcongr
    have hB_union : ν (⋃ k : Fin K, B k) ≤
        ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
      have h1 : (⋃ k : Fin K, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin K)), B k := by simp
      rw [h1]
      calc ν (⋃ k ∈ (Finset.univ : Finset (Fin K)), B k)
        _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)), ν (B k) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin K)), ENNReal.ofReal ((1 - c * ε ^ s) ^ N) :=
            Finset.sum_le_sum fun k _ => hB_prob k
        _ = ENNReal.ofReal ((K : ℝ) * (1 - c * ε ^ s) ^ N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
            rw [hp_eq]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hK_le (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
    have h_sub : (⋃ k : Fin K, B k)ᶜ ⊆
        {xs : Fin N → Rd d | ∀ x ∈ X, ∃ j : Fin N, dist x (xs j) ≤
          Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} := by
      intro xs hxs x hx
      rw [← hP_union, Set.mem_iUnion] at hx
      obtain ⟨k, hxk⟩ := hx
      rw [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hxs
      have hxs_k : xs ∉ B k := hxs k
      dsimp [B] at hxs_k
      rw [Set.mem_univ_pi, not_forall] at hxs_k
      obtain ⟨j, hj⟩ := hxs_k
      rw [Set.mem_compl_iff, not_not] at hj
      refine ⟨j, ?_⟩
      rw [mul_assoc]
      exact h_cube_dist ε hε_pos (z k) x (xs j) ((hP_prop k).2.1 hxk) ((hP_prop k).2.1 hj)
    calc ENNReal.ofReal (1 - Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N)
      _ = 1 - ENNReal.ofReal (Real.sqrt N * (1 - 1 / Real.sqrt N) ^ N) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_sub 1 (mul_nonneg (Real.sqrt_nonneg N)
            (pow_nonneg (sub_nonneg.mpr (hp_eq ▸ hp_le_one)) N))
      _ ≤ 1 - ν (⋃ k : Fin K, B k) := tsub_le_tsub_left hB_union 1
      _ = ν ((⋃ k : Fin K, B k)ᶜ) := (prob_compl_eq_one_sub (MeasurableSet.iUnion hB_meas)).symm
      _ ≤ ν {xs | ∀ x ∈ X, ∃ j, dist x (xs j) ≤
            Real.sqrt d * c ^ (-(1 : ℝ) / s) * (N : ℝ) ^ (-(1 : ℝ) / (2 * s))} :=
          measure_mono h_sub
      _ = ν (Good X c s N) := by
        apply measure_congr
        have hall : ∀ᵐ xs ∂ν, ∀ i, xs i ∈ X := ae_all_iff.2 fun i =>
          Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => μ) (i := i) hsupp
        filter_upwards [hall] with xs hx
        exact propext ⟨fun h => ⟨hx,h⟩, And.right⟩
  have measGood (S : Set (Rd d)) (hS : MeasurableSet S) (c : ℝ) (s N : ℕ) :
      MeasurableSet (Good S c s N) := by
    have hm : MeasurableSet {v : Fin N → Rd d | ∀ i, v i ∈ S} :=
      by rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hS
    apply hm.inter
    have he : {v : Fin N → Rd d | ∀ x ∈ S, ∃ j, dist x (v j) ≤ rad c s N} =
        ⋂ x ∈ S, ⋃ j : Fin N, {v | dist x (v j) ≤ rad c s N} := by ext; simp
    change MeasurableSet {v : Fin N → Rd d | ∀ x ∈ S, ∃ j, dist x (v j) ≤ rad c s N}
    rw [he]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun j =>
      isClosed_le (continuous_const.dist (continuous_apply j)) continuous_const).measurableSet
  have eventualGood (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d))
      [IsProbabilityMeasure μ] (hsupp : ∀ᵐ x ∂μ, x ∈ S) (c : ℝ) (hc : 0<c)
      (s : ℕ) (hs : 1 ≤ s) (part : HasCubePartitions S μ c s) (n : ℕ → ℕ)
      (hn : ∀ m, 1 ≤ m → 1 ≤ n m) (X : ∀ m, Smp → Fin (n m) → Rd d)
      (law : ∀ m, 1 ≤ m → AEMeasurable (X m) P ∧ P.map (X m) = Measure.pi (fun _ => μ))
      (T : ℝ) (bd : ∀ m, 1 ≤ m → failP (n m) ≤ T/(m:ℝ)^2) :
      ∀ᵐ ω ∂P, ∀ᶠ m in atTop, X m ω ∈ Good S c s (n m) := by
    let bad (m : ℕ) := if 1 ≤ m then X m ⁻¹' (Good S c s (n m))ᶜ else ∅
    have miss (m : ℕ) : P (bad m) ≤ ENNReal.ofReal (T/(m:ℝ)^2) := by
      by_cases hm : 1 ≤ m
      · have HG := measGood S hS c s (n m)
        simp only [bad,if_pos hm]
        rw [← Measure.map_apply_of_aemeasurable (law m hm).1 HG.compl,(law m hm).2,
          prob_compl_eq_one_sub HG]
        have hh := prob hs S μ inferInstance hsupp c hc part (n m) (hn m hm)
        apply (tsub_le_tsub_left hh 1).trans
        apply tsub_le_iff_right.mpr
        have hf : 0 ≤ failP (n m) := by
          have h1 : (1:ℝ) ≤ n m := by exact_mod_cast hn m hm
          have hr : 1 ≤ Real.sqrt (n m) := by simpa using Real.sqrt_le_sqrt h1
          exact mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (sub_nonneg.mpr
            (div_le_one_of_le₀ hr (Real.sqrt_nonneg _))) _)
        dsimp only [factor]
        change _ ≤ ENNReal.ofReal (T/(m:ℝ)^2) + ENNReal.ofReal (1-failP (n m))
        calc
          _ = ENNReal.ofReal (failP (n m) + (1-failP (n m))) := by simp
          _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (bd m hm)) le_rfl)
      · simp [bad,hm]
    have su : Summable (fun m : ℕ => T/(m:ℝ)^2) := by
      simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left T
    filter_upwards [MeasureTheory.ae_eventually_notMem
      ((ENNReal.tsum_le_tsum miss).trans_lt su.tsum_ofReal_lt_top).ne] with ω hω
    filter_upwards [hω,eventually_ge_atTop 1] with m hm h1
    simpa [bad,h1] using hm
  obtain ⟨hU,hG,_,pr,pb,⟨ρr,_,hr,_⟩,⟨ρb,_,hb,_⟩,_⟩ := id hA1
  letI : IsProbabilityMeasure μr := pr
  letI : IsProbabilityMeasure μb := pb
  have sr : ∀ᵐ x ∂μr, x ∈ U := hr ▸ (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hU.1.2.1.measurableSet)
  have sb : ∀ᵐ x ∂μb, x ∈ Gam := hb ▸ (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem hG.measurableSet)
  have allR := eventualGood U hU.1.2.1.measurableSet μr sr cr hcr d (by omega) partR id
    (fun _ hm => hm) XR (by
      intro m hm
      obtain ⟨hM,hMap⟩ := hX m hm
      refine ⟨hM.fst,?_⟩
      simpa [Function.comp_def,hMap] using (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hM).symm)
    362880 (by
      intro m hm
      have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      apply (fail_le m hm).trans
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ h1 (by decide : 2 ≤ 4)))
  have allB := eventualGood Gam hG.measurableSet μb sb cb hcb (d-1) (by omega) partB mb
    (fun m _ => hmb m) XB (by
      intro m hm
      obtain ⟨hM,hMap⟩ := hX m hm
      refine ⟨hM.snd,?_⟩
      simpa [Function.comp_def,hMap] using (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hM).symm)
    _ fail_mb
  have osc (S : Set (Rd d)) (v : Rd d → ℝ) (hv : holderConst α S v < ⊤)
      (x y : Rd d) (hx : x ∈ S) (hy : y ∈ S) (r : ℝ) (hr : ‖x-y‖ ≤ r) :
      |v x-v y| ≤ (holderConst α S v).toReal * r ^ α := by
    by_cases he : x = y
    · subst y
      simp only [sub_self, abs_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hr) _)
    have hq : ENNReal.ofReal (‖v x-v y‖ / ‖x-y‖ ^ α) ≤ holderConst α S v :=
      le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le he le_rfl))))
    have hh := (ENNReal.toReal_mono hv.ne hq)
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), Real.norm_eq_abs] at hh
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) _)).mp hh).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hr hA2.1.le) ENNReal.toReal_nonneg)
  have modulus (S : Set (Rd d)) (c : ℝ) (s : ℕ) (hs : s ≠ 0)
      (v : ℕ → Rd d → ℝ) (w : Rd d → ℝ) (hw : holderConst α S w < ⊤)
      (T : ENNReal) (hT : T < ⊤) (hv : ∀ m, 1 ≤ m → holderConst α S (v m)^2 ≤ T) :
      ∀ ε > 0, ∃ r > 0, c*r^s ≤ 1 ∧ ∀ᶠ m in atTop,
        ∀ z x y, x ∈ S → y ∈ S → x ∈ cube z r → y ∈ cube z r →
        |(v m x-w x)-(v m y-w y)| ≤ ε/2 := by
    intro ε he
    let L := Real.sqrt T.toReal + (holderConst α S w).toReal
    have hc0 : ContinuousAt (fun r : ℝ => c*r^s) 0 := by fun_prop
    have hL0 : ContinuousAt (fun r : ℝ => L * (Real.sqrt d*r)^α) 0 :=
      continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).rpow_const (.inr hA2.1.le))
    have e1 : ∀ᶠ r in 𝓝[>] (0:ℝ), c*r^s < 1 :=
      ((hc0.eventually (gt_mem_nhds (by simp [hs]))).filter_mono nhdsWithin_le_nhds)
    have e2 : ∀ᶠ r in 𝓝[>] (0:ℝ), L*(Real.sqrt d*r)^α < ε/2 :=
      ((hL0.eventually (gt_mem_nhds (by simp [Real.zero_rpow hA2.1.ne']; positivity))).filter_mono nhdsWithin_le_nhds)
    have ep : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,h1,h2⟩ := (ep.and (e1.and e2)).exists
    refine ⟨r,hr,h1.le,?_⟩
    filter_upwards [eventually_ge_atTop 1] with m hm z x y hx hy hxr hyr
    have hV : holderConst α S (v m) ≠ ⊤ := by
      intro ht
      have hh := (hv m hm).trans_lt hT
      simp [ht] at hh
    have hvs := ENNReal.toReal_mono hT.ne (hv m hm)
    rw [ENNReal.toReal_pow] at hvs
    have hbound := Real.le_sqrt_of_sq_le hvs
    have hdxy := h_cube_dist r hr z x y hxr hyr
    rw [dist_eq_norm] at hdxy
    have h1' := osc S (v m) hV.lt_top x y hx hy _ hdxy
    have h2' := osc S w hw x y hx hy _ hdxy
    have h3 := abs_sub (v m x-v m y) (w x-w y)
    rw [show (v m x-w x)-(v m y-w y) = (v m x-v m y)-(w x-w y) by ring]
    apply h3.trans
    apply (add_le_add h1' h2').trans
    rw [←add_mul]
    apply le_trans _ h2.le
    exact mul_le_mul_of_nonneg_right (add_le_add hbound le_rfl) (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr.le) _)
  have cover (h : Rd d → ℝ)
    (hLh : holderConst α U (Lop h) < ⊤) (hBh : holderConst α Gam (Bop h) < ⊤)
    (hf : holderConst α U f < ⊤) (hg : holderConst α Gam g < ⊤)
    {mr mb : ℕ} (hmr : 1 ≤ mr) (hmb : 1 ≤ mb) (xr : Fin mr → Rd d) (xb : Fin mb → Rd d)
    (hxr : ∀ i, xr i ∈ U) (hxb : ∀ j, xb j ∈ Gam) (er eb : ℝ) (her : 0 < er) (heb : 0 < eb)
    (hcovr : ∀ x ∈ U, ∃ i, ‖x - xr i‖ ≤ er) (hcovb : ∀ x ∈ Gam, ∃ j, ‖x - xb j‖ ≤ eb) :
    let Cm := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d - 1))
    pinnLossExp Lop Bop f g lr lb μr μb h ≤
      ENNReal.ofReal (Cm * (pinnLossEmp Lop Bop f g lr lb xr xb h +
          3 * lr * er ^ (2 * α) / Cm * (holderConst α U (Lop h)).toReal ^ 2 +
          3 * lb * eb ^ (2 * α) / Cm * (holderConst α Gam (Bop h)).toReal ^ 2) +
        3 * lr * er ^ (2 * α) * (holderConst α U f).toReal ^ 2 +
        3 * lb * eb ^ (2 * α) * (holderConst α Gam g).toReal ^ 2) := by
    have single (S : Set (Rd d)) (hS : MeasurableSet S) (μ : Measure (Rd d)) [IsProbabilityMeasure μ]
        (hs : ∀ᵐ x ∂μ, x ∈ S) (v w : Rd d → ℝ) (hv : holderConst α S v < ⊤) (hw : holderConst α S w < ⊤)
        {m : ℕ} (z : Fin m → Rd d) (hz : ∀ i, z i ∈ S) (r D : ℝ) (hr : 0 < r) (hD : 0 ≤ D)
        (cov : ∀ x ∈ S, ∃ i, ‖x-z i‖ ≤ r) (mass : ∀ i, μ (Metric.closedBall (z i) r ∩ S) ≤ ENNReal.ofReal D) :
        (∫⁻ x, ENNReal.ofReal ((v x-w x)^2) ∂μ) ≤ ENNReal.ofReal
          (3*D*(∑ i, (v (z i)-w (z i))^2) + 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)) := by
      let A := fun i => Metric.closedBall (z i) r ∩ S
      let q := fun i => 3*(v (z i)-w (z i))^2
      let E := 3*r^(2*α)*((holderConst α S v).toReal^2+(holderConst α S w).toReal^2)
      have hE : 0 ≤ E := by dsimp [E]; positivity
      have hq (i) : 0 ≤ q i := by dsimp [q]; positivity
      let F := fun i => (A i).indicator (fun _ => ENNReal.ofReal (q i))
      have hm i : MeasurableSet (A i) := Metric.isClosed_closedBall.measurableSet.inter hS
      have hF i : Measurable (F i) := measurable_const.indicator (hm i)
      have point : ∀ᵐ x ∂μ, ENNReal.ofReal ((v x-w x)^2) ≤ (∑ i, F i x) + ENNReal.ofReal E := by
        filter_upwards [hs] with x hx
        obtain ⟨i, hi⟩ := cov x hx
        have ho := osc S v hv x (z i) hx (hz i) r hi
        have hp := osc S w hw x (z i) hx (hz i) r hi
        have h1 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 ho
        have h2 := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hr.le α))).2 hp
        rw [sq_abs] at h1 h2
        have h3 : (v x-w x)^2 ≤ q i+E := by
          dsimp [q,E]
          rw [mul_comm (2:ℝ) α, Real.rpow_mul hr.le, Real.rpow_two]
          nlinarith only [h1,h2,sq_nonneg ((v x-v (z i))-(v (z i)-w (z i))), sq_nonneg ((v x-v (z i))+(w x-w (z i))), sq_nonneg ((v (z i)-w (z i))+(w x-w (z i)))]
        have hin : x ∈ A i := ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hi,hx⟩
        calc
          _ ≤ ENNReal.ofReal (q i+E) := ENNReal.ofReal_le_ofReal h3
          _ = F i x + ENNReal.ofReal E := by simp [F, hin, ENNReal.ofReal_add (hq i) hE]
          _ ≤ _ := add_le_add_left (Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ F j x)) (Finset.mem_univ i)) _
      calc
        _ ≤ _ := lintegral_mono_ae point
        _ = (∑ i, ENNReal.ofReal (q i) * μ (A i)) + ENNReal.ofReal E := by
          rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => hF i), lintegral_finsetSum _ fun i _ => hF i]
          simp [F, lintegral_indicator (hm _)]
        _ ≤ (∑ i, ENNReal.ofReal (q i) * ENNReal.ofReal D) + ENNReal.ofReal E := by gcongr with i; exact mass i
        _ = _ := by
          simp_rw [← ENNReal.ofReal_mul (hq _)]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hq i) hD), ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => mul_nonneg (hq i) hD) hE]
          congr 1
          simp [q,E,Finset.mul_sum, mul_comm, mul_assoc, mul_left_comm]
    have ballr := hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have ballb := hA1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hlr := hl.1.le
    have hlb := hl.2.le
    have R := single U hU.1.2.1.measurableSet μr sr _ _ hLh hf xr hxr er (Cr*er^d) her (by positivity) hcovr (fun i => ballr er her _ (hxr i))
    have B := single Gam hG.measurableSet μb sb _ _ hBh hg xb hxb eb (Cb*eb^(d-1)) heb (by positivity) hcovb (fun i => ballb eb heb _ (hxb i))
    dsimp only
    unfold pinnLossExp
    apply (add_le_add (mul_le_mul_right R _) (mul_le_mul_right B _)).trans
    rw [← ENNReal.ofReal_mul hlr, ← ENNReal.ofReal_mul hlb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold pinnLossEmp
    let C := 3 * max (Cr * mr * er ^ d) (Cb * mb * eb ^ (d-1))
    have mrp : (0:ℝ) < mr := by exact_mod_cast (by omega : 0 < mr)
    have mbp : (0:ℝ) < mb := by exact_mod_cast (by omega : 0 < mb)
    have hrC : 3*(Cr*mr*er^d) ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
    have hbC : 3*(Cb*mb*eb^(d-1)) ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    have Cp : 0 < C := lt_of_lt_of_le (by positivity) hrC
    change _ ≤ C * (_ + _ / C * _ + _ / C * _) + _ + _
    have one (w n v D F H G : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hv : 0 ≤ v)
        (hD : 3 * D * n ≤ C) :
        w*(3*D*v+3*F*(H+G)) ≤ C*(w/n*v) + C*(3*w*F/C*H) + 3*w*F*G := by
      have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hn).2 hD) (mul_nonneg hw hv)
      rw [← mul_assoc C (3*w*F/C), mul_div_cancel₀ _ Cp.ne']
      simp only [div_eq_mul_inv] at hh ⊢
      linarith only [hh]
    have t := one lr mr _ (Cr*er^d) (er^(2*α)) ((holderConst α U (Lop h)).toReal^2) ((holderConst α U f).toReal^2) mrp hlr
      (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin mr) _ => sq_nonneg (Lop h (xr i)-f (xr i)))
      (by simpa only [mul_assoc,mul_comm (er^d) (mr:ℝ)] using hrC)
    have u := one lb mb _ (Cb*eb^(d-1)) (eb^(2*α)) ((holderConst α Gam (Bop h)).toReal^2) ((holderConst α Gam g).toReal^2) mbp hlb
      (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin mb) _ => sq_nonneg (Bop h (xb i)-g (xb i)))
      (by simpa only [mul_assoc,mul_comm (eb^(d-1)) (mb:ℝ)] using hbC)
    linarith only [t,u]
  let scaleK (c : ℝ) (s : ℕ) := Real.sqrt d ^ (2*α) * c ^ (-(2*α)/s)
  have ds' : ((d-1:ℕ):ℝ) = (d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have scales (c : ℝ) (s N : ℕ) (hc : 0<c) (hs : 1 ≤ s) (hn : 1 ≤ N) :
      0 < rad c s N ∧ (N:ℝ)*rad c s N^s = 1/c * Real.sqrt d^s * Real.sqrt N ∧
      rad c s N^(2*α) = scaleK c s * (N:ℝ)^(-α/s) := by
    have sp : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
    have np : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
    dsimp [rad,scaleK]
    refine ⟨by positivity, ?_, ?_⟩
    · rw [mul_pow,mul_pow,← Real.rpow_natCast (c^_) s, ← Real.rpow_natCast ((N:ℝ)^_) s,
        ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
      rw [div_mul_cancel₀ _ sp.ne', show -(1:ℝ)/(2*s)*s = -(1/2:ℝ) by field_simp <;> ring,
        Real.rpow_neg_one, Real.rpow_neg np.le, ← Real.sqrt_eq_rpow]
      have hnz := (Real.sqrt_pos.mpr np).ne'
      field_simp
      nlinarith only [Real.sq_sqrt np.le]
    · rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hc.le, ← Real.rpow_mul np.le]
      congr 2 <;> field_simp <;> ring
  have hf := dataHolder hA2.2.2.1
  have hg := dataHolder hA2.2.2.2.1
  have hlr := hl.1
  have hlb := hl.2
  filter_upwards [allR, allB] with ω covR covB
  obtain ⟨R,B₀,hrf,hbf,hcmp⟩ := cmp ω
  obtain ⟨SR,SB,hSR,hSB,hsemi⟩ := seminorms ω
  let E (m : ℕ) := pinnLossExp Lop Bop f g lr lb μr μb (h m ω)
  let coeff := |K| * max A (B*(K₁^p)⁻¹) * (R.toReal^2+B₀.toReal^2) +
    A * (holderConst α U f).toReal^2 + B*(K₁^p)⁻¹*(holderConst α Gam g).toReal^2
  have bound : ∀ᶠ m in atTop, E m ≤ ENNReal.ofReal (coeff * (m:ℝ)^p) := by
    filter_upwards [covR,covB,eventually_ge_atTop 1] with m ⟨xr,rc⟩ ⟨xb,bc⟩ hm
    have hmm := hmb m
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
    have hb' : 0 < (mb m:ℝ) := by exact_mod_cast (show 0 < mb m from hmm)
    let C := constCm d cr Cr cb Cb m (mb m)
    have Cp : 0 < C := by dsimp [C,constCm]; positivity
    obtain ⟨er,mcR,rR⟩ := scales cr d m hcr (by omega) hm
    obtain ⟨eb,mcB,rB⟩ := scales cb (d-1) (mb m) hcb (by omega) hmm
    rw [ds'] at rB
    have cm : 3*max (Cr*m*rad cr d m^d) (Cb*mb m*rad cb (d-1) (mb m)^(d-1)) = C := by
      rw [mul_assoc,mul_assoc,mcR,mcB]
      simp [C,constCm,div_eq_mul_inv,mul_assoc]
    have hreg := (hA2.2.2.2.2.1 m ω _ (hmin m hm ω).1)
    have hLf := dataHolder hreg.2.2.2.1
    have hBf := dataHolder hreg.2.2.2.2
    have pop := cover (h m ω) hLf hBf hf hg hm hmm _ _ xr xb _ _ er eb
      (by simpa only [dist_eq_norm,id_eq] using rc) (by simpa only [dist_eq_norm] using bc)
    dsimp only at pop
    rw [cm,rR,rB] at pop
    have hrr := (weights m hm).1.1
    have hbb := (weights m hm).2.1
    let X := (m:ℝ)^p
    let Y := (mb m:ℝ)^(-α/((d:ℝ)-1))
    have hx : 0<X := Real.rpow_pos_of_pos hm' _
    have hy : 0<Y := Real.rpow_pos_of_pos hb' _
    have hscaleR : 3*lr*scaleK cr d = A := by dsimp [A,scaleK]; ring
    have hscaleB : 3*lb*scaleK cb (d-1) = B := by dsimp [B,scaleK]; rw [ds']; ring
    let emp := pinnLossEmp Lop Bop f g lr lb (XR m ω) (XB m ω) (h m ω)
    have en : 0 ≤ emp := by dsimp [emp,pinnLossEmp]; positivity
    have obj := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (lrR m)*R^2+
      ENNReal.ofReal (lbR m)*B₀^2 ≠ ⊤) (hcmp m hm)
    have ft (a : ℝ) (z : ENNReal) (hz : z < ⊤) : ENNReal.ofReal a * z^2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hz.ne)
    rw [holderRegLoss, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ft _ _ hLf⟩) (ft _ _ hBf),
      ENNReal.toReal_add ENNReal.ofReal_ne_top (ft _ _ hLf), ENNReal.toReal_add (ft _ _ hrf) (ft _ _ hbf)] at obj
    dsimp only [emp] at en
    simp only [ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal en,ENNReal.toReal_ofReal hrr.le,
      ENNReal.toReal_ofReal hbb.le] at obj
    have lo := low m hm
    change A/C*X ≤ lrR m ∧ B/C*Y ≤ lbR m at lo
    have up := upper m hm
    change max _ _ ≤ K*max (A/C*X) (B/C*Y) at up
    have ry := (rates m hm).1
    change Y ≤ (K₁^p)⁻¹*X at ry
    let M := max A (B*(K₁^p)⁻¹)
    have cmul : C*max (lrR m) (lbR m) ≤ |K| *M*X := by
      have hi := up.trans (mul_le_mul_of_nonneg_right (le_abs_self K)
        ((by positivity : 0 ≤ A/C*X).trans (le_max_left _ _)))
      apply (mul_le_mul_of_nonneg_left hi Cp.le).trans
      rw [mul_left_comm, mul_max_of_nonneg _ _ Cp.le, ← mul_assoc, ←mul_assoc C,
        mul_div_cancel₀ A Cp.ne', mul_div_cancel₀ B Cp.ne', mul_assoc (abs K) M X]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
      exact (mul_le_mul_of_nonneg_left ry Bp.le).trans
        (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
    apply pop.trans
    apply ENNReal.ofReal_le_ofReal
    simp only [←mul_assoc, hscaleR,hscaleB]
    change C*(emp+A*X/C*_+B*Y/C*_)+A*X*_+B*Y*_ ≤ _
    have l₁ : A*X/C ≤ lrR m := by simpa [div_mul_eq_mul_div] using lo.1
    have l₂ : B*Y/C ≤ lbR m := by simpa [div_mul_eq_mul_div] using lo.2
    have ob : emp + A*X/C*(holderConst α U (Lop (h m ω))).toReal^2 +
        B*Y/C*(holderConst α Gam (Bop (h m ω))).toReal^2 ≤ lrR m*R.toReal^2+lbR m*B₀.toReal^2 :=
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right l₁ (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right l₂ (sq_nonneg _))).trans obj
    have om := (mul_le_mul_of_nonneg_left ob Cp.le).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (le_max_left (lrR m) (lbR m)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right (lrR m) (lbR m)) (sq_nonneg _))) Cp.le)
    rw [←mul_add (max (lrR m) (lbR m)),←mul_assoc C (max (lrR m) (lbR m))] at om
    have ob' := om.trans (mul_le_mul_of_nonneg_right cmul (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have b' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ry Bp.le)
      (sq_nonneg (holderConst α Gam g).toReal)
    exact (add_le_add (add_le_add ob' le_rfl) b').trans_eq (by dsimp only [coeff,M,X]; ring)
  have Xlim : Tendsto (fun m : ℕ => (m:ℝ)^p) atTop (𝓝 0) := by
    simpa [p,neg_div,Function.comp_def] using (tendsto_rpow_neg_atTop (div_pos hA2.1 ds)).comp tendsto_natCast_atTop_atTop
  have Elim : Tendsto E atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall fun _ => zero_le) bound
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul Xlim : Tendsto _ _ (𝓝 (coeff*0)))
  have unweight (a : ℝ) (ha : 0<a) (J : ℕ → ENNReal) (hj : ∀ m, ENNReal.ofReal a * J m ≤ E m) :
      Tendsto J atTop (𝓝 0) := by
    have eq (m : ℕ) : J m = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * J m) := by
      rw [←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _ (Eventually.of_forall fun _ => zero_le)
      (Eventually.of_forall fun m => (eq m).le.trans (mul_le_mul_right (hj m) _))
    simpa using (ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal a)⁻¹) Elim (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr ha))))
  constructor
  · apply upgrade partR hcr _ f (unweight lr hlr _ (fun m => le_self_add))
    exact modulus U cr d (by omega) _ f hf SR hSR (fun m hm => (hsemi m hm).1)
  · apply upgrade partB hcb _ g (unweight lb hlb _ (fun m => le_add_self))
    exact modulus Gam cb (d-1) (by omega) _ g hg SB hSB (fun m hm => (hsemi m hm).2)

end PINNConvergence
