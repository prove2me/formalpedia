-- Prove2me | solution 1 for MonoIncExtrap.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T06:33:36.816616+00:00
-- url     : https://prove2.me/submissions/4662a0a3-f84d-46a6-a889-a4794cf9b2e0

import Theorems.hex_f4.hex_5b.Thm_MonoIncExtrap_theorem_2
import Theorems.hex_4f.hex_09.Thm_MonoIncExtrap_lemma_11
import Theorems.hex_ad.hex_62.Thm_MonoIncExtrap_sum_maximal_monotone
import Theorems.hex_8e.hex_45.Thm_DouglasRachfordPPA_GenDR_resolvent_single_valued_full_domain
import Definitions.hex_64.hex_db.Def_MonoIncExtrap_Algorithm2
import Theorems.hex_a2.hex_e0.Thm_MonoIncExtrap_lemma_3
import Theorems.hex_ff.hex_43.Thm_MonoIncExtrap_lemma_9
open InnerProductSpace ThreeOpSplitting.Convergence MonoIncExtrap

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem rho_pos {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {z : E n}
    (h : Alg2.Standing B I z) (k : ℕ) : 0 < I.rho k :=
  mul_pos (by linarith [h.ρ0_ge]) (pow_pos (by linarith [h.ζ_gt]) _)

private theorem inner_gamma {n : ℕ} {I : Alg1.Input (E n)} {x γ N t}
    (hg : 0 < I.γ0) (hd : 0 < I.δ) (hx : Alg1.IsPrefix I x γ N t) :
    ∀ j ≤ t, 0 < γ j := by
  intro j
  induction j with
  | zero => simp [hx.γ_zero,hg]
  | succ j ih =>
    intro hj
    rw [hx.γ_succ j (by omega)]
    exact mul_pos (lt_min hg (mul_pos (inv_pos.mpr hd) (ih (by omega)))) (pow_pos hd _)

private theorem iterate_dom {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {z c s} (hz : Alg2.IsPrefix I z c s) :
    ∀ j ≤ s, z j ∈ dom B := by
  intro j hj
  cases j with
  | zero => simpa [hz.z_zero] using h.z0_mem
  | succ j =>
    obtain ⟨x,γ,N,t,⟨ht,hx,_⟩,hnext,_⟩ := hz.inner j (by omega)
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    have hg := inner_gamma (I := I.inner j (z j)) h.γ0_pos h.δ_pos hx (i+1) le_rfl
    rw [hnext, hx.x_succ i (by omega)]
    exact ⟨_,h.resolvent _ hg _⟩

private theorem inner_standing {n : ℕ} {B : E n → Set (E n)} {I : Alg2.Input (E n)} {v : E n}
    (h : Alg2.Standing B I v) {k : ℕ} {a w : E n} (ha : a ∈ dom B)
    (hw : IsResolventPoint (I.rho k) (sumOp I.F B) a w) : Alg1.Standing B (I.inner k a) w := by
  have hr := rho_pos h k
  have hi := inv_pos.mpr hr
  obtain ⟨bw,hbw,hew⟩ := hw
  refine ⟨mul_pos h.τ0_pos (pow_pos h.σ_pos _),h.γ0_pos,h.δ_pos,h.δ_lt_one,h.ν_pos,
    h.ν_le,h.η_nonneg,h.η_lt,ha,hi,?_,h.resolvent,?_⟩
  · refine ⟨h.assumption.maximal,h.assumption.dom_nonempty,?_,hi.le,?_,?_⟩
    · intro x hx y hy
      change 0 ≤ ⟪I.F x + _ - (I.F y + _), x-y⟫_ℝ
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact add_nonneg (h.assumption.monotone _ hx _ hy) (mul_nonneg hi.le (sq_nonneg _))
    · rintro x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      have hm := h.assumption.strong x hx y hy _ ⟨b,hb,rfl⟩ _ ⟨d,hd,rfl⟩
      change _ ≤ ⟪(I.F x + (I.rho k)⁻¹ • (x-a) + b) - (I.F y + (I.rho k)⁻¹ • (y-a) + d),x-y⟫_ℝ
      rw [show _ - (I.F y + (I.rho k)⁻¹ • (y-a) + d) =
        ((I.F x + b) - (I.F y + d)) + (I.rho k)⁻¹ • (x-y) by module,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (I.rho k)⁻¹ * _ ≤ _
      linarith
    · intro K hK hc
      obtain ⟨L,hL,hlip⟩ := h.assumption.locally_lipschitz K hK hc
      refine ⟨L+(I.rho k)⁻¹,add_pos hL hi,?_⟩
      intro x hx y hy
      change ‖I.F x + _ - (I.F y + _)‖ ≤ _
      rw [show I.F x + (I.rho k)⁻¹ • (x-a) - (I.F y + (I.rho k)⁻¹ • (y-a)) =
        (I.F x-I.F y) + (I.rho k)⁻¹ • (x-y) by module]
      grw [norm_add_le, hlip x hx y hy]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, add_mul]
  · refine ⟨bw,hbw,?_⟩
    change (0 : E n) = I.F w + (I.rho k)⁻¹ • (w-a) + bw
    change (I.rho k)⁻¹ • (a-w) = I.F w + bw at hew
    linear_combination (norm := module) hew


open MonoIncExtrap.Alg2

private theorem rho0_pos {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : 0 < I.ρ0 := by linarith [h.ρ0_ge]

private theorem zeta_pos {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : 0 < I.ζ := by linarith [h.ζ_gt]

private theorem sigma_lt_one {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : I.σ < 1 :=
  h.σ_lt.trans_le (by rw [one_div]; exact inv_le_one_of_one_le₀ h.ζ_gt.le)

private theorem one_sub_sigma_zeta {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : 0 < 1 - I.σ * I.ζ :=
  sub_pos.mpr ((lt_div_iff₀ (zeta_pos h)).mp h.σ_lt)

private theorem lam_pos {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : 0 < I.Lam :=
  div_pos (mul_pos (rho0_pos h) h.τ0_pos) (one_sub_sigma_zeta h)

private theorem uniform_lip {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (k : ℕ) (a : E n),
      IsLipschitzOn (perturb I.F (I.rho k) a) (ballIn B v R) L := by
  let C := Metric.closedBall v R ∩ closure (dom B)
  have hC : IsCompact C := (isCompact_closedBall v R).inter_right isClosed_closure
  obtain ⟨L, hL, hLip⟩ := h.assumption.locally_lipschitz C Set.inter_subset_right hC
  have hsubset : ballIn B v R ⊆ C := by
    intro x hx
    exact ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hx.2, subset_closure hx.1⟩
  refine ⟨L+1, by linarith, fun k a x hx y hy => ?_⟩
  have hr : 1 ≤ I.rho k := by
    unfold Input.rho
    exact one_le_mul_of_one_le_of_one_le h.ρ0_ge (one_le_pow₀ h.ζ_gt.le)
  have hi := inv_le_one_of_one_le₀ hr
  have hip := (inv_pos.mpr (rho_pos h k)).le
  have hF := hLip x (hsubset hx) y (hsubset hy)
  rw [show perturb I.F (I.rho k) a x - perturb I.F (I.rho k) a y =
    (I.F x - I.F y) + (I.rho k)⁻¹ • (x-y) by unfold perturb; module]
  calc
    _ ≤ ‖I.F x - I.F y‖ + ‖(I.rho k)⁻¹ • (x-y)‖ := norm_add_le _ _
    _ ≤ L * ‖x-y‖ + ‖x-y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hip]
      exact add_le_add hF (mul_le_of_le_one_left (norm_nonneg _) hi)
    _ = _ := by ring

private theorem valid_constants {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : ∃ L Lhat : ℝ, ValidQ B I v L Lhat := by
  obtain ⟨L, hL, hQ⟩ := uniform_lip h
    ((1 / Real.sqrt (1 - 2 * I.ν ^ 2) + 1) * (I.rbar v + I.Lam))
  obtain ⟨Lhat, hLhat, hQhat⟩ := uniform_lip h
    (((5+9*I.γ0*L)/(3*Real.sqrt (1-2*I.ν^2))+1) * (I.rbar v + I.Lam))
  exact ⟨L, Lhat, hL, hLhat, fun k a => ⟨hQ k a, hQhat k a⟩⟩

private theorem outer_resolvent {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) (k : ℕ) (a : E n) :
    ∃ w, IsResolventPoint (I.rho k) (sumOp I.F B) a w := by
  have hmax := MonoIncExtrap.sum_maximal_monotone h.assumption
  obtain ⟨J, hJ, _⟩ :=
    (DouglasRachfordPPA.GenDR.resolvent_single_valued_full_domain
      (I.rho k) (rho_pos h k) (sumOp I.F B)).2.2 hmax
  exact ⟨J a, hJ a⟩

private theorem outer_prefix_extend {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {z c s} (hz : IsPrefix I z c s)
    (hns : ∀ j, j+1 = s → ¬ I.OuterStop j (z j) (z (j+1))) :
    ∃ z' c', IsPrefix I z' c' (s+1) := by
  classical
  obtain ⟨w, hw⟩ := outer_resolvent h s (z s)
  have hS := inner_standing h (iterate_dom h hz s le_rfl) hw
  obtain ⟨L, Lhat, hL⟩ := (MonoIncExtrap.theorem_2 hS).1
  obtain ⟨x, γ, N, t, ht⟩ := ((MonoIncExtrap.theorem_2 hS).2 L Lhat hL).1
  let z' := Function.update z (s+1) (x (t+1))
  let c' := Function.update c s (Alg1.opCount N t)
  have hzold (k : ℕ) (hk : k ≤ s) : z' k = z k := Function.update_of_ne (by omega) _ _
  have hcold (k : ℕ) (hk : k < s) : c' k = c k := Function.update_of_ne (by omega) _ _
  have hznew : z' (s+1) = x (t+1) := Function.update_self _ _ _
  have hcnew : c' s = Alg1.opCount N t := Function.update_self _ _ _
  refine ⟨z', c', ⟨by rw [hzold 0 (by omega), hz.z_zero], ?_, ?_⟩⟩
  · intro k hk
    by_cases hks : k = s
    · subst k
      rw [hzold _ le_rfl, hznew, hcnew]
      exact ⟨x, γ, N, t, ht, rfl, rfl⟩
    · rw [hzold _ (by omega), hzold _ (by omega), hcold _ (by omega)]
      exact hz.inner k (by omega)
  · intro k hk
    rw [hzold _ (by omega), hzold _ (by omega)]
    by_cases hks : k+1 = s
    · exact hns k hks
    · exact hz.no_stop k (by omega)

private theorem outer_stoppable_or_prefix {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) (s : ℕ) :
    (∃ z c l, Stops I z c l ∧ l < s) ∨ (∃ z c, IsPrefix I z c s) := by
  classical
  induction s with
  | zero =>
    exact Or.inr ⟨fun _ => I.z0, fun _ => 0, rfl, fun k hk => by omega, fun k hk => by omega⟩
  | succ s ih =>
    rcases ih with ⟨z,c,l,hs,hl⟩ | ⟨z,c,hz⟩
    · exact Or.inl ⟨z,c,l,hs,by omega⟩
    · by_cases hex : ∃ j, j+1 = s ∧ I.OuterStop j (z j) (z (j+1))
      · obtain ⟨j, hj, hstop⟩ := hex
        exact Or.inl ⟨z,c,j,⟨hj ▸ hz,hstop⟩,by omega⟩
      · exact Or.inr (outer_prefix_extend h hz (fun j hj hs => hex ⟨j,hj,hs⟩))

private theorem parameter_stop_bounds {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) :
    I.rbar v + I.Lam ≤ I.ε / 2 * I.rho (I.Kconst (I.rbar v)) ∧
      I.tau (I.Kconst (I.rbar v)) ≤ I.ε / 2 := by
  let K := I.Kconst (I.rbar v)
  let A := 2 * (I.rbar v + I.Lam) / (I.ε * I.ρ0)
  let T := 2 * I.τ0 / I.ε
  have ha : 0 < A := div_pos
    (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (norm_nonneg _) (lam_pos h)))
    (mul_pos h.ε_pos (rho0_pos h))
  have ht : 0 < T := div_pos (mul_pos (by norm_num) h.τ0_pos) h.ε_pos
  have hs : 1 < 1 / I.σ := by
    rw [one_div]
    exact one_lt_inv₀ h.σ_pos |>.2 (sigma_lt_one h)
  have hceil : max (Real.logb I.ζ A) (Real.log T / Real.log (1 / I.σ)) ≤ (K : ℝ) := by
    have he : (2 * I.rbar v + 2 * I.Lam) / (I.ε * I.ρ0) = A := by dsimp [A]; ring
    unfold K Input.Kconst
    rw [he]
    exact Nat.le_ceil _
  constructor
  · have hz := (Real.logb_le_iff_le_rpow h.ζ_gt ha).mp ((le_max_left ..).trans hceil)
    rw [Real.rpow_natCast] at hz
    have hr := (div_le_iff₀ (mul_pos h.ε_pos (rho0_pos h))).mp hz
    unfold Input.rho
    linarith only [hr]
  · have hlog := Real.log_pos hs
    have hlogle := (div_le_iff₀ hlog).mp ((le_max_right ..).trans hceil)
    have hp : T ≤ (1 / I.σ) ^ K := by
      apply (Real.log_le_log_iff ht (pow_pos (lt_trans zero_lt_one hs) _)).mp
      simpa only [Real.log_pow] using hlogle
    rw [one_div, inv_pow, ← one_div] at hp
    have hp' := (le_div_iff₀ (pow_pos h.σ_pos K)).mp hp
    have ht' : 2 * I.τ0 * I.σ ^ K / I.ε = T * I.σ ^ K := by dsimp [T]; ring
    rw [← ht'] at hp'
    have hh := (div_le_iff₀ h.ε_pos).mp hp'
    unfold Input.tau
    linarith only [hh]

private theorem outer_stop_at_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {z c s} (hz : IsPrefix I z c s) (hs : I.Kconst (I.rbar v) < s) :
    I.OuterStop (I.Kconst (I.rbar v)) (z (I.Kconst (I.rbar v))) (z (I.Kconst (I.rbar v)+1)) := by
  let K := I.Kconst (I.rbar v)
  have hsum := geom_sum_mul_neg (I.ζ * I.σ) (K+1)
  have hg : (∑ i ∈ Finset.range (K+1), (I.ζ * I.σ)^i) ≤ 1/(1-I.σ*I.ζ) := by
    apply (le_div_iff₀ (one_sub_sigma_zeta h)).2
    nlinarith only [hsum, pow_nonneg (mul_nonneg (zeta_pos h).le h.σ_pos.le) (K+1)]
  have hsum' : (∑ i ∈ Finset.range (K+1), I.rho i * I.tau i) ≤ I.Lam := by
    simp only [Input.rho, Input.tau]
    simp_rw [show ∀ i : ℕ, I.ρ0*I.ζ^i * (I.τ0*I.σ^i) =
      I.ρ0*I.τ0*(I.ζ*I.σ)^i from fun i => by rw [mul_pow]; ring]
    rw [← Finset.mul_sum, Input.Lam, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hg (mul_nonneg (rho0_pos h).le h.τ0_pos.le)
  have hstep := (MonoIncExtrap.lemma_9 h hz).2 K hs
  rw [hz.z_zero] at hstep
  have hb := parameter_stop_bounds h
  have hm : ‖z (K+1) - z K‖ ≤ I.ε / 2 * I.rho K :=
    hstep.trans ((add_le_add le_rfl hsum').trans hb.1)
  have hh : (I.rho K)⁻¹ * ‖z (K+1) - z K‖ ≤ I.ε / 2 := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (rho_pos h K)).2 hm
  change (I.rho K)⁻¹ * ‖z (K+1) - z K‖ + I.tau K ≤ I.ε
  linarith only [hh, hb.2]

private theorem outer_residual {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {z c l} (hl : Stops I z c l) :
    IsResidualSolution I.F B I.ε (z (l+1)) := by
  obtain ⟨w, hw⟩ := outer_resolvent h l (z l)
  have hS := inner_standing h (iterate_dom h hl.1 l (by omega)) hw
  obtain ⟨x, γ, N, t, ht, hxout, _⟩ := hl.1.inner l (by omega)
  have hγ := (inner_gamma h.γ0_pos h.δ_pos ht.2.1 t le_rfl).ne'
  let J := I.inner l (z l)
  let u := Alg1.vSeq J x γ t
  have hmem : u ∈ sumOp J.F B (x (t+1)) := (MonoIncExtrap.lemma_3 hS ht.2.1 ht.1).1
  have he : u = J.stopVec (x (t-1)) (x t) (x (t+1)) (γ (t-1)) (γ t) := by
    simp only [u, Alg1.vSeq, Alg1.Delta, Alg1.betaSeq, Alg1.alphaSeq, Alg1.Input.stopVec,
      Nat.add_sub_cancel]
    match_scalars <;> field_simp <;> ring
  have hu : ‖u‖ ≤ I.tau l := by rw [he]; exact ht.2.2
  rw [← hxout] at hmem
  obtain ⟨b, hb, hub⟩ := hmem
  let w' := u - (I.rho l)⁻¹ • (z (l+1) - z l)
  have hw' : w' ∈ sumOp I.F B (z (l+1)) := by
    refine ⟨b,hb,?_⟩
    dsimp [J, Input.inner, perturb] at hub
    dsimp [w']
    rw [hub]
    abel
  have hnorm : ‖w'‖ ≤ I.ε := by
    calc
      _ ≤ ‖u‖ + ‖(I.rho l)⁻¹ • (z (l+1) - z l)‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (rho_pos h l))]
        exact (add_le_add hu le_rfl).trans (by
          have hstop := hl.2
          change (I.rho l)⁻¹ * ‖z (l+1) - z l‖ + I.tau l ≤ I.ε at hstop
          simpa only [add_comm] using hstop)
  have hb' : BddBelow ((fun u : E n => ‖u‖) '' sumOp I.F B (z (l+1))) :=
    ⟨0, by rintro _ ⟨u,_,rfl⟩; positivity⟩
  exact ⟨⟨b,hb⟩, (csInf_le hb' ⟨w',hw',rfl⟩).trans hnorm⟩


private theorem zeta_power_limit {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) : I.ζ ^ (I.Kconst (I.rbar v)) ≤ I.maxTerm (I.rbar v) := by
  let A := (2 * I.rbar v + 2 * I.Lam) / (I.ε * I.ρ0)
  let T := 2 * I.τ0 / I.ε
  let u := Real.logb I.ζ A
  let w := Real.log T / Real.log (1/I.σ)
  let K := I.Kconst (I.rbar v)
  have hz := zeta_pos h
  have hr : 0 ≤ I.rbar v := norm_nonneg _
  have hA : 0 < A := by
    dsimp [A]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) hr)
      (mul_pos (by norm_num) (lam_pos h))) (mul_pos h.ε_pos (rho0_pos h))
  have hT : 0 < T := div_pos (mul_pos (by norm_num) h.τ0_pos) h.ε_pos
  have hceil : K = ⌈max u w⌉₊ := rfl
  have hmax : I.maxTerm (I.rbar v) =
      max (I.ζ * A) (max (I.ζ * T ^ (Real.log I.ζ / Real.log (1/I.σ))) 1) := by
    unfold Input.maxTerm
    congr 1
    dsimp [A]
    ring
  change I.ζ^K ≤ I.maxTerm (I.rbar v)
  rw [hmax]
  by_cases hnonneg : 0 ≤ max u w
  · have hk : (K : ℝ) ≤ max u w + 1 := hceil ▸ (Nat.ceil_lt_add_one hnonneg).le
    rw [← Real.rpow_natCast]
    apply ((Real.rpow_le_rpow_left_iff h.ζ_gt).2 hk).trans
    by_cases huw : u ≤ w
    · rw [max_eq_right huw, Real.rpow_add_one hz.ne']
      have he : I.ζ ^ w = T ^ (Real.log I.ζ / Real.log (1/I.σ)) := by
        rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hT]
        dsimp [w]
        congr 1
        ring
      rw [he, mul_comm]
      exact (le_max_left ..).trans (le_max_right ..)
    · rw [max_eq_left (le_of_not_ge huw), Real.rpow_add_one hz.ne']
      have he : I.ζ ^ u = A := Real.rpow_logb hz h.ζ_gt.ne' hA
      rw [he, mul_comm]
      exact le_max_left .. 
  · rw [hceil, Nat.ceil_eq_zero.mpr (le_of_not_ge hnonneg), pow_zero]
    exact (le_max_right ..).trans (le_max_right ..)

private theorem per_iteration_cost {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {L Lhat : ℝ} (hv : ValidQ B I v L Lhat) {k : ℕ}
    (hk : k ≤ I.Kconst (I.rbar v)) :
    (I.MbarK (I.rbar v) L Lhat k : ℝ) ≤
      (8 + (I.C2 Lhat : ℝ)) + 4 *
        (max (I.C1 (I.rbar v) L Lhat) 0 + (I.Kconst (I.rbar v) : ℝ) * Real.log I.σ⁻¹) /
        Real.log (1 + 2 / (I.ρ0 * (1 - I.η)) * I.minQ Lhat) * I.ζ ^ k := by
  let q := 1 - 2 * I.ν ^ 2
  let m := I.minQ Lhat
  let a := 2 / (I.ρ0 * (1 - I.η)) * m
  let d := Real.log (1+a)
  let Z := I.ζ ^ k
  let Q := (I.rbar v + I.Lam) * (8 + 12 * I.γ0 * L) /
    (3 * I.τ0 * Real.sqrt q * m)
  let W := max (I.C1 (I.rbar v) L Lhat) 0 +
    (I.Kconst (I.rbar v) : ℝ) * Real.log I.σ⁻¹
  have hq : 0 < q := by
    dsimp [q]
    nlinarith [h.ν_le, mul_nonneg (sub_nonneg.mpr h.ν_le)
      (show 0 ≤ 1/2 + I.ν by linarith [h.ν_pos])]
  have he : 0 < 1 - I.η := by
    have hh := (lt_div_iff₀ (show 0 < 1+I.ν by linarith [h.ν_pos])).mp h.η_lt
    by_contra! hn
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1+I.ν by linarith [h.ν_pos])]
  have hxi : 0 < Alg1.xi I.ν I.η := by
    have hh := (lt_div_iff₀ (show 0 < 1+I.ν by linarith [h.ν_pos])).mp h.η_lt
    unfold Alg1.xi
    linarith
  have hm : 0 < m :=
    lt_min (mul_pos (mul_pos (inv_pos.mpr hv.2.1) h.δ_pos) hxi) h.γ0_pos
  have ha : 0 < a := mul_pos (div_pos (by norm_num) (mul_pos (rho0_pos h) he)) hm
  have hd : 0 < d := Real.log_pos (by linarith)
  have hZ1 : 1 ≤ Z := one_le_pow₀ h.ζ_gt.le
  have hZ : 0 < Z := by linarith
  have hZi : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ1
  have hQ : 0 < Q := by
    have hn : 0 < I.rbar v + I.Lam := add_pos_of_nonneg_of_pos (norm_nonneg _) (lam_pos h)
    have hh := mul_pos (mul_pos (show (0:ℝ)<12 by norm_num) h.γ0_pos) hv.1
    exact div_pos (mul_pos hn (by linarith))
      (mul_pos (mul_pos (mul_pos (by norm_num) h.τ0_pos) (Real.sqrt_pos.mpr hq)) hm)
  have hlogσ : 0 < Real.log I.σ⁻¹ :=
    Real.log_pos ((one_lt_inv₀ h.σ_pos).2 (sigma_lt_one h))
  have hW : 0 ≤ W :=
    add_nonneg (le_max_right ..) (mul_nonneg (Nat.cast_nonneg _) hlogσ.le)
  have hnumerator :
      Real.log ((I.rbar v + I.Lam) * (8 + 12 * I.γ0 * L) /
        (3 * I.tau k * Real.sqrt q * m)) =
      I.C1 (I.rbar v) L Lhat + (k : ℝ) * Real.log I.σ⁻¹ := by
    rw [show (I.rbar v + I.Lam) * (8 + 12 * I.γ0 * L) /
        (3 * I.tau k * Real.sqrt q * m) = Q / I.σ ^ k by
      dsimp [Q, Input.tau]
      field_simp <;> ring]
    rw [Real.log_div hQ.ne' (pow_pos h.σ_pos _).ne', Real.log_pow, Real.log_inv]
    change Real.log Q - _ = Real.log Q + _
    ring
  have hdenominator :
      Real.log (1 + 2 / (I.rho k * (1-I.η)) * m) = Real.log (1 + Z⁻¹ * a) := by
    congr 1
    dsimp [Input.rho, a, Z]
    field_simp <;> ring
  have hconc : Z⁻¹ * d ≤ Real.log (1 + Z⁻¹ * a) := by
    have hw := strictConcaveOn_log_Ioi.concaveOn.2
      (show 1+a ∈ Set.Ioi (0:ℝ) by change 0 < 1+a; linarith)
      (show (1:ℝ) ∈ Set.Ioi (0:ℝ) by simp)
      (inv_pos.mpr hZ).le (sub_nonneg.mpr hZi) (show Z⁻¹ + (1-Z⁻¹) = 1 by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hw
    rw [show Z⁻¹ * (1+a) + (1-Z⁻¹)*1 = 1+Z⁻¹*a by ring] at hw
    exact hw
  have hdenpos : 0 < Real.log (1 + Z⁻¹ * a) := (mul_pos (inv_pos.mpr hZ) hd).trans_le hconc
  have hnumle : I.C1 (I.rbar v) L Lhat + (k : ℝ)*Real.log I.σ⁻¹ ≤ W :=
    add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hlogσ.le)
  have hratio : 2 * (I.C1 (I.rbar v) L Lhat + (k : ℝ)*Real.log I.σ⁻¹) /
      Real.log (1 + Z⁻¹*a) ≤ 2 * W / d * Z := by
    calc
      _ ≤ (2*W) / Real.log (1 + Z⁻¹*a) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnumle (by norm_num)) hdenpos.le
      _ ≤ (2*W) / (Z⁻¹*d) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hW) (mul_pos (inv_pos.mpr hZ) hd) hconc
      _ = _ := by field_simp <;> ring
  let ratio := 2 * (I.C1 (I.rbar v) L Lhat + (k : ℝ)*Real.log I.σ⁻¹) /
    Real.log (1 + Z⁻¹*a)
  have hc : (⌈ratio⌉₊ : ℝ) ≤ 1 + 2*W/d*Z := by
    by_cases hp : 0 ≤ ratio
    · linarith only [Nat.ceil_lt_add_one hp, hratio]
    · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hp), Nat.cast_zero]
      exact add_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hW) hd.le) hZ.le)
  have hM : I.MbarK (I.rbar v) L Lhat k = 6 + 2*⌈ratio⌉₊ + I.C2 Lhat := by
    unfold Input.MbarK Input.C2
    rw [hnumerator, hdenominator]
  rw [hM]
  push_cast
  change (6:ℝ) + 2 * ↑⌈ratio⌉₊ + ↑(I.C2 Lhat) ≤ 8 + ↑(I.C2 Lhat) + 4*W/d*Z
  rw [show 4*W/d*Z = 2*(2*W/d*Z) by ring]
  linarith only [hc]

private theorem total_operation_bound {n : ℕ} {B : E n → Set (E n)} {I : Input (E n)} {v : E n}
    (h : Standing B I v) {z c l} (hz : IsPrefix I z c (l+1))
    (hl : l ≤ I.Kconst (I.rbar v)) {L Lhat : ℝ} (hv : ValidQ B I v L Lhat) :
    ((∑ k ∈ Finset.range (l+1), c k : ℕ) : ℝ) ≤ I.Mbar (I.rbar v) L Lhat := by
  let K := I.Kconst (I.rbar v)
  let b := I.rbar v
  let R := I.maxTerm b
  let f := Real.log (1 + 2 / (I.ρ0 * (1-I.η)) * I.minQ Lhat)
  let W := max (I.C1 b L Lhat) 0 + (K : ℝ) * Real.log I.σ⁻¹
  have hf : 0 < f := by
    have he : 0 < 1-I.η := by
      have hh := (lt_div_iff₀ (show 0 < 1+I.ν by linarith [h.ν_pos])).mp h.η_lt
      by_contra! hn
      nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 1+I.ν by linarith [h.ν_pos])]
    have hxi : 0 < Alg1.xi I.ν I.η := by
      have hh := (lt_div_iff₀ (show 0 < 1+I.ν by linarith [h.ν_pos])).mp h.η_lt
      unfold Alg1.xi
      linarith
    have hm : 0 < I.minQ Lhat :=
      lt_min (mul_pos (mul_pos (inv_pos.mpr hv.2.1) h.δ_pos) hxi) h.γ0_pos
    have hp := mul_pos (div_pos (show (0:ℝ)<2 by norm_num) (mul_pos (rho0_pos h) he)) hm
    dsimp only [f]
    exact Real.log_pos (by linarith)
  have hW : 0 ≤ W := add_nonneg (le_max_right ..)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos ((one_lt_inv₀ h.σ_pos).2 (sigma_lt_one h))).le)
  have hgeom : (∑ k ∈ Finset.range (l+1), I.ζ ^ k) ≤ I.ζ * R / (I.ζ-1) := by
    apply (le_div_iff₀ (sub_pos.mpr h.ζ_gt)).2
    rw [geom_sum_mul]
    have hh : I.ζ ^ (l+1) ≤ I.ζ * R := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ h.ζ_gt.le hl).trans (zeta_power_limit h)) (zeta_pos h).le
    linarith
  have hs :
      ((∑ k ∈ Finset.range (l+1), c k : ℕ) : ℝ) ≤
      (l+1 : ℕ) * (8 + (I.C2 Lhat : ℝ)) +
        (4*W/f) * ∑ k ∈ Finset.range (l+1), I.ζ ^ k := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ k ∈ Finset.range (l+1), ((8 + (I.C2 Lhat : ℝ)) + (4*W/f)*I.ζ^k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < l+1 := Finset.mem_range.mp hk
        exact (by exact_mod_cast MonoIncExtrap.lemma_11 h hz hk' hv :
          (c k : ℝ) ≤ (I.MbarK b L Lhat k : ℝ)).trans
          (per_iteration_cost h hv ((Nat.le_of_lt_succ hk').trans hl))
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp <;> ring
  have hc : (0:ℝ) ≤ 4*W/f := div_nonneg (mul_nonneg (by norm_num) hW) hf.le
  have hconst : ((l+1 : ℕ) : ℝ) * (8 + (I.C2 Lhat : ℝ)) ≤
      (K+1 : ℕ) * (8 + (I.C2 Lhat : ℝ)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hl) (by positivity)
  calc
    _ ≤ (K+1 : ℕ) * (8 + (I.C2 Lhat : ℝ)) + (4*W/f)*(I.ζ*R/(I.ζ-1)) :=
      hs.trans (add_le_add hconst (mul_le_mul_of_nonneg_left hgeom hc))
    _ = _ := by
      unfold Input.Mbar
      rw [show I.C3 Lhat = 1 / ((I.ζ - 1) * f) from rfl]
      push_cast
      dsimp only [W]
      field_simp [hf.ne', (sub_pos.mpr h.ζ_gt).ne'] <;> ring

theorem solution {n : ℕ}
    {B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {I : Alg2.Input (EuclideanSpace ℝ (Fin n))} {xstar : EuclideanSpace ℝ (Fin n)}
    (hI : Alg2.Standing B I xstar) :
    (∃ LQ LQhat : ℝ, Alg2.ValidQ B I xstar LQ LQhat) ∧
    ∀ LQ LQhat : ℝ, Alg2.ValidQ B I xstar LQ LQhat →
      (∃ (z : ℕ → EuclideanSpace ℝ (Fin n)) (c : ℕ → ℕ) (last : ℕ), Alg2.Stops I z c last) ∧
      ∀ (z : ℕ → EuclideanSpace ℝ (Fin n)) (c : ℕ → ℕ) (last : ℕ),
        Alg2.Stops I z c last →
          last ≤ I.Kconst (I.rbar xstar) ∧
          IsResidualSolution I.F B I.ε (z (last + 1)) ∧
          ((∑ k ∈ Finset.range (last + 1), c k : ℕ) : ℝ) ≤
            I.Mbar (I.rbar xstar) LQ LQhat := by
  refine ⟨valid_constants hI, fun L Lhat hv => ?_⟩
  let K := I.Kconst (I.rbar xstar)
  constructor
  · rcases outer_stoppable_or_prefix hI (K+1) with ⟨z,c,l,hl,_⟩ | ⟨z,c,hz⟩
    · exact ⟨z,c,l,hl⟩
    · exact ⟨z,c,K,⟨hz,outer_stop_at_bound hI hz (Nat.lt_succ_self K)⟩⟩
  · intro z c l hl
    have hle : l ≤ K := by
      by_contra! hh
      have hs := outer_stop_at_bound hI hl.1 (show K < l+1 by omega)
      exact hl.1.no_stop K (by omega) hs
    exact ⟨hle, outer_residual hI hl, total_operation_bound hI hl.1 hle hv⟩

