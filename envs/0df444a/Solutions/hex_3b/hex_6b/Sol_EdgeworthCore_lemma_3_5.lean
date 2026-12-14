-- Prove2me | solution 1 for EdgeworthCore.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T23:46:28.487966+00:00
-- url     : https://prove2.me/submissions/72673342-bf7c-4916-a31a-5da5fc4991cd

import Mathlib
import Definitions.hex_c2.hex_cb.Def_EdgeworthCore_Model

open EdgeworthCore
open scoped BigOperators

private lemma bundle_sum_apply {ι : Type*} {ℓ : ℕ} (s : Finset ι) (f : ι → Bundle ℓ) (a : Fin ℓ) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

private lemma orthant_convex_3_5 (ℓ : ℕ) : Convex ℝ (orthant ℓ) := by
  intro x hx y hy a b ha hb _ k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

private lemma tradeSet_convex {h ℓ : ℕ} (E : Economy (Fin h) ℓ)
    (hconc : ∀ i, ConcaveOn ℝ (orthant ℓ) (E.u i))
    (x : Fin h → Bundle ℓ) (η : ℝ) (i : Fin h) :
    Convex ℝ (tradeSet E x η i) := by
  intro z1 hz1 z2 hz2 a b ha hb hab
  have hsum : a • z1 + b • z2 + E.ω i = a • (z1 + E.ω i) + b • (z2 + E.ω i) := by
    have hω : E.ω i = a • E.ω i + b • E.ω i := by
      rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hω]
    simp only [smul_add]
    abel
  refine ⟨?_, ?_⟩
  · rw [hsum]
    exact orthant_convex_3_5 ℓ hz1.1 hz2.1 ha hb hab
  · rw [hsum]
    have h1 := (hconc i).2 hz1.1 hz2.1 ha hb hab
    have h2 : E.u i (x i) + η = a * (E.u i (x i) + η) + b * (E.u i (x i) + η) := by
      have : (a + b) * (E.u i (x i) + η) = E.u i (x i) + η := by rw [hab, one_mul]
      linarith
    have h3 : a * (E.u i (x i) + η) + b * (E.u i (x i) + η) ≤
        a * E.u i (z1 + E.ω i) + b * E.u i (z2 + E.ω i) :=
      add_le_add (mul_le_mul_of_nonneg_left hz1.2 ha) (mul_le_mul_of_nonneg_left hz2.2 hb)
    simpa [smul_eq_mul] using h2.le.trans (h3.trans h1)

private lemma fderivWithin_nonneg_of_strictMono {ℓ : ℕ} {u : Bundle ℓ → ℝ}
    (hdiff : ContDiffOn ℝ 1 u (orthant ℓ))
    (hmono : StrictlyMonotone u)
    {x v : Bundle ℓ} (hx : x ∈ orthant ℓ) (hv : v ∈ orthant ℓ) :
    0 ≤ fderivWithin ℝ u (orthant ℓ) x v := by
  let γ : ℝ → Bundle ℓ := fun t => x + t • v
  have hγ_maps : Set.MapsTo γ (Set.Ici (0 : ℝ)) (orthant ℓ) := by
    intro t ht a
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (hx a) (mul_nonneg ht (hv a))
  have hγ_deriv : HasDerivWithinAt γ v (Set.Ici (0 : ℝ)) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => t • v) ((1 : ℝ) • v) (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).smul_const v
    simpa [γ] using h1.const_add x
  have hu_diff : DifferentiableWithinAt ℝ u (orthant ℓ) x :=
    hdiff.differentiableOn (by norm_num) x hx
  have hu_fderiv : HasFDerivWithinAt u (fderivWithin ℝ u (orthant ℓ) x) (orthant ℓ) (γ 0) := by
    simpa [γ] using hu_diff.hasFDerivWithinAt
  have hcomp : HasDerivWithinAt (u ∘ γ) (fderivWithin ℝ u (orthant ℓ) x v) (Set.Ici (0 : ℝ)) 0 :=
    hu_fderiv.comp_hasDerivWithinAt 0 hγ_deriv hγ_maps
  have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ * (u (γ t) - u (γ 0)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderivWithin ℝ u (orthant ℓ) x v)) := by
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hcomp).mono_left
      (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ⟨le_of_lt ht, ne_of_gt ht⟩))
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [slope_def_field, div_eq_inv_mul]
  have hnonneg : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 ≤ t⁻¹ * (u (γ t) - u (γ 0)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : (0 : ℝ) < t := ht
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0]
    refine mul_nonneg (inv_nonneg.mpr ht_pos.le) ?_
    have hle : u x ≤ u (γ t) := by
      by_cases heq : x = γ t
      · rw [heq]
      · exact (hmono x hx (γ t) (hγ_maps ht_pos.le) (fun a => by
          simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [mul_nonneg ht_pos.le (hv a)]) heq).le
    linarith
  exact ge_of_tendsto htend hnonneg

private lemma norm_total_endowment_lt_two_gamma {h ℓ : ℕ} (hh2 : 2 ≤ h) (E : Economy (Fin h) ℓ)
    (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε) :
    ‖∑ i : Fin h, E.ω i‖ < 2 * Real.sqrt (2 * (lam * (ℓ : ℝ) * (ε / (h : ℝ)) + 1) / α) := by
  classical
  have hh : 0 < h := by omega
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  set δ : ℝ := ε / (h : ℝ) with hδ_def
  set γ : ℝ := Real.sqrt (2 * (lam * (ℓ : ℝ) * δ + 1) / α) with hγ_def
  have hδ_pos : 0 < δ := div_pos hε hh_pos_r
  have hlamℓδ_nonneg : 0 ≤ lam * (ℓ : ℝ) * δ :=
    mul_nonneg (mul_nonneg hE.lam_nonneg (Nat.cast_nonneg ℓ)) hδ_pos.le
  have hrad_pos : 0 < 2 * (lam * (ℓ : ℝ) * δ + 1) / α := div_pos (by linarith) hE.alpha_pos
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hγ_sq : γ ^ 2 = 2 * (lam * (ℓ : ℝ) * δ + 1) / α := Real.sq_sqrt hrad_pos.le
  have hγ_le_r : γ ≤ r := by
    have hr_sq : γ ^ 2 ≤ r ^ 2 := by
      rw [hγ_sq, div_le_iff₀ hE.alpha_pos]
      have hrad := hE.radius
      rw [Fintype.card_fin] at hrad
      have heq : 2 * (lam * (ℓ : ℝ) * δ + 1) = 2 * ε * lam * (ℓ : ℝ) / (h : ℝ) + 2 := by
        simp only [hδ_def]
        ring
      linarith
    nlinarith [hγ_pos, hE.r_nonneg]
  let i0 : Fin h := ⟨0, hh⟩
  let i1 : Fin h := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro heq
    have := congrArg Fin.val heq
    norm_num [i0, i1] at this
  let W : Bundle ℓ := ∑ i : Fin h, E.ω i
  -- Any bundle b ∈ orthant ℓ with b ≤ W is feasible for consumer i0 in some allocation of E
  have hfeas : ∀ b : Bundle ℓ, b ∈ orthant ℓ → (∀ a : Fin ℓ, b a ≤ W a) →
      0 ≤ E.u i0 b ∧ E.u i0 b < 1 := by
    intro b hb hle
    let alloc : Fin h → Bundle ℓ := fun i =>
      if i = i0 then b else if i = i1 then W - b else 0
    have halloc : IsAllocation E alloc := by
      refine ⟨?_, ?_⟩
      · intro i
        by_cases h0 : i = i0
        · simpa [alloc, h0] using hb
        · by_cases h1 : i = i1
          · subst h1
            simp only [alloc, hi01.symm, ↓reduceIte]
            intro a
            simp only [PiLp.sub_apply]
            linarith [hle a]
          · simp only [alloc, h0, h1, ↓reduceIte]
            intro a
            simp
      · have hsum : ∑ i : Fin h, alloc i = b + (W - b) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
            Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
          rw [← Finset.add_sum_erase _ _ hi1_mem]
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, alloc i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
            have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [alloc, hne0, hne1]
          simp [alloc, hi01.symm, hrest]
        rw [hsum]
        simp [W]
    have hnorm := hE.normalized alloc halloc i0
    simpa [alloc] using hnorm
  have hω_le_W : ∀ a : Fin ℓ, E.ω i0 a ≤ W a := by
    intro a
    change E.ω i0 a ≤ (∑ i : Fin h, E.ω i) a
    rw [bundle_sum_apply]
    exact Finset.single_le_sum (fun i _ => E.ω_mem i a) (Finset.mem_univ i0)
  have hW_sub_orth : W - E.ω i0 ∈ orthant ℓ := by
    intro a
    simp only [PiLp.sub_apply]
    linarith [hω_le_W a]
  -- Bound 1: ‖E.ω i0‖ < γ
  have hω_lt : ‖E.ω i0‖ < γ := by
    by_contra hge
    push Not at hge
    have hnorm_pos : 0 < ‖E.ω i0‖ := lt_of_lt_of_le hγ_pos hge
    let t : ℝ := γ / ‖E.ω i0‖
    have ht_pos : 0 < t := div_pos hγ_pos hnorm_pos
    have ht_le1 : t ≤ 1 := (div_le_one hnorm_pos).mpr hge
    let b : Bundle ℓ := (1 - t) • E.ω i0
    have hb_orth : b ∈ orthant ℓ := by
      intro a
      simp only [b, PiLp.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (E.ω_mem i0 a)
    have hb_le_W : ∀ a : Fin ℓ, b a ≤ W a := by
      intro a
      simp only [b, PiLp.smul_apply, smul_eq_mul]
      have h1 : (1 - t) * E.ω i0 a ≤ E.ω i0 a := by
        nlinarith [E.ω_mem i0 a]
      exact h1.trans (hω_le_W a)
    have hb_sub : b - E.ω i0 = (-t) • E.ω i0 := by
      simp only [b, sub_smul, one_smul]
      abel_nf
      simp [neg_smul]
    have hb_dist : ‖b - E.ω i0‖ = γ := by
      rw [hb_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp only [t]
      exact div_mul_cancel₀ γ hnorm_pos.ne'
    have hω_ball : E.ω i0 ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ :=
      ⟨Metric.mem_closedBall_self hE.r_nonneg, E.ω_mem i0⟩
    have hb_ball : b ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ := by
      refine ⟨?_, hb_orth⟩
      rw [Metric.mem_closedBall, dist_eq_norm, hb_dist]
      exact hγ_le_r
    have hsc := hE.strongConcave i0 (E.ω i0) hω_ball b hb_ball
    have hderiv_nonpos : fderivWithin ℝ (E.u i0) (orthant ℓ) (E.ω i0) (b - E.ω i0) ≤ 0 := by
      rw [hb_sub, map_smul, smul_eq_mul]
      have hnn := fderivWithin_nonneg_of_strictMono (hE.contDiff i0) (hE.strictMono i0)
        (E.ω_mem i0) (E.ω_mem i0)
      nlinarith
    have hb_u := hfeas b hb_orth hb_le_W
    have hω_u := hfeas (E.ω i0) (E.ω_mem i0) hω_le_W
    have hquad : α / 2 * ‖b - E.ω i0‖ ^ 2 = lam * (ℓ : ℝ) * δ + 1 := by
      rw [hb_dist, hγ_sq]
      field_simp [hE.alpha_pos.ne']
    linarith
  -- Bound 2: ‖W - E.ω i0‖ < γ
  have hWsub_lt : ‖W - E.ω i0‖ < γ := by
    by_contra hge
    push Not at hge
    have hnorm_pos : 0 < ‖W - E.ω i0‖ := lt_of_lt_of_le hγ_pos hge
    let t : ℝ := γ / ‖W - E.ω i0‖
    have ht_pos : 0 < t := div_pos hγ_pos hnorm_pos
    have ht_le1 : t ≤ 1 := (div_le_one hnorm_pos).mpr hge
    let b : Bundle ℓ := E.ω i0 + t • (W - E.ω i0)
    have hb_orth : b ∈ orthant ℓ := by
      intro a
      simp only [b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (E.ω_mem i0 a) (mul_nonneg ht_pos.le (hW_sub_orth a))
    have hb_le_W : ∀ a : Fin ℓ, b a ≤ W a := by
      intro a
      simp only [b, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      nlinarith [hω_le_W a]
    have hb_sub : E.ω i0 - b = (-t) • (W - E.ω i0) := by
      simp only [b]
      rw [neg_smul]
      abel
    have hb_dist : ‖E.ω i0 - b‖ = γ := by
      rw [hb_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      simp only [t]
      exact div_mul_cancel₀ γ hnorm_pos.ne'
    have hω_ball : E.ω i0 ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ :=
      ⟨Metric.mem_closedBall_self hE.r_nonneg, E.ω_mem i0⟩
    have hb_ball : b ∈ Metric.closedBall (E.ω i0) r ∩ orthant ℓ := by
      refine ⟨?_, hb_orth⟩
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hb_dist]
      exact hγ_le_r
    have hsc := hE.strongConcave i0 b hb_ball (E.ω i0) hω_ball
    have hderiv_nonpos : fderivWithin ℝ (E.u i0) (orthant ℓ) b (E.ω i0 - b) ≤ 0 := by
      rw [hb_sub, map_smul, smul_eq_mul]
      have hnn := fderivWithin_nonneg_of_strictMono (hE.contDiff i0) (hE.strictMono i0)
        hb_orth hW_sub_orth
      nlinarith
    have hb_u := hfeas b hb_orth hb_le_W
    have hω_u := hfeas (E.ω i0) (E.ω_mem i0) hω_le_W
    have hquad : α / 2 * ‖E.ω i0 - b‖ ^ 2 = lam * (ℓ : ℝ) * δ + 1 := by
      rw [hb_dist, hγ_sq]
      field_simp [hE.alpha_pos.ne']
    linarith
  have hdecomp : W = E.ω i0 + (W - E.ω i0) := by abel
  calc ‖W‖ = ‖E.ω i0 + (W - E.ω i0)‖ := by conv_lhs => rw [hdecomp]
    _ ≤ ‖E.ω i0‖ + ‖W - E.ω i0‖ := norm_add_le _ _
    _ < γ + γ := add_lt_add hω_lt hWsub_lt
    _ = 2 * γ := by ring

theorem solution {h ℓ : ℕ} (hh : 0 < h) (hℓ : 0 < ℓ) (E : Economy (Fin h) ℓ)
    (α lam r ε : ℝ) (hε : 0 < ε) (hE : StandingAssumptions E α lam r ε)
    (x : Fin h → Bundle ℓ) (hx : IsAllocation E x) (n κ : ℕ) (hnκ : κ ≤ n)
    (hκ : 8 * Real.sqrt (2 * (lam * ℓ * (ε / h) + 1) / α) ^ 2 / (ε / h) ^ 2 ≤ (κ : ℝ))
    (hcore : InKappaCore (replica E n) κ (replicate n x))
    (ηbar : ℝ) (hηbar : 0 < ηbar) (hxbar : ∀ i, 0 ≤ E.u i (x i) ∧ E.u i (x i) ≤ 1 - ηbar)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt : η < ηbar) :
    (-(ε / h)) • ones ℓ ∉ convexHull ℝ (⋃ i, tradeSet E x η i) := by
  classical
  have _ := hηbar
  have _ := hxbar
  have _ := hη_lt
  intro hmem
  have hh_pos_r : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  set δ : ℝ := ε / (h : ℝ) with hδ_def
  set γ : ℝ := Real.sqrt (2 * (lam * (ℓ : ℝ) * δ + 1) / α) with hγ_def
  have hδ_pos : 0 < δ := div_pos hε hh_pos_r
  have hlamℓδ_nonneg : 0 ≤ lam * (ℓ : ℝ) * δ :=
    mul_nonneg (mul_nonneg hE.lam_nonneg (Nat.cast_nonneg ℓ)) hδ_pos.le
  have hrad_pos : 0 < 2 * (lam * (ℓ : ℝ) * δ + 1) / α := div_pos (by linarith) hE.alpha_pos
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr hrad_pos
  have hones_apply : ∀ a : Fin ℓ, (ones ℓ) a = 1 := fun _ => rfl
  -- Edge case h = 1: tradeSet is convex, so (-δ) • ones ℓ ∈ tradeSet E x η 0 contradicts strictMono
  by_cases hh1 : h = 1
  · let i0 : Fin h := ⟨0, hh⟩
    have hunion : (⋃ i : Fin h, tradeSet E x η i) = tradeSet E x η i0 := by
      ext z
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        have hEq : i = i0 := by ext; omega
        rwa [← hEq]
      · intro hz
        exact ⟨i0, hz⟩
    rw [hunion, (tradeSet_convex E hE.concave x η i0).convexHull_eq] at hmem
    have hx_eq_ω : x i0 = E.ω i0 := by
      have hsum := hx.2
      have h1 : ∀ f : Fin h → Bundle ℓ, ∑ i : Fin h, f i = f i0 := by
        intro f
        rw [Finset.sum_eq_single i0]
        · intro j _ hj; exfalso; apply hj; ext; omega
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [h1 x, h1 E.ω] at hsum
      exact hsum
    have hlt_u : E.u i0 ((-δ) • ones ℓ + E.ω i0) < E.u i0 (E.ω i0) := by
      refine hE.strictMono i0 ((-δ) • ones ℓ + E.ω i0) hmem.1 (E.ω i0) (E.ω_mem i0) ?_ ?_
      · intro a
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply]
        linarith
      · intro heq
        have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hones_apply] at hcoord
        linarith
    have h2 : E.u i0 (x i0) + η ≤ E.u i0 ((-δ) • ones ℓ + E.ω i0) := hmem.2
    rw [hx_eq_ω] at h2
    linarith
  -- Main case h ≥ 2
  have hh2 : 2 ≤ h := by omega
  have hW_lt : ‖∑ i : Fin h, E.ω i‖ < 2 * γ :=
    norm_total_endowment_lt_two_gamma hh2 E α lam r ε hε hE
  -- Collapse the convex combination to at most one trade z i per consumer type i ∈ H₀
  rw [convexHull_eq] at hmem
  rcases hmem with ⟨ι, s, w_pt, p_pt, hw0, hw1, hp_mem, hcomb⟩
  have hex_idx : ∀ k ∈ s, ∃ i : Fin h, p_pt k ∈ tradeSet E x η i := fun k hk =>
    Set.mem_iUnion.mp (hp_mem k hk)
  let i0 : Fin h := ⟨0, hh⟩
  let idx : ι → Fin h := fun k => if hk : k ∈ s then Classical.choose (hex_idx k hk) else i0
  have hidx_mem : ∀ k ∈ s, p_pt k ∈ tradeSet E x η (idx k) := by
    intro k hk
    simp only [idx, hk, ↓reduceDIte]
    exact Classical.choose_spec (hex_idx k hk)
  let s_of : Fin h → Finset ι := fun i => s.filter (fun k => idx k = i)
  let w : Fin h → ℝ := fun i => ∑ k ∈ s_of i, w_pt k
  let H₀ : Finset (Fin h) := Finset.univ.filter (fun i => 0 < w i)
  have hw_nonneg : ∀ i : Fin h, 0 ≤ w i := fun i =>
    Finset.sum_nonneg fun k hk => hw0 k (Finset.mem_filter.mp hk).1
  have hw_sum_H₀ : ∑ i ∈ H₀, w i = 1 := by
    have h1 : ∑ i ∈ H₀, w i = ∑ i : Fin h, w i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hw_nonneg i)
    rw [h1]
    have h2 : ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k = ∑ k ∈ s, w_pt k :=
      Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k)) w_pt
    rw [h2, hw1]
  let z : Fin h → Bundle ℓ := fun i => (w i)⁻¹ • ∑ k ∈ s_of i, w_pt k • p_pt k
  have hz_mem : ∀ i ∈ H₀, z i ∈ tradeSet E x η i := by
    intro i hi
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    have hconv := tradeSet_convex E hE.concave x η i
    have hsum_w' : ∑ k ∈ s_of i, (w i)⁻¹ * w_pt k = 1 := by
      rw [← Finset.mul_sum]
      exact inv_mul_cancel₀ hwi_pos.ne'
    have hcm := hconv.sum_mem (t := s_of i) (w := fun k => (w i)⁻¹ * w_pt k) (z := p_pt)
      (fun k hk => mul_nonneg (inv_nonneg.mpr hwi_pos.le) (hw0 k (Finset.mem_filter.mp hk).1))
      hsum_w'
      (fun k hk => by
        have hk' := Finset.mem_filter.mp hk
        rw [← hk'.2]
        exact hidx_mem k hk'.1)
    have hzeq : ∑ k ∈ s_of i, ((w i)⁻¹ * w_pt k) • p_pt k = z i := by
      simp only [z, Finset.smul_sum, mul_smul]
    rwa [hzeq] at hcm
  have hz_comb : ∑ i ∈ H₀, w i • z i = (-δ) • ones ℓ := by
    have h1 : ∀ i ∈ H₀, w i • z i = ∑ k ∈ s_of i, w_pt k • p_pt k := by
      intro i hi
      have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
      simp only [z, smul_inv_smul₀ hwi_pos.ne']
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ i ∈ H₀, ∑ k ∈ s_of i, w_pt k • p_pt k =
        ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k • p_pt k := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      simp only [H₀, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hwi0 : w i = 0 := le_antisymm hi (hw_nonneg i)
      refine Finset.sum_eq_zero fun k hk => ?_
      have hwk0 : w_pt k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => hw0 j (Finset.mem_filter.mp hj).1)).mp
          hwi0 k hk
      simp [hwk0]
    rw [h2]
    have h3 : ∑ i : Fin h, ∑ k ∈ s_of i, w_pt k • p_pt k = ∑ k ∈ s, w_pt k • p_pt k :=
      Finset.sum_fiberwise_of_maps_to (fun k _ => Finset.mem_univ (idx k))
        (fun k => w_pt k • p_pt k)
    rw [h3]
    simpa [Finset.centerMass, hw1] using hcomb
  -- Bound δ < 2 * γ using z i a ≥ -E.ω i a ≥ -W a
  have hδ_lt_2γ : δ < 2 * γ := by
    let a0 : Fin ℓ := ⟨0, hℓ⟩
    have hcoord := congrArg (fun v : Bundle ℓ => v a0) hz_comb
    rw [bundle_sum_apply] at hcoord
    simp only [PiLp.smul_apply, smul_eq_mul, hones_apply, mul_one] at hcoord
    have hge : -(∑ j : Fin h, E.ω j) a0 ≤ ∑ i ∈ H₀, w i * z i a0 := by
      calc -(∑ j : Fin h, E.ω j) a0
          = ∑ i ∈ H₀, w i * (-(∑ j : Fin h, E.ω j) a0) := by
            rw [← Finset.sum_mul, hw_sum_H₀, one_mul]
        _ ≤ ∑ i ∈ H₀, w i * z i a0 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
            refine mul_le_mul_of_nonneg_left ?_ hwi_pos.le
            have hzi_ge : -E.ω i a0 ≤ z i a0 := by
              have h0 := (hz_mem i hi).1 a0
              simp only [PiLp.add_apply] at h0
              linarith
            have hω_le : E.ω i a0 ≤ (∑ j : Fin h, E.ω j) a0 := by
              rw [bundle_sum_apply]
              exact Finset.single_le_sum (fun j _ => E.ω_mem j a0) (Finset.mem_univ i)
            linarith
    have hW_a0_le : (∑ j : Fin h, E.ω j) a0 ≤ ‖∑ j : Fin h, E.ω j‖ := by
      have h1 := PiLp.norm_apply_le (∑ j : Fin h, E.ω j) a0
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans h1
    linarith
  -- Floor-round weights: k i = ⌊κ * w i⌋
  let k_nat : Fin h → ℕ := fun i => if i ∈ H₀ then Nat.floor ((κ : ℝ) * w i) else 0
  let K : ℕ := ∑ i ∈ H₀, k_nat i
  have hk_le : ∀ i ∈ H₀, (k_nat i : ℝ) ≤ (κ : ℝ) * w i := by
    intro i hi
    simp only [k_nat, hi, ↓reduceIte]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg κ) (hw_nonneg i))
  have hk_lt : ∀ i ∈ H₀, (κ : ℝ) * w i - (k_nat i : ℝ) < 1 := by
    intro i hi
    simp only [k_nat, hi, ↓reduceIte]
    linarith [Nat.lt_floor_add_one ((κ : ℝ) * w i)]
  have hK_le_κ : K ≤ κ := by
    have hreal : (K : ℝ) ≤ (κ : ℝ) := by
      calc (K : ℝ) = ∑ i ∈ H₀, (k_nat i : ℝ) := by simp [K]
        _ ≤ ∑ i ∈ H₀, (κ : ℝ) * w i := Finset.sum_le_sum hk_le
        _ = (κ : ℝ) * ∑ i ∈ H₀, w i := by rw [← Finset.mul_sum]
        _ = (κ : ℝ) := by rw [hw_sum_H₀, mul_one]
    exact_mod_cast hreal
  -- Key estimate: ∑ i ∈ H₀, k_nat i • z i is strictly negative in every coordinate
  let Zsum : Bundle ℓ := ∑ i ∈ H₀, (k_nat i : ℝ) • z i
  have hZsum_neg : ∀ a : Fin ℓ, Zsum a < 0 := by
    intro a
    have hcoord_comb := congrArg (fun v : Bundle ℓ => v a) hz_comb
    rw [bundle_sum_apply] at hcoord_comb
    simp only [PiLp.smul_apply, smul_eq_mul, hones_apply, mul_one] at hcoord_comb
    have hZsum_a : Zsum a = -(κ : ℝ) * δ + ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a) := by
      simp only [Zsum]
      rw [bundle_sum_apply]
      have h1 : ∑ i ∈ H₀, ((k_nat i : ℝ) • z i) a =
          ∑ i ∈ H₀, ((κ : ℝ) * (w i * z i a) + ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hcoord_comb]
      ring
    have hrem_le : ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a) ≤
        (∑ j : Fin h, E.ω j) a := by
      calc ∑ i ∈ H₀, ((κ : ℝ) * w i - (k_nat i : ℝ)) * (-z i a)
          ≤ ∑ i ∈ H₀, E.ω i a := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hr0 : 0 ≤ (κ : ℝ) * w i - (k_nat i : ℝ) := by linarith [hk_le i hi]
            have hr1 : (κ : ℝ) * w i - (k_nat i : ℝ) ≤ 1 := (hk_lt i hi).le
            have hneg_le : -z i a ≤ E.ω i a := by
              have h0 := (hz_mem i hi).1 a
              simp only [PiLp.add_apply] at h0
              linarith
            by_cases hsign : 0 ≤ -z i a
            · nlinarith [E.ω_mem i a]
            · nlinarith [E.ω_mem i a]
        _ ≤ ∑ j : Fin h, E.ω j a :=
            Finset.sum_le_univ_sum_of_nonneg (fun j => E.ω_mem j a)
        _ = (∑ j : Fin h, E.ω j) a := by rw [bundle_sum_apply]
    have hWa_lt : (∑ j : Fin h, E.ω j) a < 2 * γ := by
      have h1 := PiLp.norm_apply_le (∑ j : Fin h, E.ω j) a
      rw [Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt ((le_abs_self _).trans h1) hW_lt
    have hκδ_gt : 4 * γ < (κ : ℝ) * δ := by
      have h8 : 8 * γ ^ 2 ≤ (κ : ℝ) * δ ^ 2 := (div_le_iff₀ (pow_pos hδ_pos 2)).mp hκ
      have h8' : 8 * γ ^ 2 / δ ≤ (κ : ℝ) * δ := by
        rw [div_le_iff₀ hδ_pos]
        nlinarith
      have h4 : 4 * γ < 8 * γ ^ 2 / δ := by
        rw [lt_div_iff₀ hδ_pos]
        nlinarith
      linarith
    linarith
  -- Deduce 0 < K
  have hK_pos : 0 < K := by
    by_contra hK0
    push Not at hK0
    have hKeq0 : K = 0 := Nat.eq_zero_of_le_zero hK0
    have hall0 : ∀ i ∈ H₀, k_nat i = 0 := (Finset.sum_eq_zero_iff).mp hKeq0
    have hZ0 : Zsum = 0 := Finset.sum_eq_zero fun i hi => by simp [hall0 i hi]
    have hneg := hZsum_neg ⟨0, hℓ⟩
    rw [hZ0] at hneg
    simp at hneg
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  -- Build coalition S = {(j, i) : j.1 < k_nat i} in replica E n
  let S : Finset (Fin n × Fin h) := Finset.univ.filter (fun c : Fin n × Fin h => c.1.1 < k_nat c.2)
  have hk_le_n : ∀ i : Fin h, k_nat i ≤ n := by
    intro i
    by_cases hi : i ∈ H₀
    · calc k_nat i ≤ ∑ j ∈ H₀, k_nat j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        _ = K := rfl
        _ ≤ κ := hK_le_κ
        _ ≤ n := hnκ
    · simp [k_nat, hi]
  have hfiber_card : ∀ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
      k_nat i := by
    intro i
    have hbij : (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
        (Finset.range (k_nat i)).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h
        exact Fin.ext h
      · intro m hm
        have hlt : m < k_nat i := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hlt (hk_le_n i)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hS_sum_type : ∀ f : Fin h → Bundle ℓ,
      ∑ c ∈ S, f c.2 = ∑ i ∈ H₀, (k_nat i : ℝ) • f i := by
    intro f
    have h1 : ∑ c ∈ S, f c.2 =
        ∑ i : Fin h, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_nat i), f i := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [h1]
    have h2 : ∑ i : Fin h, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k_nat i), f i =
        ∑ i : Fin h, (k_nat i : ℝ) • f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, hfiber_card i, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp [k_nat, hi]
  have hS_card : S.card = K := by
    have h1 : S.card = ∑ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card := by
      simp only [S, Finset.card_filter]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [h1]
    have h2 : ∑ i : Fin h, (Finset.univ.filter (fun j : Fin n => j.1 < k_nat i)).card =
        ∑ i : Fin h, k_nat i := Finset.sum_congr rfl fun i _ => hfiber_card i
    rw [h2]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp [k_nat, hi]
  have hS_le_κ : S.card ≤ κ := by rw [hS_card]; exact hK_le_κ
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hS_card]; exact hK_pos)
  -- Define strictly positive surplus s_vec and blocking S-allocation y_alloc
  let s_vec : Bundle ℓ := -(((K : ℝ)⁻¹) • Zsum)
  have hs_pos : ∀ a : Fin ℓ, 0 < s_vec a := by
    intro a
    simp only [s_vec, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := hZsum_neg a
    nlinarith [inv_pos.mpr hK_pos_r]
  let y_alloc : Fin n × Fin h → Bundle ℓ := fun c => z c.2 + E.ω c.2 + s_vec
  have hS_alloc : IsSAllocation (replica E n) S y_alloc := by
    refine ⟨?_, ?_⟩
    · intro c hc
      have hlt : c.1.1 < k_nat c.2 := (Finset.mem_filter.mp hc).2
      have hc_H₀ : c.2 ∈ H₀ := by
        by_contra hnot
        simp [k_nat, hnot] at hlt
      intro a
      simp only [y_alloc, PiLp.add_apply]
      have h0 := (hz_mem c.2 hc_H₀).1 a
      simp only [PiLp.add_apply] at h0
      linarith [hs_pos a]
    · have hsum_y : ∑ c ∈ S, y_alloc c = ∑ i ∈ H₀, (k_nat i : ℝ) • (z i + E.ω i + s_vec) :=
        hS_sum_type (fun i => z i + E.ω i + s_vec)
      have hsum_ω : ∑ c ∈ S, (replica E n).ω c = ∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i :=
        hS_sum_type (fun i => E.ω i)
      rw [hsum_y, hsum_ω]
      simp only [smul_add, Finset.sum_add_distrib]
      have hKs : ∑ i ∈ H₀, (k_nat i : ℝ) • s_vec = -Zsum := by
        rw [← Finset.sum_smul]
        have hKcast : ∑ i ∈ H₀, (k_nat i : ℝ) = (K : ℝ) := by simp [K]
        rw [hKcast]
        simp only [s_vec, smul_neg, smul_inv_smul₀ hK_pos_r.ne']
      rw [hKs]
      change Zsum + (∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i) + -Zsum = ∑ i ∈ H₀, (k_nat i : ℝ) • E.ω i
      abel
  have hS_imp : ∀ c ∈ S, (replica E n).u c (replicate n x c) < (replica E n).u c (y_alloc c) := by
    intro c hc
    have hlt : c.1.1 < k_nat c.2 := (Finset.mem_filter.mp hc).2
    have hc_H₀ : c.2 ∈ H₀ := by
      by_contra hnot
      simp [k_nat, hnot] at hlt
    change E.u c.2 (x c.2) < E.u c.2 (z c.2 + E.ω c.2 + s_vec)
    have hmem_z : z c.2 + E.ω c.2 ∈ orthant ℓ := (hz_mem c.2 hc_H₀).1
    have hmem_y : z c.2 + E.ω c.2 + s_vec ∈ orthant ℓ := by
      intro a
      have hz0 := hmem_z a
      simp only [PiLp.add_apply] at hz0 ⊢
      linarith [hs_pos a]
    have hle : ∀ a : Fin ℓ, (z c.2 + E.ω c.2) a ≤ (z c.2 + E.ω c.2 + s_vec) a := by
      intro a
      simp only [PiLp.add_apply]
      linarith [hs_pos a]
    have hne : z c.2 + E.ω c.2 ≠ z c.2 + E.ω c.2 + s_vec := by
      intro heq
      have hcoord := congrArg (fun v : Bundle ℓ => v ⟨0, hℓ⟩) heq
      simp only [PiLp.add_apply] at hcoord
      linarith [hs_pos ⟨0, hℓ⟩]
    have hmono_lt := hE.strictMono c.2 (z c.2 + E.ω c.2) hmem_z
      (z c.2 + E.ω c.2 + s_vec) hmem_y hle hne
    linarith [(hz_mem c.2 hc_H₀).2]
  exact hcore.2 S hS_le_κ ⟨hS_ne, y_alloc, hS_alloc, hS_imp⟩
