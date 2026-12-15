-- Prove2me | solution 1 for DualMirrorAlloc.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:59:30.490407+00:00
-- url     : https://prove2.me/submissions/33a35112-92e8-4c87-a036-8dfaef6323d6

import Mathlib
import Definitions.hex_a2.hex_74.Def_DualMirrorAlloc_Bregman
import Definitions.hex_fb.hex_79.Def_DualMirrorAlloc_Model
import Theorems.hex_11.hex_b8.Thm_DualMirrorAlloc_eq_10
import Theorems.hex_44.hex_08.Thm_DualMirrorAlloc_eq_11
import Theorems.hex_e3.hex_91.Thm_DualMirrorAlloc_eq_12
import Theorems.hex_fb.hex_f8.Thm_DualMirrorAlloc_pivot_bound

open MeasureTheory DualMirrorAlloc Filter Topology
open scoped Classical

private lemma pos_mem_interior_orthant {m : ℕ} {x : Fin m → ℝ} (hx : ∀ j, 0 < x j) :
    x ∈ interior (orthant m) := by
  have hopen : IsOpen (Set.univ.pi (fun _ : Fin m => Set.Ioi (0 : ℝ))) :=
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hsub : Set.univ.pi (fun _ : Fin m => Set.Ioi (0 : ℝ)) ⊆ orthant m := by
    intro y hy j
    exact le_of_lt (hy j (Set.mem_univ j))
  exact interior_maximal hsub hopen (fun j _ => hx j)

private lemma mirrorStep_mem_and_diff {m : ℕ}
    {h : (Fin m → ℝ) → ℝ} {σ : ℝ} (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    {η : ℝ} (hη : 0 < η)
    {md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hmd : IsMirrorStep h η md)
    (g mu : Fin m → ℝ) (hmu : mu ∈ orthant m)
    (hmud : DifferentiableWithinAt ℝ h (orthant m) mu) :
    md g mu ∈ orthant m ∧ DifferentiableWithinAt ℝ h (orthant m) (md g mu) := by
  obtain ⟨hmem, hmin⟩ := hmd g mu hmu hmud
  refine ⟨hmem, ?_⟩
  rcases hA2.1 with hdiffOn | hES
  · exact hdiffOn (md g mu) hmem
  · set mu' := md g mu
    suffices hint : mu' ∈ interior (orthant m) by
      exact (hES.1 mu' hint).differentiableWithinAt
    by_contra hnotint
    have hfront : mu' ∈ frontier (orthant m) := by
      have hcl : closure (orthant m) = orthant m := isClosed_Ici.closure_eq
      rw [frontier, hcl]
      exact ⟨hmem, hnotint⟩
    let ones : Fin m → ℝ := fun _ => 1
    let L0 : (Fin m → ℝ) → ℝ := fun v => η * (g ⬝ᵥ v) - fderivWithin ℝ h (orthant m) mu v
    have hL0_sub : ∀ ν : Fin m → ℝ,
        L0 ν - L0 mu' = η * (g ⬝ᵥ (ν - mu')) - fderivWithin ℝ h (orthant m) mu (ν - mu') := by
      intro ν
      simp only [L0]
      rw [dotProduct_sub, map_sub]
      ring
    have hmin_h : ∀ ν ∈ orthant m, h mu' - h ν ≤ L0 ν - L0 mu' := by
      intro ν hν
      have h1 := hmin ν hν
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hη)
      have hηne : η ≠ 0 := ne_of_gt hη
      have hmul : ∀ a b : ℝ, η * (a + b / η) = η * a + b := fun a b => by
        field_simp [hηne]
      rw [hmul, hmul] at h2
      unfold bregman at h2
      have hmap : fderivWithin ℝ h (orthant m) mu (ν - mu) -
          fderivWithin ℝ h (orthant m) mu (mu' - mu) =
          fderivWithin ℝ h (orthant m) mu (ν - mu') := by
        rw [← map_sub]
        congr 1; ext j; simp
      rw [hL0_sub, dotProduct_sub]
      linarith
    have hL0_smul : ∀ (t : ℝ), L0 (mu' + t • ones) - L0 mu' = t * L0 ones := by
      intro t
      rw [hL0_sub]
      have hsub : (mu' + t • ones) - mu' = t • ones := by ext j; simp
      rw [hsub, dotProduct_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp only [L0]
      ring
    let p : ℝ → Fin m → ℝ := fun t => mu' + t • ones
    have hp_int : ∀ t : ℝ, 0 < t → p t ∈ interior (orthant m) := by
      intro t ht
      refine pos_mem_interior_orthant fun j => ?_
      have h0 : 0 ≤ mu' j := hmem j
      simp [p, ones]
      linarith
    have hp_conv : ∀ t : ℝ, 0 < t → ∀ ν ∈ orthant m,
        fderiv ℝ h (p t) (ν - p t) ≤ h ν - h (p t) := by
      intro t ht ν hν
      have hint_t := hp_int t ht
      have hdiff_t : DifferentiableAt ℝ h (p t) := hES.1 (p t) hint_t
      have hnhds : orthant m ∈ 𝓝 (p t) := mem_interior_iff_mem_nhds.mp hint_t
      have hfdeq : fderivWithin ℝ h (orthant m) (p t) = fderiv ℝ h (p t) :=
        fderivWithin_of_mem_nhds hnhds
      have hsc := hA2.2 ν hν (p t) (interior_subset hint_t) hdiff_t.differentiableWithinAt
      rw [hfdeq] at hsc
      have hsq : 0 ≤ σ / 2 * (l1norm (ν - p t)) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    have hdiff_h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, h mu' - h (p t) ≤ t * L0 ones := by
      intro t ht
      have h1 := hmin_h (p t) (interior_subset (hp_int t ht.1))
      rw [hL0_smul] at h1
      exact h1
    have hL_ones_lo : ∀ t ∈ Set.Ioc (0 : ℝ) 1, -L0 ones ≤ fderiv ℝ h (p t) ones := by
      intro t ht
      have h1 := hp_conv t ht.1 mu' hmem
      have hsub : mu' - p t = (-t) • ones := by ext j; simp [p]
      rw [hsub, map_smul, smul_eq_mul] at h1
      have h2 := hdiff_h t ht
      have h3 : -t * fderiv ℝ h (p t) ones ≤ t * L0 ones := by linarith
      nlinarith [ht.1]
    set M1 : ℝ := |h (mu' + (2 : ℝ) • ones) - h mu'| + |L0 ones|
    have hL_ones_hi : ∀ t ∈ Set.Ioc (0 : ℝ) 1, fderiv ℝ h (p t) ones ≤ M1 := by
      intro t ht
      have h2mem : mu' + (2 : ℝ) • ones ∈ orthant m := by
        intro j
        have h0 : 0 ≤ mu' j := hmem j
        simp [ones]
        linarith
      have h1 := hp_conv t ht.1 (mu' + (2 : ℝ) • ones) h2mem
      have hsub : (mu' + (2 : ℝ) • ones) - p t = (2 - t) • ones := by
        ext j; simp [p, ones]
      rw [hsub, map_smul, smul_eq_mul] at h1
      have h2 := hdiff_h t ht
      have h3 : (2 - t) * fderiv ℝ h (p t) ones ≤ M1 := by
        have habs1 : h (mu' + (2 : ℝ) • ones) - h mu' ≤ |h (mu' + (2 : ℝ) • ones) - h mu'| :=
          le_abs_self _
        have habs2 : t * L0 ones ≤ |L0 ones| := by
          calc
            t * L0 ones ≤ |t * L0 ones| := le_abs_self _
            _ = t * |L0 ones| := by rw [abs_mul, abs_of_pos ht.1]
            _ ≤ 1 * |L0 ones| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
            _ = |L0 ones| := one_mul _
        linarith
      have hM1 : 0 ≤ M1 := add_nonneg (abs_nonneg _) (abs_nonneg _)
      by_cases hsign : 0 ≤ fderiv ℝ h (p t) ones
      · nlinarith [ht.2]
      · linarith
    set B1 : ℝ := max |L0 ones| M1
    have hB1_nonneg : 0 ≤ B1 := le_trans (abs_nonneg _) (le_max_left _ _)
    have hL_ones_abs : ∀ t ∈ Set.Ioc (0 : ℝ) 1, |fderiv ℝ h (p t) ones| ≤ B1 := by
      intro t ht
      rw [abs_le]
      exact ⟨by linarith [hL_ones_lo t ht, le_abs_self (L0 ones), le_max_left |L0 ones| M1],
        le_trans (hL_ones_hi t ht) (le_max_right _ _)⟩
    let U : Fin m → ℝ := fun j =>
      |h (mu' + ones + Pi.single j (1 : ℝ)) - h mu'| + |L0 ones| + B1
    set Umax : ℝ := ∑ j : Fin m, U j
    have hU_nonneg : ∀ j, 0 ≤ U j := fun j => by
      dsimp [U]; positivity
    have hU_le : ∀ j, U j ≤ Umax := fun j =>
      Finset.single_le_sum (fun k _ => hU_nonneg k) (Finset.mem_univ j)
    have hUmax_nonneg : 0 ≤ Umax := Finset.sum_nonneg fun j _ => hU_nonneg j
    have hcoord_hi : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ j : Fin m,
        fderiv ℝ h (p t) (Pi.single j (1 : ℝ)) ≤ Umax := by
      intro t ht j
      have hνmem : mu' + ones + Pi.single j (1 : ℝ) ∈ orthant m := by
        intro k
        have h0 : 0 ≤ mu' k := hmem k
        have hs : 0 ≤ (Pi.single j (1 : ℝ) : Fin m → ℝ) k := by
          by_cases hkj : k = j <;> simp [hkj]
        simp [ones]
        linarith
      have h1 := hp_conv t ht.1 (mu' + ones + Pi.single j (1 : ℝ)) hνmem
      have hsub : (mu' + ones + Pi.single j (1 : ℝ)) - p t =
          (1 - t) • ones + Pi.single j (1 : ℝ) := by
        ext k; simp [p, ones]; ring
      rw [hsub, map_add, map_smul, smul_eq_mul] at h1
      have h2 := hdiff_h t ht
      have hlo : -B1 ≤ (1 - t) * fderiv ℝ h (p t) ones := by
        have hab := (abs_le.mp (hL_ones_abs t ht)).1
        nlinarith [ht.1, ht.2]
      have habs2 : t * L0 ones ≤ |L0 ones| := by
        calc
          t * L0 ones ≤ |t * L0 ones| := le_abs_self _
          _ = t * |L0 ones| := by rw [abs_mul, abs_of_pos ht.1]
          _ ≤ 1 * |L0 ones| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
          _ = |L0 ones| := one_mul _
      have habs1 : h (mu' + ones + Pi.single j (1 : ℝ)) - h mu' ≤
          |h (mu' + ones + Pi.single j (1 : ℝ)) - h mu'| := le_abs_self _
      have hleU : fderiv ℝ h (p t) (Pi.single j (1 : ℝ)) ≤ U j := by
        dsimp [U]; linarith
      exact le_trans hleU (hU_le j)
    have hones_sum : ones = ∑ k : Fin m, Pi.single k (1 : ℝ) := by
      ext j
      simp [ones, Finset.sum_apply, Pi.single_apply]
    set B : ℝ := max Umax (B1 + (m : ℝ) * Umax)
    have hB_nonneg : 0 ≤ B := le_trans hUmax_nonneg (le_max_left _ _)
    have hcoord_abs : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ j : Fin m,
        |fderiv ℝ h (p t) (Pi.single j (1 : ℝ))| ≤ B := by
      intro t ht j
      rw [abs_le]
      refine ⟨?_, le_trans (hcoord_hi t ht j) (le_max_left _ _)⟩
      have hsum_eq : fderiv ℝ h (p t) ones =
          ∑ k : Fin m, fderiv ℝ h (p t) (Pi.single k (1 : ℝ)) := by
        conv_lhs => rw [hones_sum]
        rw [map_sum]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun k => fderiv ℝ h (p t) (Pi.single k (1 : ℝ))) (Finset.mem_univ j)
      have herase_le : ∑ k ∈ Finset.univ.erase j, fderiv ℝ h (p t) (Pi.single k (1 : ℝ)) ≤
          (m : ℝ) * Umax := by
        calc
          ∑ k ∈ Finset.univ.erase j, fderiv ℝ h (p t) (Pi.single k (1 : ℝ))
              ≤ ∑ _k ∈ Finset.univ.erase j, Umax :=
                Finset.sum_le_sum fun k _ => hcoord_hi t ht k
          _ = ((Finset.univ.erase j).card : ℝ) * Umax := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (m : ℝ) * Umax := by
                apply mul_le_mul_of_nonneg_right _ hUmax_nonneg
                exact_mod_cast (Finset.card_le_univ _).trans (by simp)
      have hlo_ones := (abs_le.mp (hL_ones_abs t ht)).1
      linarith [le_max_right Umax (B1 + (m : ℝ) * Umax)]
    have hnorm_le : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖fderiv ℝ h (p t)‖ ≤ (m : ℝ) * B := by
      intro t ht
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg m) hB_nonneg) ?_
      intro v
      have hv_eq : v = ∑ j : Fin m, v j • Pi.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv_eq]
      rw [map_sum]
      simp_rw [map_smul, smul_eq_mul]
      calc
        ‖∑ j : Fin m, v j * fderiv ℝ h (p t) (Pi.single j (1 : ℝ))‖
            ≤ ∑ j : Fin m, ‖v j * fderiv ℝ h (p t) (Pi.single j (1 : ℝ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j : Fin m, B * ‖v‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
              exact mul_le_mul (hcoord_abs t ht j) (norm_le_pi_norm v j)
                (norm_nonneg (v j)) hB_nonneg
        _ = (m : ℝ) * B * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    have hp_tend : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝[interior (orthant m)] mu') := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
        have hp0 : p 0 = mu' := by simp [p]
        simpa [hp0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hp_int t ht
    have hblow := (hES.2 mu' hfront).comp hp_tend
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (m : ℝ) * B + 1 ≤ ‖fderiv ℝ h (p t)‖ :=
      (tendsto_atTop.mp hblow) ((m : ℝ) * B + 1)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    linarith [hnorm_le t ht2]

private lemma dualIter_mem_and_diff {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ)
    (h : (Fin m → ℝ) → ℝ) (σ : ℝ) (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    (η : ℝ) (hη : 0 < η)
    (mu₁ : Fin m → ℝ) (hmu₁ : mu₁ ∈ orthant m)
    (hmu₁d : DifferentiableWithinAt ℝ h (orthant m) mu₁)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (hmd : IsMirrorStep h η md)
    (T : ℕ) (γ : Fin T → S) :
    ∀ k : ℕ, dualIter R ρ act md mu₁ γ k ∈ orthant m ∧
      DifferentiableWithinAt ℝ h (orthant m) (dualIter R ρ act md mu₁ γ k) := by
  intro k
  induction k with
  | zero => exact ⟨hmu₁, hmu₁d⟩
  | succ k ih =>
    unfold dualIter runState
    split_ifs with hk
    · exact mirrorStep_mem_and_diff hσ hA2 hη hmd _ _ ih.1 ih.2
    · exact ih

private lemma mirrorStep_l1_step_bound {m : ℕ}
    {h : (Fin m → ℝ) → ℝ} {σ : ℝ} (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    {η : ℝ} (hη : 0 < η)
    {md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} (hmd : IsMirrorStep h η md)
    (g mu : Fin m → ℝ) (hmu : mu ∈ orthant m)
    (hmud : DifferentiableWithinAt ℝ h (orthant m) mu)
    (G : ℝ) (hG0 : 0 ≤ G) (hG : ∀ j, |g j| ≤ G) :
    l1norm (md g mu - mu) ≤ 2 * η * G / σ := by
  obtain ⟨hmem, hmin⟩ := hmd g mu hmu hmud
  have h1 := hmin mu hmu
  have hb0 : bregman (orthant m) h mu mu = 0 := by unfold bregman; simp
  rw [hb0, zero_div, add_zero] at h1
  have hsc := hA2.2 (md g mu) hmem mu hmu hmud
  have hb_ge : σ / 2 * (l1norm (md g mu - mu)) ^ 2 ≤ bregman (orthant m) h (md g mu) mu := by
    unfold bregman; linarith
  have hdiv : σ / 2 * (l1norm (md g mu - mu)) ^ 2 / η ≤ g ⬝ᵥ (mu - md g mu) := by
    have h2 : σ / 2 * (l1norm (md g mu - mu)) ^ 2 / η ≤
        bregman (orthant m) h (md g mu) mu / η :=
      div_le_div_of_nonneg_right hb_ge (le_of_lt hη)
    rw [dotProduct_sub]; linarith
  have hdot : g ⬝ᵥ (mu - md g mu) ≤ G * l1norm (md g mu - mu) := by
    unfold dotProduct l1norm
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      g j * (mu - md g mu) j
          ≤ |g j * (mu - md g mu) j| := le_abs_self _
      _ = |g j| * |md g mu j - mu j| := by rw [abs_mul, Pi.sub_apply, abs_sub_comm]
      _ ≤ G * |md g mu j - mu j| := mul_le_mul_of_nonneg_right (hG j) (abs_nonneg _)
  set d := l1norm (md g mu - mu)
  have hd0 : 0 ≤ d := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hquad : σ * d ^ 2 ≤ 2 * η * G * d := by
    have h3 : σ / 2 * d ^ 2 / η ≤ G * d := le_trans hdiv hdot
    have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 * η by positivity)
    have hηne : η ≠ 0 := ne_of_gt hη
    have hlhs : σ / 2 * d ^ 2 / η * (2 * η) = σ * d ^ 2 := by field_simp [hηne]
    rw [hlhs] at h4; linarith
  by_cases hdz : d = 0
  · rw [hdz]; positivity
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hdz)
    have hlin : σ * d ≤ 2 * η * G := by nlinarith
    exact (le_div_iff₀ hσ).mpr (by linarith)

private lemma l1norm_add_le {m : ℕ} (u v : Fin m → ℝ) :
    l1norm (u + v) ≤ l1norm u + l1norm v := by
  unfold l1norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => abs_add_le (u j) (v j)

private lemma dualIter_l1_bound {S : Type*} {d m : ℕ} (hm : 0 < m)
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (h : (Fin m → ℝ) → ℝ) (σ : ℝ) (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    (η : ℝ) (hη : 0 < η)
    (mu₁ : Fin m → ℝ) (hmu₁ : mu₁ ∈ orthant m)
    (hmu₁d : DifferentiableWithinAt ℝ h (orthant m) mu₁)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (hmd : IsMirrorStep h η md)
    (T : ℕ) (γ : Fin T → S) :
    ∀ k : ℕ, l1norm (dualIter R ρ act md mu₁ γ k) ≤
      l1norm mu₁ + (k : ℝ) * (2 * η * (bbar + rhoMax ρ) / σ) := by
  have hrho_le : ∀ j : Fin m, ρ j ≤ rhoMax ρ := fun j =>
    le_ciSup (Set.finite_range ρ).bddAbove j
  have hG0 : 0 ≤ bbar + rhoMax ρ := by
    have h0 : 0 < ρ ⟨0, hm⟩ := hmodel.rho_pos ⟨0, hm⟩
    linarith [hA1.2.1, hrho_le ⟨0, hm⟩]
  have hstep0 : 0 ≤ 2 * η * (bbar + rhoMax ρ) / σ := by positivity
  have hiter := dualIter_mem_and_diff R ρ h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d act md hmd T γ
  intro k
  induction k with
  | zero => simp [dualIter, runState]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
    rw [hcast]
    unfold dualIter runState
    split_ifs with hk
    · set mu := dualIter R ρ act md mu₁ γ k
      set s := γ ⟨k, hk⟩
      set xt := act s mu
      have hxt_mem : xt ∈ R.X s := (hact s mu (hiter k).1).1
      have hG : ∀ j, |(ρ - R.b s xt) j| ≤ bbar + rhoMax ρ := by
        intro j
        have hb0 : 0 ≤ R.b s xt j := ((hA1.2.2 s).2 xt hxt_mem).2.1 j
        have hble : R.b s xt j ≤ bbar := ((hA1.2.2 s).2 xt hxt_mem).2.2 j
        have hρ0 : 0 < ρ j := hmodel.rho_pos j
        have hρle : ρ j ≤ rhoMax ρ := hrho_le j
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith
      have hdiff := mirrorStep_l1_step_bound hσ hA2 hη hmd (ρ - R.b s xt) mu
        (hiter k).1 (hiter k).2 (bbar + rhoMax ρ) hG0 hG
      have htri : l1norm (md (ρ - R.b s xt) mu) ≤ l1norm (md (ρ - R.b s xt) mu - mu) + l1norm mu := by
        have heq : md (ρ - R.b s xt) mu = (md (ρ - R.b s xt) mu - mu) + mu := by ext j; simp
        conv_lhs => rw [heq]
        exact l1norm_add_le _ _
      change l1norm (md (ρ - R.b s xt) mu) ≤ _
      linarith
    · change l1norm (dualIter R ρ act md mu₁ γ k) ≤ _
      linarith

private lemma fstar_eq_act {S : Type*} {d m : ℕ}
    (R : Requests S d m) (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (s : S) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    fstar R s mu = R.f s (act s mu) - mu ⬝ᵥ R.b s (act s mu) := by
  unfold fstar
  have h := hact s mu hmu
  refine IsGreatest.csSup_eq ⟨⟨act s mu, h.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact h.2 x hx

private lemma fstar_bounds {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (s : S) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    0 ≤ fstar R s mu ∧ fstar R s mu ≤ fbar := by
  rw [fstar_eq_act R act hact s mu hmu]
  have h := hact s mu hmu
  refine ⟨?_, ?_⟩
  · have h0 := h.2 0 (hmodel.zero_mem s)
    rw [hmodel.b_zero s, dotProduct_zero, sub_zero] at h0
    exact le_trans (hmodel.f_nonneg s 0 (hmodel.zero_mem s)) h0
  · have hf_le : R.f s (act s mu) ≤ fbar := ((hA1.2.2 s).2 _ h.1).1.2
    have hb0 : 0 ≤ R.b s (act s mu) := ((hA1.2.2 s).2 _ h.1).2.1
    have hdot : 0 ≤ mu ⬝ᵥ R.b s (act s mu) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hmu j) (hb0 j)
    linarith

private lemma fstar_lipschitz {S : Type*} {d m : ℕ}
    (R : Requests S d m) (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (s : S) (mu nu : Fin m → ℝ) (hmu : mu ∈ orthant m) (hnu : nu ∈ orthant m) :
    |fstar R s mu - fstar R s nu| ≤ bbar * l1norm (mu - nu) := by
  have hle : ∀ u ∈ orthant m, ∀ v ∈ orthant m,
      fstar R s u - fstar R s v ≤ bbar * l1norm (u - v) := by
    intro u hu v hv
    rw [fstar_eq_act R act hact s u hu, fstar_eq_act R act hact s v hv]
    have hu_act := hact s u hu
    have hv_act := hact s v hv
    have hopt := hv_act.2 (act s u) hu_act.1
    have hsub : (R.f s (act s u) - u ⬝ᵥ R.b s (act s u)) -
        (R.f s (act s v) - v ⬝ᵥ R.b s (act s v)) ≤ (v - u) ⬝ᵥ R.b s (act s u) := by
      rw [sub_dotProduct]; linarith
    have hdot : (v - u) ⬝ᵥ R.b s (act s u) ≤ bbar * l1norm (u - v) := by
      unfold dotProduct l1norm
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hb0 : 0 ≤ R.b s (act s u) j := ((hA1.2.2 s).2 _ hu_act.1).2.1 j
      have hble : R.b s (act s u) j ≤ bbar := ((hA1.2.2 s).2 _ hu_act.1).2.2 j
      calc
        (v - u) j * R.b s (act s u) j
            ≤ |(v - u) j * R.b s (act s u) j| := le_abs_self _
        _ = |u j - v j| * R.b s (act s u) j := by
            rw [abs_mul, Pi.sub_apply, abs_sub_comm, abs_of_nonneg hb0]
        _ ≤ |u j - v j| * bbar := mul_le_mul_of_nonneg_left hble (abs_nonneg _)
        _ = bbar * |(u - v) j| := by simp [mul_comm]
    exact le_trans hsub hdot
  rw [abs_le]
  refine ⟨?_, hle mu hmu nu hnu⟩
  have hsym := hle nu hnu mu hmu
  have hl1 : l1norm (nu - mu) = l1norm (mu - nu) := by
    unfold l1norm
    refine Finset.sum_congr rfl fun j _ => by simp [abs_sub_comm]
  rw [hl1] at hsym
  linarith

private lemma measurable_fstar_fixed {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (hf_act : Measurable (fun p : S × (Fin m → ℝ) => R.f p.1 (act p.1 p.2)))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    Measurable (fun s => fstar R s mu) := by
  have heq : (fun s => fstar R s mu) =
      fun s => R.f s (act s mu) - mu ⬝ᵥ R.b s (act s mu) := by
    ext s; exact fstar_eq_act R act hact s mu hmu
  rw [heq]
  have hf : Measurable (fun s => R.f s (act s mu)) :=
    hf_act.comp (measurable_id.prodMk measurable_const)
  have hb : Measurable (fun s => R.b s (act s mu)) :=
    hb_act.comp (measurable_id.prodMk measurable_const)
  have hdot : Measurable (fun s => mu ⬝ᵥ R.b s (act s mu)) := by
    unfold dotProduct
    exact Finset.measurable_sum Finset.univ fun j _ =>
      measurable_const.mul ((measurable_pi_apply j).comp hb)
  exact hf.sub hdot

private lemma integrable_fstar_fixed {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (hf_act : Measurable (fun p : S × (Fin m → ℝ) => R.f p.1 (act p.1 p.2)))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (P : Measure S) [IsProbabilityMeasure P]
    (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    Integrable (fun s => fstar R s mu) P := by
  refine Integrable.of_bound
    (measurable_fstar_fixed R act hact hf_act hb_act mu hmu).aestronglyMeasurable fbar ?_
  filter_upwards with s
  have hb := fstar_bounds R ρ hmodel fbar bbar hA1 act hact s mu hmu
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

private lemma continuousOn_dualBar {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (hf_act : Measurable (fun p : S × (Fin m → ℝ) => R.f p.1 (act p.1 p.2)))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (P : Measure S) [IsProbabilityMeasure P] :
    ContinuousOn (dualBar R ρ P) (orthant m) := by
  unfold dualBar
  have h1 : ContinuousOn (fun mu => ∫ s, fstar R s mu ∂P) (orthant m) := by
    rw [Metric.continuousOn_iff]
    intro mu hmu ε hε
    let L : ℝ := (m : ℝ) * bbar + 1
    have hLpos : 0 < L := by
      have : 0 ≤ (m : ℝ) * bbar := mul_nonneg (Nat.cast_nonneg m) hA1.2.1
      linarith
    refine ⟨ε / L, div_pos hε hLpos, fun nu hnu hdist => ?_⟩
    have hint_mu := integrable_fstar_fixed R ρ hmodel fbar bbar hA1 act hact hf_act hb_act P mu hmu
    have hint_nu := integrable_fstar_fixed R ρ hmodel fbar bbar hA1 act hact hf_act hb_act P nu hnu
    have hl1_le : l1norm (nu - mu) ≤ (m : ℝ) * dist nu mu := by
      unfold l1norm
      calc
        ∑ j : Fin m, |(nu - mu) j|
            ≤ ∑ _j : Fin m, dist nu mu := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [dist_eq_norm, Pi.sub_apply, ← Real.norm_eq_abs]
              exact norm_le_pi_norm (nu - mu) j
        _ = (m : ℝ) * dist nu mu := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbound : dist (∫ s, fstar R s nu ∂P) (∫ s, fstar R s mu ∂P) ≤
        ((m : ℝ) * bbar) * dist nu mu := by
      rw [Real.dist_eq, ← integral_sub hint_nu hint_mu]
      calc
        |∫ s, (fstar R s nu - fstar R s mu) ∂P|
            = ‖∫ s, (fstar R s nu - fstar R s mu) ∂P‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s, ‖fstar R s nu - fstar R s mu‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _s, (bbar * l1norm (nu - mu)) ∂P := by
            refine integral_mono (hint_nu.sub hint_mu).norm (integrable_const _) fun s => ?_
            rw [Real.norm_eq_abs]
            exact fstar_lipschitz R fbar bbar hA1 act hact s nu mu hnu hmu
        _ = bbar * l1norm (nu - mu) := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ bbar * ((m : ℝ) * dist nu mu) := mul_le_mul_of_nonneg_left hl1_le hA1.2.1
        _ = ((m : ℝ) * bbar) * dist nu mu := by ring
    have hLlt : ((m : ℝ) * bbar) * dist nu mu ≤ L * dist nu mu :=
      mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg
    have hmul : L * dist nu mu < L * (ε / L) := mul_lt_mul_of_pos_left hdist hLpos
    have hcancel : L * (ε / L) = ε := mul_div_cancel₀ ε (ne_of_gt hLpos)
    linarith
  have h2 : Continuous (fun mu : Fin m → ℝ => ρ ⬝ᵥ mu) := by
    unfold dotProduct
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_apply j)
  exact h1.add h2.continuousOn

private lemma measurable_comp_continuousOn {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} (hF : ContinuousOn F (orthant m))
    {g : Ω → Fin m → ℝ} (hg : Measurable g) (hmem : ∀ ω, g ω ∈ orthant m) :
    Measurable (fun ω => F (g ω)) := by
  refine measurable_of_isOpen fun U hU => ?_
  have hopen_sub : IsOpen ((orthant m).domRestrict F ⁻¹' U) :=
    hU.preimage (continuousOn_iff_continuous_domRestrict.mp hF)
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hopen_sub
  have hpre : (fun ω => F (g ω)) ⁻¹' U = g ⁻¹' V := by
    ext ω
    have hmem_iff : (⟨g ω, hmem ω⟩ : orthant m) ∈ Subtype.val ⁻¹' V ↔
        (⟨g ω, hmem ω⟩ : orthant m) ∈ (orthant m).domRestrict F ⁻¹' U := by
      rw [hVeq]
    simpa [Set.mem_preimage, Set.domRestrict_apply] using hmem_iff.symm
  rw [hpre]
  exact hg hV.measurableSet

private lemma OPT_bounds {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (T : ℕ) (γ : Fin T → S) :
    0 ≤ OPT R ρ γ ∧ OPT R ρ γ ≤ (T : ℝ) * fbar := by
  let V : Set ℝ := {v | ∃ x : Fin T → Fin d → ℝ, (∀ t, x t ∈ R.X (γ t)) ∧
    (∑ t, R.b (γ t) (x t)) ≤ (T : ℝ) • ρ ∧ v = ∑ t, R.f (γ t) (x t)}
  have h0in : (∑ t : Fin T, R.f (γ t) 0) ∈ V := by
    refine ⟨fun _ => 0, fun t => hmodel.zero_mem (γ t), ?_, rfl⟩
    intro j
    have hsum0 : (∑ t : Fin T, R.b (γ t) 0) j = 0 := by simp [hmodel.b_zero]
    rw [hsum0, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg T) (le_of_lt (hmodel.rho_pos j))
  have hne : V.Nonempty := ⟨_, h0in⟩
  have hle : ∀ v ∈ V, v ≤ (T : ℝ) * fbar := by
    rintro v ⟨x, hx, _, rfl⟩
    calc
      ∑ t : Fin T, R.f (γ t) (x t)
          ≤ ∑ _t : Fin T, fbar := Finset.sum_le_sum fun t _ => ((hA1.2.2 (γ t)).2 (x t) (hx t)).1.2
      _ = (T : ℝ) * fbar := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hbdd : BddAbove V := ⟨(T : ℝ) * fbar, hle⟩
  refine ⟨?_, csSup_le hne hle⟩
  have h0nonneg : 0 ≤ ∑ t : Fin T, R.f (γ t) 0 :=
    Finset.sum_nonneg fun t _ => hmodel.f_nonneg (γ t) 0 (hmodel.zero_mem (γ t))
  exact le_trans h0nonneg (le_csSup hbdd h0in)

private lemma measurable_runState {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (mu₁ : Fin m → ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (hmd_meas : Measurable (Function.uncurry md))
    (T : ℕ) :
    ∀ k : ℕ, Measurable (fun γ : Fin T → S => runState R ρ act md mu₁ γ k) := by
  intro k
  induction k with
  | zero => unfold runState; exact measurable_const
  | succ k ih =>
    unfold runState
    split_ifs with hk
    · have hs : Measurable (fun γ : Fin T → S => γ ⟨k, hk⟩) :=
        measurable_pi_apply (⟨k, hk⟩ : Fin T)
      have hst1 : Measurable (fun γ : Fin T → S => (runState R ρ act md mu₁ γ k).1) :=
        measurable_fst.comp ih
      have hst2 : Measurable (fun γ : Fin T → S => (runState R ρ act md mu₁ γ k).2) :=
        measurable_snd.comp ih
      have hb_prop : Measurable (fun γ : Fin T → S =>
          R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1)) :=
        hb_act.comp (hs.prodMk hst1)
      have hset : MeasurableSet {γ : Fin T → S |
          R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) ≤
            (runState R ρ act md mu₁ γ k).2} := by
        have heq : {γ : Fin T → S |
            R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) ≤
              (runState R ρ act md mu₁ γ k).2} =
            ⋂ j : Fin m, {γ : Fin T → S |
              R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) j ≤
                (runState R ρ act md mu₁ γ k).2 j} := by
          ext γ; simp [Pi.le_def]
        rw [heq]
        exact MeasurableSet.iInter fun j =>
          measurableSet_le ((measurable_pi_apply j).comp hb_prop)
            ((measurable_pi_apply j).comp hst2)
      have hmd_part : Measurable (fun γ : Fin T → S =>
          md (ρ - R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1))
            (runState R ρ act md mu₁ γ k).1) :=
        hmd_meas.comp ((measurable_const.sub hb_prop).prodMk hst1)
      have hb_play : Measurable (fun γ : Fin T → S =>
          R.b (γ ⟨k, hk⟩) (if R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) ≤
            (runState R ρ act md mu₁ γ k).2
            then act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1 else 0)) := by
        have heq : (fun γ : Fin T → S =>
            R.b (γ ⟨k, hk⟩) (if R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) ≤
              (runState R ρ act md mu₁ γ k).2
              then act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1 else 0)) =
            fun γ => if R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) ≤
              (runState R ρ act md mu₁ γ k).2
              then R.b (γ ⟨k, hk⟩) (act (γ ⟨k, hk⟩) (runState R ρ act md mu₁ γ k).1) else 0 := by
          ext γ; split_ifs <;> simp [hmodel.b_zero]
        rw [heq]
        exact Measurable.ite hset hb_prop measurable_const
      exact hmd_part.prodMk (hst2.sub hb_play)
    · exact ih

private lemma measurable_b_played {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (mu₁ : Fin m → ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (hmd_meas : Measurable (Function.uncurry md))
    (T : ℕ) (t : Fin T) :
    Measurable (fun γ : Fin T → S => R.b (γ t) (played R ρ act md mu₁ γ t)) := by
  have hrun := measurable_runState R ρ hmodel mu₁ act md hb_act hmd_meas T t.val
  have hst1 : Measurable (fun γ : Fin T → S => dualIter R ρ act md mu₁ γ t.val) :=
    measurable_fst.comp hrun
  have hst2 : Measurable (fun γ : Fin T → S => budget R ρ act md mu₁ γ t.val) :=
    measurable_snd.comp hrun
  have hb_prop : Measurable (fun γ : Fin T → S => R.b (γ t) (proposed R ρ act md mu₁ γ t)) :=
    hb_act.comp ((measurable_pi_apply t).prodMk hst1)
  have hset : MeasurableSet {γ : Fin T → S |
      R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val} := by
    have heq : {γ : Fin T → S |
        R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val} =
        ⋂ j : Fin m, {γ : Fin T → S |
          R.b (γ t) (proposed R ρ act md mu₁ γ t) j ≤ budget R ρ act md mu₁ γ t.val j} := by
      ext γ; simp [Pi.le_def]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).comp hb_prop) ((measurable_pi_apply j).comp hst2)
  have heq : (fun γ : Fin T → S => R.b (γ t) (played R ρ act md mu₁ γ t)) =
      fun γ => if R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val
        then R.b (γ t) (proposed R ρ act md mu₁ γ t) else 0 := by
    ext γ; unfold played; split_ifs <;> simp [hmodel.b_zero]
  rw [heq]
  exact Measurable.ite hset hb_prop measurable_const

private lemma measurable_f_played {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (mu₁ : Fin m → ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hf_act : Measurable (fun p : S × (Fin m → ℝ) => R.f p.1 (act p.1 p.2)))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (hf_zero : Measurable (fun s => R.f s 0))
    (hmd_meas : Measurable (Function.uncurry md))
    (T : ℕ) (t : Fin T) :
    Measurable (fun γ : Fin T → S => R.f (γ t) (played R ρ act md mu₁ γ t)) := by
  have hrun := measurable_runState R ρ hmodel mu₁ act md hb_act hmd_meas T t.val
  have hst1 : Measurable (fun γ : Fin T → S => dualIter R ρ act md mu₁ γ t.val) :=
    measurable_fst.comp hrun
  have hst2 : Measurable (fun γ : Fin T → S => budget R ρ act md mu₁ γ t.val) :=
    measurable_snd.comp hrun
  have hb_prop : Measurable (fun γ : Fin T → S => R.b (γ t) (proposed R ρ act md mu₁ γ t)) :=
    hb_act.comp ((measurable_pi_apply t).prodMk hst1)
  have hf_prop : Measurable (fun γ : Fin T → S => R.f (γ t) (proposed R ρ act md mu₁ γ t)) :=
    hf_act.comp ((measurable_pi_apply t).prodMk hst1)
  have hset : MeasurableSet {γ : Fin T → S |
      R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val} := by
    have heq : {γ : Fin T → S |
        R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val} =
        ⋂ j : Fin m, {γ : Fin T → S |
          R.b (γ t) (proposed R ρ act md mu₁ γ t) j ≤ budget R ρ act md mu₁ γ t.val j} := by
      ext γ; simp [Pi.le_def]
    rw [heq]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply j).comp hb_prop) ((measurable_pi_apply j).comp hst2)
  have heq : (fun γ : Fin T → S => R.f (γ t) (played R ρ act md mu₁ γ t)) =
      fun γ => if R.b (γ t) (proposed R ρ act md mu₁ γ t) ≤ budget R ρ act md mu₁ γ t.val
        then R.f (γ t) (proposed R ρ act md mu₁ γ t) else R.f (γ t) 0 := by
    ext γ; unfold played; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite hset hf_prop (hf_zero.comp (measurable_pi_apply t))

private lemma tauA_le_T {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (mu₁ : Fin m → ℝ) (bbar : ℝ) {T : ℕ} (γ : Fin T → S) :
    tauA R ρ act md mu₁ bbar γ ≤ T := by
  unfold tauA
  split_ifs with hex
  · exact le_of_lt (Nat.find_spec hex).1
  · exact le_rfl

private lemma lt_tauA_iff {S : Type*} {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (mu₁ : Fin m → ℝ) (bbar : ℝ) {T : ℕ} (γ : Fin T → S) (k : ℕ) :
    k < tauA R ρ act md mu₁ bbar γ ↔
      k < T ∧ ∀ r ≤ k, ∀ j : Fin m, ¬ (ρ j * T ≤ consumed R ρ act md mu₁ γ r j + bbar) := by
  unfold tauA
  split_ifs with hex
  · constructor
    · intro hk
      refine ⟨lt_trans hk (Nat.find_spec hex).1, fun r hr j hge => ?_⟩
      have hrlt : r < Nat.find hex := lt_of_le_of_lt hr hk
      exact Nat.find_min hex hrlt ⟨lt_trans hrlt (Nat.find_spec hex).1, j, hge⟩
    · rintro ⟨_, hno⟩
      by_contra hnotlt
      have hle : Nat.find hex ≤ k := Nat.le_of_not_lt hnotlt
      obtain ⟨_, j, hge⟩ := Nat.find_spec hex
      exact hno (Nat.find hex) hle j hge
  · constructor
    · intro hk
      refine ⟨hk, fun r hr j hge => hex ⟨r, lt_of_le_of_lt hr hk, j, hge⟩⟩
    · exact fun h => h.1

private lemma measurableSet_lt_tauA {S : Type*} [MeasurableSpace S] {d m : ℕ}
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (mu₁ : Fin m → ℝ) (bbar : ℝ)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ))
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (hmd_meas : Measurable (Function.uncurry md))
    (T : ℕ) (k : ℕ) :
    MeasurableSet {γ : Fin T → S | k < tauA R ρ act md mu₁ bbar γ} := by
  have hcons_meas : ∀ r : ℕ, Measurable (fun γ : Fin T → S => consumed R ρ act md mu₁ γ r) := by
    intro r
    unfold consumed
    exact Finset.measurable_sum _ fun s _ =>
      measurable_b_played R ρ hmodel mu₁ act md hb_act hmd_meas T s
  have heq : {γ : Fin T → S | k < tauA R ρ act md mu₁ bbar γ} =
      {γ : Fin T → S | k < T} ∩
        ⋂ r ∈ Finset.Iic k, ⋂ j : Fin m,
          {γ : Fin T → S | ρ j * T ≤ consumed R ρ act md mu₁ γ r j + bbar}ᶜ := by
    ext γ; simp [lt_tauA_iff]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  refine Finset.measurableSet_biInter _ fun r _ => MeasurableSet.iInter fun j => ?_
  exact (measurableSet_le measurable_const
    (((measurable_pi_apply j).comp (hcons_meas r)).add measurable_const)).compl

theorem solution {S : Type*} [MeasurableSpace S] {d m : ℕ} (hm : 0 < m)
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (h : (Fin m → ℝ) → ℝ) (σ : ℝ) (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    (η : ℝ) (hη : 0 < η)
    (mu₁ : Fin m → ℝ) (hmu₁ : mu₁ ∈ orthant m)
    (hmu₁d : DifferentiableWithinAt ℝ h (orthant m) mu₁)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (hmd : IsMirrorStep h η md)
    (hf_act : Measurable (fun p : S × (Fin m → ℝ) => R.f p.1 (act p.1 p.2)))
    (hb_act : Measurable (fun p : S × (Fin m → ℝ) => R.b p.1 (act p.1 p.2)))
    (hf_zero : Measurable (fun s => R.f s 0))
    (hmd_meas : Measurable (Function.uncurry md))
    (T : ℕ) (hT : 1 ≤ T)
    (hOPT : Measurable (fun γ : Fin T → S => OPT R ρ γ)) :
    ∀ (P : Measure S) [IsProbabilityMeasure P],
      ∫ γ, (OPT R ρ γ - reward R ρ act md mu₁ γ) ∂(Measure.pi fun _ : Fin T => P) ≤
        C1 ρ fbar bbar + C2 ρ bbar σ * η * T + C3 h ρ fbar mu₁ / η := by
  intro P _
  let μP : Measure (Fin T → S) := Measure.pi (fun _ : Fin T => P)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hrho_le : ∀ j : Fin m, ρ j ≤ rhoMax ρ := fun j =>
    le_ciSup (Set.finite_range ρ).bddAbove j
  have hrhoMin_le : ∀ j : Fin m, rhoMin ρ ≤ ρ j := fun j =>
    ciInf_le (Set.finite_range ρ).bddBelow j
  have hrhoMin_pos : 0 < rhoMin ρ := by
    unfold rhoMin
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min ρ
    have heq : (⨅ j, ρ j) = ρ j₀ :=
      le_antisymm (ciInf_le (Set.finite_range ρ).bddBelow j₀) (le_ciInf hj₀)
    rw [heq]
    exact hmodel.rho_pos j₀
  have hrhoMax_pos : 0 < rhoMax ρ := lt_of_lt_of_le (hmodel.rho_pos ⟨0, hm⟩) (hrho_le ⟨0, hm⟩)
  have hG0 : 0 ≤ bbar + rhoMax ρ := by linarith [hA1.2.1]
  let Mμ : ℝ := l1norm mu₁ + (T : ℝ) * (2 * η * (bbar + rhoMax ρ) / σ)
  have hMμ0 : 0 ≤ Mμ := by
    have hl1 : 0 ≤ l1norm mu₁ := Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp [Mμ]; positivity
  have hdualIter_mem : ∀ γ : Fin T → S, ∀ k : ℕ, dualIter R ρ act md mu₁ γ k ∈ orthant m :=
    fun γ k => (dualIter_mem_and_diff R ρ h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d act md hmd T γ k).1
  have hdualIter_l1 : ∀ γ : Fin T → S, ∀ k ≤ T, l1norm (dualIter R ρ act md mu₁ γ k) ≤ Mμ := by
    intro γ k hk
    have hb := dualIter_l1_bound hm R ρ hmodel fbar bbar hA1 h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d
      act hact md hmd T γ k
    have hstep0 : 0 ≤ 2 * η * (bbar + rhoMax ρ) / σ := by positivity
    have hmul : (k : ℝ) * (2 * η * (bbar + rhoMax ρ) / σ) ≤
        (T : ℝ) * (2 * η * (bbar + rhoMax ρ) / σ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hstep0
    dsimp [Mμ]; linarith
  have hplayed_mem : ∀ γ : Fin T → S, ∀ t : Fin T, played R ρ act md mu₁ γ t ∈ R.X (γ t) := by
    intro γ t; unfold played; split_ifs
    · exact (hact (γ t) (dualIter R ρ act md mu₁ γ t.val) (hdualIter_mem γ t.val)).1
    · exact hmodel.zero_mem (γ t)
  have hmeas_dualIter : ∀ k : ℕ, Measurable (fun γ : Fin T → S => dualIter R ρ act md mu₁ γ k) :=
    fun k => measurable_fst.comp (measurable_runState R ρ hmodel mu₁ act md hb_act hmd_meas T k)
  have hmeas_set : ∀ t : Fin T,
      MeasurableSet {γ : Fin T → S | t.val < tauA R ρ act md mu₁ bbar γ} :=
    fun t => measurableSet_lt_tauA R ρ hmodel mu₁ bbar act md hb_act hmd_meas T t.val
  have htau_cast_eq : (fun γ : Fin T → S => (tauA R ρ act md mu₁ bbar γ : ℝ)) =
      fun γ => ∑ t : Fin T, if t.val < tauA R ρ act md mu₁ bbar γ then (1 : ℝ) else 0 := by
    ext γ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun t : Fin T =>
        t.val < tauA R ρ act md mu₁ bbar γ)).card = tauA R ρ act md mu₁ bbar γ := by
      have hleT := tauA_le_T R ρ act md mu₁ bbar γ
      have hbij : (Finset.univ.filter (fun t : Fin T =>
          t.val < tauA R ρ act md mu₁ bbar γ)).card =
          (Finset.range (tauA R ρ act md mu₁ bbar γ)).card := by
        refine Finset.card_bij (fun t _ => t.val)
          (fun t ht => Finset.mem_range.mpr (Finset.mem_filter.mp ht).2)
          (fun t₁ _ t₂ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hleT⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    exact_mod_cast hcard.symm
  have hmeas_tau : Measurable (fun γ : Fin T → S => (tauA R ρ act md mu₁ bbar γ : ℝ)) := by
    rw [htau_cast_eq]
    exact Finset.measurable_sum Finset.univ fun t _ =>
      Measurable.ite (hmeas_set t) measurable_const measurable_const
  have hdualAvg_eq : (fun γ : Fin T → S =>
      dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) =
      fun γ => ((tauA R ρ act md mu₁ bbar γ : ℝ))⁻¹ •
        ∑ t : Fin T, if t.val < tauA R ρ act md mu₁ bbar γ then
          dualIter R ρ act md mu₁ γ t.val else 0 := by
    ext γ
    unfold dualAvg
    set τ := tauA R ρ act md mu₁ bbar γ
    have hleT := tauA_le_T R ρ act md mu₁ bbar γ
    have hsum : ∑ k ∈ Finset.range τ, dualIter R ρ act md mu₁ γ k =
        ∑ t : Fin T with t.val < τ, dualIter R ρ act md mu₁ γ t.val := by
      refine Finset.sum_bij (fun k hk => ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hleT⟩)
        (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
        (fun k₁ _ k₂ _ h => by simpa [Fin.ext_iff] using h)
        (fun t ht => ⟨t.val, Finset.mem_range.mpr (Finset.mem_filter.mp ht).2, Fin.eta t t.isLt⟩)
        (fun _ _ => rfl)
    rw [hsum, Finset.sum_filter]
  have hmeas_dualAvg : Measurable (fun γ : Fin T → S =>
      dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) := by
    rw [hdualAvg_eq]
    exact hmeas_tau.inv.smul
      (Finset.measurable_sum Finset.univ fun t _ =>
        Measurable.ite (hmeas_set t) (hmeas_dualIter t.val) measurable_const)
  have hdualAvg_mem : ∀ γ : Fin T → S,
      dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ) ∈ orthant m := by
    intro γ j; unfold dualAvg
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ => hdualIter_mem γ k j)
  have hdualAvg_l1 : ∀ γ : Fin T → S,
      l1norm (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) ≤ Mμ := by
    intro γ
    set τ := tauA R ρ act md mu₁ bbar γ
    have hτle := tauA_le_T R ρ act md mu₁ bbar γ
    by_cases hτ0 : τ = 0
    · simp [dualAvg, hτ0, l1norm, hMμ0]
    · have hτpos : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hτ0
      unfold dualAvg l1norm
      calc
        ∑ j : Fin m, |((τ : ℝ)⁻¹ • ∑ k ∈ Finset.range τ, dualIter R ρ act md mu₁ γ k) j|
            = ∑ j : Fin m, (τ : ℝ)⁻¹ * |∑ k ∈ Finset.range τ, dualIter R ρ act md mu₁ γ k j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, abs_mul,
                abs_of_pos (inv_pos.mpr hτpos)]
        _ ≤ ∑ j : Fin m, (τ : ℝ)⁻¹ * ∑ k ∈ Finset.range τ, |dualIter R ρ act md mu₁ γ k j| := by
              refine Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (le_of_lt (inv_pos.mpr hτpos))
        _ = (τ : ℝ)⁻¹ * ∑ k ∈ Finset.range τ, l1norm (dualIter R ρ act md mu₁ γ k) := by
              rw [← Finset.mul_sum, Finset.sum_comm]; rfl
        _ ≤ (τ : ℝ)⁻¹ * ∑ _k ∈ Finset.range τ, Mμ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_)
                (le_of_lt (inv_pos.mpr hτpos))
              exact hdualIter_l1 γ k (le_trans (le_of_lt (Finset.mem_range.mp hk)) hτle)
        _ = Mμ := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                inv_mul_cancel_left₀ (ne_of_gt hτpos)]
  have hdualBar_bound : ∀ mu ∈ orthant m, l1norm mu ≤ Mμ →
      0 ≤ dualBar R ρ P mu ∧ dualBar R ρ P mu ≤ fbar + rhoMax ρ * Mμ := by
    intro mu hmu hl1; unfold dualBar
    have hint := integrable_fstar_fixed R ρ hmodel fbar bbar hA1 act hact hf_act hb_act P mu hmu
    have hlo : 0 ≤ ∫ s, fstar R s mu ∂P :=
      integral_nonneg fun s => (fstar_bounds R ρ hmodel fbar bbar hA1 act hact s mu hmu).1
    have hhi : ∫ s, fstar R s mu ∂P ≤ fbar := by
      calc
        ∫ s, fstar R s mu ∂P ≤ ∫ _s, fbar ∂P :=
          integral_mono hint (integrable_const _) fun s =>
            (fstar_bounds R ρ hmodel fbar bbar hA1 act hact s mu hmu).2
        _ = fbar := by rw [integral_const, probReal_univ, one_smul]
    have hdot0 : 0 ≤ ρ ⬝ᵥ mu :=
      Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hmodel.rho_pos j)) (hmu j)
    have hdot_le : ρ ⬝ᵥ mu ≤ rhoMax ρ * Mμ := by
      calc
        ρ ⬝ᵥ mu ≤ ∑ j : Fin m, rhoMax ρ * |mu j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_of_nonneg (hmu j)]
          exact mul_le_mul_of_nonneg_right (hrho_le j) (hmu j)
        _ = rhoMax ρ * l1norm mu := by rw [← Finset.mul_sum]; rfl
        _ ≤ rhoMax ρ * Mμ := mul_le_mul_of_nonneg_left hl1 (le_of_lt hrhoMax_pos)
    exact ⟨by linarith, by linarith⟩
  -- Integrability of all key quantities
  have hOPT_int : Integrable (fun γ : Fin T → S => OPT R ρ γ) μP := by
    refine Integrable.of_bound hOPT.aestronglyMeasurable ((T : ℝ) * fbar) ?_
    filter_upwards with γ
    have hb := OPT_bounds R ρ hmodel fbar bbar hA1 T γ
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2
  have hrew_term_int : ∀ t : Fin T,
      Integrable (fun γ : Fin T → S => R.f (γ t) (played R ρ act md mu₁ γ t)) μP := by
    intro t
    refine Integrable.of_bound
      (measurable_f_played R ρ hmodel mu₁ act md hf_act hb_act hf_zero hmd_meas T t).aestronglyMeasurable
      fbar ?_
    filter_upwards with γ
    have h0 := ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).1.1
    have hle := ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).1.2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
  have hrew_int : Integrable (fun γ : Fin T → S => reward R ρ act md mu₁ γ) μP := by
    unfold reward
    exact integrable_finsetSum Finset.univ fun t _ => hrew_term_int t
  have hstop_rew_int : Integrable (fun γ : Fin T → S =>
      ∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
        R.f (γ t) (played R ρ act md mu₁ γ t)) μP := by
    have heq : (fun γ : Fin T → S =>
        ∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          R.f (γ t) (played R ρ act md mu₁ γ t)) =
        fun γ => ∑ t : Fin T, if t.val < tauA R ρ act md mu₁ bbar γ then
          R.f (γ t) (played R ρ act md mu₁ γ t) else 0 := by
      ext γ; rw [Finset.sum_filter]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun t _ => ?_
    have hm_t : Measurable (fun γ : Fin T → S =>
        if t.val < tauA R ρ act md mu₁ bbar γ then
          R.f (γ t) (played R ρ act md mu₁ γ t) else 0) :=
      Measurable.ite (hmeas_set t)
        (measurable_f_played R ρ hmodel mu₁ act md hf_act hb_act hf_zero hmd_meas T t)
        measurable_const
    refine Integrable.of_bound hm_t.aestronglyMeasurable fbar ?_
    filter_upwards with γ
    split_ifs
    · have h0 := ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).1.1
      have hle := ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).1.2
      rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hle
    · simp [hA1.1]
  have htauD_int : Integrable (fun γ : Fin T → S =>
      (tauA R ρ act md mu₁ bbar γ : ℝ) *
        dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ))) μP := by
    have hcont := continuousOn_dualBar R ρ hmodel fbar bbar hA1 act hact hf_act hb_act P
    have hm_d : Measurable (fun γ : Fin T → S =>
        dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ))) :=
      measurable_comp_continuousOn hcont hmeas_dualAvg hdualAvg_mem
    refine Integrable.of_bound (hmeas_tau.mul hm_d).aestronglyMeasurable
      ((T : ℝ) * (fbar + rhoMax ρ * Mμ)) ?_
    filter_upwards with γ
    have hb := hdualBar_bound _ (hdualAvg_mem γ) (hdualAvg_l1 γ)
    have hτle : (tauA R ρ act md mu₁ bbar γ : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (tauA_le_T R ρ act md mu₁ bbar γ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hb.1)]
    exact mul_le_mul hτle hb.2 hb.1 (Nat.cast_nonneg _)
  have hrem_int : Integrable (fun γ : Fin T → S =>
      ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar) μP := by
    refine Integrable.of_bound ((measurable_const.sub hmeas_tau).mul measurable_const).aestronglyMeasurable
      ((T : ℝ) * fbar) ?_
    filter_upwards with γ
    have hτle : (tauA R ρ act md mu₁ bbar γ : ℝ) ≤ (T : ℝ) :=
      Nat.cast_le.mpr (tauA_le_T R ρ act md mu₁ bbar γ)
    have h0 : 0 ≤ ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar :=
      mul_nonneg (by linarith) hA1.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hτ0 : (0 : ℝ) ≤ (tauA R ρ act md mu₁ bbar γ : ℝ) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (by linarith) hA1.1
  have hsumW_int : Integrable (fun γ : Fin T → S =>
      ∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
        wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) μP := by
    have heq : (fun γ : Fin T → S =>
        ∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) =
        fun γ => ∑ t : Fin T, if t.val < tauA R ρ act md mu₁ bbar γ then
          wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t) else 0 := by
      ext γ; rw [Finset.sum_filter]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun t _ => ?_
    have hm_w : Measurable (fun γ : Fin T → S =>
        wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) := by
      unfold wFn dotProduct
      exact Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_pi_apply j).comp (hmeas_dualIter t.val)).mul
          (measurable_const.sub ((measurable_pi_apply j).comp
            (measurable_b_played R ρ hmodel mu₁ act md hb_act hmd_meas T t)))
    refine Integrable.of_bound (Measurable.ite (hmeas_set t) hm_w measurable_const).aestronglyMeasurable
      ((bbar + rhoMax ρ) * Mμ) ?_
    filter_upwards with γ
    split_ifs
    · rw [Real.norm_eq_abs]
      unfold wFn
      calc
        |dualIter R ρ act md mu₁ γ t.val ⬝ᵥ (ρ - R.b (γ t) (played R ρ act md mu₁ γ t))|
            ≤ ∑ j : Fin m, |dualIter R ρ act md mu₁ γ t.val j *
                (ρ j - R.b (γ t) (played R ρ act md mu₁ γ t) j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, |dualIter R ρ act md mu₁ γ t.val j| * (bbar + rhoMax ρ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb0 : 0 ≤ R.b (γ t) (played R ρ act md mu₁ γ t) j :=
              ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).2.1 j
            have hble : R.b (γ t) (played R ρ act md mu₁ γ t) j ≤ bbar :=
              ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).2.2 j
            have hρ0 : 0 < ρ j := hmodel.rho_pos j
            have hρle : ρ j ≤ rhoMax ρ := hrho_le j
            rw [abs_le]; constructor <;> linarith
        _ = (bbar + rhoMax ρ) * l1norm (dualIter R ρ act md mu₁ γ t.val) := by
            rw [← Finset.sum_mul, mul_comm]; rfl
        _ ≤ (bbar + rhoMax ρ) * Mμ :=
            mul_le_mul_of_nonneg_left (hdualIter_l1 γ t.val (le_of_lt t.isLt)) hG0
    · rw [norm_zero]; exact mul_nonneg hG0 hMμ0
  -- Step 1: Lower bound E[reward] via eq_10
  have heq10 := DualMirrorAlloc.eq_10 hm R ρ hmodel fbar bbar hA1 h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d
    act hact md hmd hf_act hb_act hf_zero hmd_meas T hT P
  have hstop_le_rew :
      ∫ γ, (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
        R.f (γ t) (played R ρ act md mu₁ γ t)) ∂μP ≤
      ∫ γ, reward R ρ act md mu₁ γ ∂μP := by
    refine integral_mono hstop_rew_int hrew_int fun γ => ?_
    unfold reward
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
      ((hA1.2.2 (γ t)).2 _ (hplayed_mem γ t)).1.1
  have hrew_lb :
      (∫ γ, (tauA R ρ act md mu₁ bbar γ : ℝ) *
        dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) ∂μP) -
      (∫ γ, (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
        wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) ∂μP) ≤
      ∫ γ, reward R ρ act md mu₁ γ ∂μP := by
    have h1 : (∫ γ, (tauA R ρ act md mu₁ bbar γ : ℝ) *
          dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) ∂μP) -
        (∫ γ, (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) ∂μP) ≤
        ∫ γ, (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          R.f (γ t) (played R ρ act md mu₁ γ t)) ∂μP := by
      unfold wFn
      linarith [heq10.1, heq10.2]
    exact le_trans h1 hstop_le_rew
  -- Step 2: Upper bound E[OPT] via eq_12 applied pointwise and integrated
  have hfstar_meas : ∀ mu ∈ orthant m, Measurable (fun s => fstar R s mu) :=
    fun mu hmu => measurable_fstar_fixed R act hact hf_act hb_act mu hmu
  have hOPT_ub_pt : ∀ γ : Fin T → S,
      ∫ γ', OPT R ρ γ' ∂μP ≤
        (tauA R ρ act md mu₁ bbar γ : ℝ) *
          dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) +
        ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar := by
    intro γ
    have h12 := DualMirrorAlloc.eq_12 hm R ρ hmodel fbar bbar hA1 T hT hOPT hfstar_meas P
      (tauA R ρ act md mu₁ bbar γ : ℝ) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (tauA_le_T R ρ act md mu₁ bbar γ))
      (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) (hdualAvg_mem γ)
    linarith [h12.1, h12.2]
  have hOPT_ub :
      ∫ γ, OPT R ρ γ ∂μP ≤
        (∫ γ, (tauA R ρ act md mu₁ bbar γ : ℝ) *
          dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) ∂μP) +
        (∫ γ, ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar ∂μP) := by
    rw [← integral_add htauD_int hrem_int]
    calc
      ∫ γ, OPT R ρ γ ∂μP
          = ∫ _γ, (∫ γ', OPT R ρ γ' ∂μP) ∂μP := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ γ, ((tauA R ρ act md mu₁ bbar γ : ℝ) *
            dualBar R ρ P (dualAvg R ρ act md mu₁ γ (tauA R ρ act md mu₁ bbar γ)) +
            ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar) ∂μP :=
          integral_mono (integrable_const _) (htauD_int.add hrem_int) hOPT_ub_pt
  -- Step 3: Pathwise bound using eq_11 and pivot_bound
  have hpathwise : ∀ γ : Fin T → S,
      ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar +
        (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
          wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) ≤
      C1 ρ fbar bbar + C2 ρ bbar σ * η * T + C3 h ρ fbar mu₁ / η := by
    intro γ
    set τ := tauA R ρ act md mu₁ bbar γ
    have hC1_nonneg : 0 ≤ C1 ρ fbar bbar := by
      unfold C1
      exact div_nonneg (mul_nonneg hA1.1 hA1.2.1) (le_of_lt hrhoMin_pos)
    have herr_eq : ∀ mu : Fin m → ℝ,
        errTerm h ρ bbar σ η mu₁ T mu =
          C2 ρ bbar σ * η * T + bregman (orthant m) h mu mu₁ / η := by
      intro mu; unfold errTerm C2; ring
    by_cases hτlt : τ < T
    · obtain ⟨j, _, hpiv⟩ := DualMirrorAlloc.pivot_bound R ρ hmodel fbar bbar hA1 act md mu₁ T γ hτlt
      set muStar : Fin m → ℝ := Pi.single j (fbar / ρ j)
      have hmuStar_mem : muStar ∈ orthant m := by
        intro k
        by_cases hkj : k = j
        · subst hkj; simp [muStar]; exact div_nonneg hA1.1 (le_of_lt (hmodel.rho_pos k))
        · simp [muStar, hkj]
      have h11 := DualMirrorAlloc.eq_11 hm R ρ hmodel fbar bbar hA1 h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d
        act hact md hmd T γ muStar hmuStar_mem
      have h11_le : ∑ t : Fin T with t.val < τ,
            (wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t) -
              wFn R ρ act md mu₁ γ t muStar) ≤
          errTerm h ρ bbar σ η mu₁ T muStar :=
        le_trans h11.1 h11.2
      rw [Finset.sum_sub_distrib, herr_eq muStar] at h11_le
      have hc1 : fbar / ρ j * bbar ≤ C1 ρ fbar bbar := by
        unfold C1
        have heq : fbar / ρ j * bbar = fbar * bbar / ρ j := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (mul_nonneg hA1.1 hA1.2.1) hrhoMin_pos (hrhoMin_le j)
      have hc3 : bregman (orthant m) h muStar mu₁ / η ≤ C3 h ρ fbar mu₁ / η := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hη)
        unfold C3
        have hle_sup : bregman (orthant m) h muStar mu₁ ≤
            ⨆ k, bregman (orthant m) h (Pi.single k (fbar / ρ k)) mu₁ :=
          le_ciSup (Set.finite_range (fun k =>
            bregman (orthant m) h (Pi.single k (fbar / ρ k)) mu₁)).bddAbove j
        exact le_trans hle_sup (le_max_right _ _)
      linarith
    · have hτeq : τ = T := le_antisymm (tauA_le_T R ρ act md mu₁ bbar γ) (Nat.le_of_not_lt hτlt)
      have h0mem : (0 : Fin m → ℝ) ∈ orthant m := fun _ => le_rfl
      have h11 := DualMirrorAlloc.eq_11 hm R ρ hmodel fbar bbar hA1 h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d
        act hact md hmd T γ 0 h0mem
      have h11_le : ∑ t : Fin T with t.val < τ,
            (wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t) -
              wFn R ρ act md mu₁ γ t 0) ≤
          errTerm h ρ bbar σ η mu₁ T 0 :=
        le_trans h11.1 h11.2
      have hw0 : ∀ t : Fin T, wFn R ρ act md mu₁ γ t 0 = 0 := fun t => by simp [wFn]
      simp_rw [hw0, sub_zero] at h11_le
      rw [herr_eq 0] at h11_le
      have hc3 : bregman (orthant m) h 0 mu₁ / η ≤ C3 h ρ fbar mu₁ / η :=
        div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hη)
      have hrem0 : ((T : ℝ) - (τ : ℝ)) * fbar = 0 := by rw [hτeq]; ring
      linarith
  -- Step 4: Combine everything
  rw [integral_sub hOPT_int hrew_int]
  calc
    ∫ γ, OPT R ρ γ ∂μP - ∫ γ, reward R ρ act md mu₁ γ ∂μP
        ≤ (∫ γ, ((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar ∂μP) +
          (∫ γ, (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
            wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t)) ∂μP) := by
          linarith [hOPT_ub, hrew_lb]
    _ = ∫ γ, (((T : ℝ) - (tauA R ρ act md mu₁ bbar γ : ℝ)) * fbar +
          (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
            wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t))) ∂μP :=
          (integral_add hrem_int hsumW_int).symm
    _ ≤ ∫ _γ, (C1 ρ fbar bbar + C2 ρ bbar σ * η * T + C3 h ρ fbar mu₁ / η) ∂μP :=
          integral_mono (hrem_int.add hsumW_int) (integrable_const _) hpathwise
    _ = C1 ρ fbar bbar + C2 ρ bbar σ * η * T + C3 h ρ fbar mu₁ / η := by
          rw [integral_const, probReal_univ, one_smul]
