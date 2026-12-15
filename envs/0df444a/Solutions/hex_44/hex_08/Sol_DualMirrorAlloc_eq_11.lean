-- Prove2me | solution 1 for DualMirrorAlloc.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:38:43.871174+00:00
-- url     : https://prove2.me/submissions/c441358f-9de6-4d11-9dad-56c935e7a0dc

import Mathlib
import Definitions.hex_a2.hex_74.Def_DualMirrorAlloc_Bregman
import Definitions.hex_fb.hex_79.Def_DualMirrorAlloc_Model
import Theorems.hex_d5.hex_de.Thm_DualMirrorAlloc_step1_no_violation
import Theorems.hex_37.hex_8b.Thm_DualMirrorAlloc_proposition_5

open DualMirrorAlloc Filter Topology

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

theorem solution {S : Type*} {d m : ℕ} (hm : 0 < m)
    (R : Requests S d m) (ρ : Fin m → ℝ) (hmodel : IsModel R ρ)
    (fbar bbar : ℝ) (hA1 : Assumption1 R fbar bbar)
    (h : (Fin m → ℝ) → ℝ) (σ : ℝ) (hσ : 0 < σ) (hA2 : Assumption2 h σ)
    (η : ℝ) (hη : 0 < η)
    (mu₁ : Fin m → ℝ) (hmu₁ : mu₁ ∈ orthant m)
    (hmu₁d : DifferentiableWithinAt ℝ h (orthant m) mu₁)
    (act : S → (Fin m → ℝ) → (Fin d → ℝ)) (hact : IsArgmaxSelection R act)
    (md : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (hmd : IsMirrorStep h η md)
    (T : ℕ) (γ : Fin T → S) (mu : Fin m → ℝ) (hmu : mu ∈ orthant m) :
    (∑ t : Fin T with t.val < tauA R ρ act md mu₁ bbar γ,
        (wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t) - wFn R ρ act md mu₁ γ t mu)) ≤
        errTerm h ρ bbar σ η mu₁ (tauA R ρ act md mu₁ bbar γ) mu ∧
      errTerm h ρ bbar σ η mu₁ (tauA R ρ act md mu₁ bbar γ) mu ≤
        errTerm h ρ bbar σ η mu₁ T mu := by
  set τ := tauA R ρ act md mu₁ bbar γ
  have hτ_le_T : τ ≤ T := by
    dsimp [τ, tauA]
    split_ifs with hex
    · exact le_of_lt (Nat.find_spec hex).1
    · exact le_rfl
  refine ⟨?_, ?_⟩
  · have hiter := dualIter_mem_and_diff R ρ h σ hσ hA2 η hη mu₁ hmu₁ hmu₁d act md hmd T γ
    let muSeq : ℕ → Fin m → ℝ := fun k => dualIter R ρ act md mu₁ γ (k - 1)
    let gSeq : ℕ → Fin m → ℝ := fun k =>
      if hk : k - 1 < T then
        ρ - R.b (γ ⟨k - 1, hk⟩) (proposed R ρ act md mu₁ γ ⟨k - 1, hk⟩)
      else 0
    let wSeq : ℕ → (Fin m → ℝ) → ℝ := fun k ν => ν ⬝ᵥ gSeq k
    have hD : Convex ℝ (orthant m) := convex_Ici (0 : Fin m → ℝ)
    have hw : ∀ k, ConvexOn ℝ (orthant m) (wSeq k) := by
      intro k
      refine ⟨hD, fun x _ y _ a b _ _ _ => ?_⟩
      dsimp [wSeq]
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hmuD : ∀ k, muSeq k ∈ orthant m := fun k => (hiter (k - 1)).1
    have hg : ∀ k, ∀ ν ∈ orthant m, wSeq k (muSeq k) + gSeq k ⬝ᵥ (ν - muSeq k) ≤ wSeq k ν := by
      intro k ν _
      dsimp [wSeq]
      rw [dotProduct_comm (gSeq k) (ν - muSeq k), sub_dotProduct]
      linarith
    have hrho_le : ∀ j : Fin m, ρ j ≤ rhoMax ρ := fun j =>
      le_ciSup (Set.finite_range ρ).bddAbove j
    have hG_nonneg : 0 ≤ bbar + rhoMax ρ := by
      have h0 : 0 < ρ ⟨0, hm⟩ := hmodel.rho_pos ⟨0, hm⟩
      linarith [hA1.2.1, hrho_le ⟨0, hm⟩]
    have hG : ∀ k, ∀ j, |gSeq k j| ≤ bbar + rhoMax ρ := by
      intro k j
      dsimp [gSeq]
      split_ifs with hk
      · have hprop_mem : proposed R ρ act md mu₁ γ ⟨k - 1, hk⟩ ∈ R.X (γ ⟨k - 1, hk⟩) :=
          (hact (γ ⟨k - 1, hk⟩) (dualIter R ρ act md mu₁ γ (k - 1)) (hiter (k - 1)).1).1
        have hb0 : 0 ≤ R.b (γ ⟨k - 1, hk⟩) (proposed R ρ act md mu₁ γ ⟨k - 1, hk⟩) j :=
          ((hA1.2.2 (γ ⟨k - 1, hk⟩)).2 _ hprop_mem).2.1 j
        have hb_le : R.b (γ ⟨k - 1, hk⟩) (proposed R ρ act md mu₁ γ ⟨k - 1, hk⟩) j ≤ bbar :=
          ((hA1.2.2 (γ ⟨k - 1, hk⟩)).2 _ hprop_mem).2.2 j
        have hρ0 : 0 < ρ j := hmodel.rho_pos j
        have hρ_le : ρ j ≤ rhoMax ρ := hrho_le j
        simp only [Pi.sub_apply]
        rw [abs_le]
        constructor <;> linarith
      · simpa using hG_nonneg
    have hdiff : ∀ k ∈ Finset.Icc 1 (τ + 1), DifferentiableWithinAt ℝ h (orthant m) (muSeq k) :=
      fun k _ => (hiter (k - 1)).2
    have hstep : ∀ k ∈ Finset.Icc 1 τ, ∀ ν ∈ orthant m,
        gSeq k ⬝ᵥ muSeq (k + 1) + bregman (orthant m) h (muSeq (k + 1)) (muSeq k) / η ≤
          gSeq k ⬝ᵥ ν + bregman (orthant m) h ν (muSeq k) / η := by
      intro k hk ν hν
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkτ : k ≤ τ := (Finset.mem_Icc.mp hk).2
      have hklt : k - 1 < T := by omega
      have hsucc : (k - 1) + 1 = k := by omega
      have hmu_next : muSeq (k + 1) = md (gSeq k) (muSeq k) := by
        have h1 : muSeq (k + 1) = dualIter R ρ act md mu₁ γ ((k - 1) + 1) := by
          dsimp [muSeq]
          congr 1; omega
        rw [h1]
        simp [dualIter, runState, hklt, gSeq, proposed, muSeq]
      rw [hmu_next]
      exact (hmd (gSeq k) (muSeq k) (hiter (k - 1)).1 (hiter (k - 1)).2).2 ν hν
    have hprop5 := DualMirrorAlloc.proposition_5 (orthant m) hD h σ hσ hA2.2 η hη
      (bbar + rhoMax ρ) wSeq hw muSeq gSeq hmuD hg hG τ hdiff hstep mu hmu
    have hmu1_eq : muSeq 1 = mu₁ := by
      simp [muSeq, dualIter, runState]
    rw [hmu1_eq] at hprop5
    have hsum_eq :
        ∑ t : Fin T with t.val < τ,
            (wFn R ρ act md mu₁ γ t (dualIter R ρ act md mu₁ γ t) - wFn R ρ act md mu₁ γ t mu) =
          ∑ k ∈ Finset.Icc 1 τ, (wSeq k (muSeq k) - wSeq k mu) := by
      refine Finset.sum_bij (fun t _ => t.val + 1)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          simp only [Finset.mem_Icc]
          omega)
        (fun t₁ _ t₂ _ h => Fin.ext (by omega))
        (fun k hk => by
          simp only [Finset.mem_Icc] at hk
          refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun t ht => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          have hnoviol := DualMirrorAlloc.step1_no_violation hm R ρ hmodel fbar bbar hA1 h σ hσ
            hA2 η hη mu₁ hmu₁ hmu₁d act hact md hmd T γ t ht
          have hplayed : played R ρ act md mu₁ γ t = proposed R ρ act md mu₁ γ t := hnoviol.2
          have ht_eq : (⟨t.val, t.isLt⟩ : Fin T) = t := Fin.eta t t.isLt
          simp only [wFn, wSeq, muSeq, gSeq, Nat.add_sub_cancel, t.isLt, dite_true, ht_eq,
            hplayed])
    rw [hsum_eq]
    have herr_eq : (bbar + rhoMax ρ) ^ 2 * η / (2 * σ) * (τ : ℝ) +
        bregman (orthant m) h mu mu₁ / η = errTerm h ρ bbar σ η mu₁ (τ : ℝ) mu := by
      unfold errTerm
      ring
    linarith
  · unfold errTerm
    have hcoeff : 0 ≤ (bbar + rhoMax ρ) ^ 2 * η / (2 * σ) := by
      have hnum : 0 ≤ (bbar + rhoMax ρ) ^ 2 * η := mul_nonneg (sq_nonneg _) (le_of_lt hη)
      exact div_nonneg hnum (by linarith)
    have hτR : (τ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hτ_le_T
    have hmul : (bbar + rhoMax ρ) ^ 2 * η * (τ : ℝ) / (2 * σ) ≤
        (bbar + rhoMax ρ) ^ 2 * η * (T : ℝ) / (2 * σ) := by
      have h1 := mul_le_mul_of_nonneg_left hτR hcoeff
      linarith [show (bbar + rhoMax ρ) ^ 2 * η / (2 * σ) * (τ : ℝ) =
          (bbar + rhoMax ρ) ^ 2 * η * (τ : ℝ) / (2 * σ) by ring,
        show (bbar + rhoMax ρ) ^ 2 * η / (2 * σ) * (T : ℝ) =
          (bbar + rhoMax ρ) ^ 2 * η * (T : ℝ) / (2 * σ) by ring]
    linarith
