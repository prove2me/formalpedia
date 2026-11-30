-- Prove2me | Definitions.hex_dd.hex_95.Def_FourBlockIP350_MN_PD
-- name    : FourBlockIP350_MN_PD
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:00.412964+00:00
-- url     : https://prove2.me/theorems/dd9512bf-a1d0-48be-bc7a-af95a391a4a6
-- title:
--   Truncation and recession decomposition for 4-block programs
-- statement:
--   Proximity and truncation for 4-block programs: the reduction from arbitrary bounds to finite bounds in the proof of Theorem 1.1 (Section 5 of the paper).
--
--   Every feasible point $w$ of a 4-block program with infinite bounds can be written as $w=z+\sum_i g_i$, where $z$ is feasible for the truncated program with bounds $\pm\Gamma$ and the $g_i$ are elements of the recession cone with nonnegative objective, or else the program is unbounded. The proof uses the Steinitz lemma to bound the size of conformal decompositions. This reduces the general main theorem to the finite-bounds case and to one call on the recession instance.
-- source:
--   Jansen, Ohnesorge, Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming, proof of Theorem 1.1 (pp. 15-16)

import Mathlib
import Definitions.hex_96.hex_e8.Def_FourBlockIP350_MN_Spec
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz
namespace FourBlockIP350.NF.Gen
open FourBlockIP350.Main Matrix
open scoped BigOperators
theorem conf1_iff (a b : ℤ) :
    (0 ≤ a * b ∧ |a| ≤ |b|) ↔ ((0 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb] at h2; exact Or.inl ⟨ha, h2⟩
    · rcases eq_or_lt_of_le ha with h | h
      · right; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rcases eq_or_lt_of_le ha with h | h
      · left; omega
      · have : b = 0 := by nlinarith
        subst this; simp at h2; omega
    · rw [abs_of_nonpos ha, abs_of_nonpos hb] at h2; exact Or.inr ⟨by linarith, ha⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨mul_nonneg h1 (by linarith), by
        rw [abs_of_nonneg h1, abs_of_nonneg (by linarith : (0:ℤ) ≤ b)]; exact h2⟩
    · exact ⟨mul_nonneg_of_nonpos_of_nonpos h2 (by linarith), by
        rw [abs_of_nonpos h2, abs_of_nonpos (by linarith : b ≤ 0)]; linarith⟩
theorem conf_iff' {τ : Type} (y x : τ → ℤ) :
    Conformal y x ↔ ∀ j, (0 ≤ y j ∧ y j ≤ x j) ∨ (x j ≤ y j ∧ y j ≤ 0) := by
  unfold FourBlockIP350.Main.Conformal; simp only [conf1_iff]
theorem conf_trans {τ : Type} {g y x : τ → ℤ} (h1 : Conformal g y) (h2 : Conformal y x) :
    Conformal g x := by
  rw [conf_iff'] at *
  intro j; have := h1 j; have := h2 j; omega
theorem conf_sub {τ : Type} {y x : τ → ℤ} (h : Conformal y x) : Conformal (x - y) x := by
  rw [conf_iff'] at *
  intro j; have := h j; simp only [Pi.sub_apply]; omega
theorem conf_refl {τ : Type} (x : τ → ℤ) : Conformal x x := by
  rw [conf_iff']; intro j; omega
def IsMin {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (g : τ → ℤ) : Prop :=
  ∀ h : τ → ℤ, h ≠ 0 → A *ᵥ h = 0 → Conformal h g → h = g
theorem natAbs_sum_pos {τ : Type} [Fintype τ] (z : τ → ℤ) (hz : z ≠ 0) :
    0 < ∑ j, (z j).natAbs := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  have : 0 < (z j).natAbs := Int.natAbs_pos.mpr hj
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => (z j).natAbs)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ j))
theorem decomp_min {ρ τ : Type} [Fintype τ] (A : Matrix ρ τ ℤ) (x : τ → ℤ) (hx : A *ᵥ x = 0) :
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ Conformal g x ∧ g ≠ 0 ∧ IsMin A g) ∧ gs.sum = x := by
  classical
  induction hn : (∑ j, (x j).natAbs) using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hx0 : x = 0
  · exact ⟨[], by simp, by simp [hx0]⟩
  by_cases hsplit : ∃ y, A *ᵥ y = 0 ∧ Conformal y x ∧ y ≠ 0 ∧ y ≠ x
  · obtain ⟨y, hy, hc, hy0, hyx⟩ := hsplit
    have hc' := (conf_iff' y x).mp hc
    have hsplitN : ∀ j, (x j).natAbs = (y j).natAbs + ((x - y) j).natAbs := by
      intro j; have := hc' j; simp only [Pi.sub_apply]; omega
    have hsum : n = ∑ j, (y j).natAbs + ∑ j, ((x - y) j).natAbs := by
      rw [← hn, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun j _ => hsplitN j)
    have hxy0 : x - y ≠ 0 := by
      intro h; apply hyx; funext j; have := congrFun h j; simp at this; omega
    obtain ⟨g1, hg1, hs1⟩ := ih _ (by have := natAbs_sum_pos _ hxy0; omega) y hy rfl
    obtain ⟨g2, hg2, hs2⟩ := ih _ (by have := natAbs_sum_pos _ hy0; omega) (x - y)
      (by rw [Matrix.mulVec_sub, hx, hy, sub_zero]) rfl
    refine ⟨g1 ++ g2, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · obtain ⟨a1, a2, a3, a4⟩ := hg1 g h; exact ⟨a1, conf_trans a2 hc, a3, a4⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hg2 g h; exact ⟨a1, conf_trans a2 (conf_sub hc), a3, a4⟩
    · rw [List.sum_append, hs1, hs2]; abel
  · push Not at hsplit
    refine ⟨[x], ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg; subst hg
    exact ⟨hx, conf_refl _, hx0, fun h h0 hA hc => hsplit h hA hc h0⟩
theorem zero_subsum {ρ : Type} [Fintype ρ] (T L : ℕ) (vZ : Fin T → ρ → ℤ)
    (hb : ∀ t r, |vZ t r| ≤ (L : ℤ)) (hs : ∀ r, ∑ t, vZ t r = 0)
    (hlt : (2 * Fintype.card ρ * L + 1) ^ Fintype.card ρ < T) :
    ∃ W : Finset (Fin T), (∃ t ∈ W, True) ∧ (∃ t, t ∉ W) ∧ ∀ r, ∑ t ∈ W, vZ t r = 0 := by
  classical
  set m := Fintype.card ρ
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hs r]; simp
  have hvnorm : ∀ k, ‖v k‖ ≤ (L : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hb k r
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * L := by
    rcases Nat.eq_zero_or_pos L with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < L := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (L : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * L : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * L := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * L := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * L : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * L + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑L + 1 - -(↑m * ↑L) : ℤ) = ((2 * m * L + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * L + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  refine ⟨W.map σ.toEmbedding, ⟨σ b, ?_, trivial⟩, ⟨σ ⟨0, hT0⟩, ?_⟩, fun r => ?_⟩
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]; simp [W, hab]
  · simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  · rw [Finset.sum_map]; exact hWsum r
theorem subsum_conf {τ : Type} {T : ℕ} (P : Fin T → τ → ℤ) (x : τ → ℤ)
    (hc : ∀ t, Conformal (P t) x) (hs : ∑ t, P t = x) (W : Finset (Fin T)) :
    Conformal (∑ t ∈ W, P t) x ∧
    (∀ t ∈ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ 0) ∧
    (∀ t ∉ W, P t ≠ 0 → ∑ t ∈ W, P t ≠ x) := by
  classical
  have hsj : ∀ j, ∑ t, P t j = x j := fun j => by rw [← hs, Finset.sum_apply]
  have key : ∀ j, (0 ≤ x j ∧ ∀ t, 0 ≤ P t j) ∨ (x j ≤ 0 ∧ ∀ t, P t j ≤ 0) := by
    intro j
    rcases le_total 0 (x j) with h | h
    · left; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
    · right; refine ⟨h, fun t => ?_⟩; have := (conf_iff' _ _).mp (hc t) j; omega
  have hsub : ∀ j, ∑ t ∈ W, P t j = ∑ t, P t j - ∑ t ∈ Finset.univ \ W, P t j := by
    intro j; rw [← Finset.sum_sdiff (Finset.subset_univ W)]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [conf_iff']; intro j
    rw [Finset.sum_apply]
    rcases key j with ⟨h0, hp⟩ | ⟨h0, hp⟩
    · left
      refine ⟨Finset.sum_nonneg (fun t _ => hp t), ?_⟩
      rw [hsub j, hsj j]
      have : 0 ≤ ∑ t ∈ Finset.univ \ W, P t j := Finset.sum_nonneg (fun t _ => hp t)
      linarith
    · right
      refine ⟨?_, Finset.sum_nonpos (fun t _ => hp t)⟩
      rw [hsub j, hsj j]
      have : ∑ t ∈ Finset.univ \ W, P t j ≤ 0 := Finset.sum_nonpos (fun t _ => hp t)
      linarith
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = 0 := by rw [← Finset.sum_apply, h0]; rfl
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) ht
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr ht) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
  · intro t ht hne h0
    obtain ⟨j, hj⟩ : ∃ j, P t j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have h0j : ∑ t ∈ W, P t j = x j := by rw [← Finset.sum_apply, h0]
    have htc : t ∈ Finset.univ \ W := by simp [ht]
    rw [hsub j, hsj j] at h0j
    rcases key j with ⟨-, hp⟩ | ⟨-, hp⟩
    · have := Finset.single_le_sum (f := fun t => P t j) (fun t _ => hp t) htc
      have := hp t; omega
    · have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => -P t j)
        (Finset.singleton_subset_iff.mpr htc) (fun t _ _ => by have := hp t; omega)
      simp only [Finset.sum_singleton, Finset.sum_neg_distrib] at this
      have := hp t; omega
section MB
variable {ρ τ : Type} [Fintype ρ] [Fintype τ] [DecidableEq τ]
theorem minimal_bound (A : Matrix ρ τ ℤ) (Δ : ℕ) (hA : ∀ i j, |A i j| ≤ (Δ : ℤ))
    (x : τ → ℤ) (hx : A *ᵥ x = 0)
    (hmin : ∀ y, A *ᵥ y = 0 → Conformal y x → y ≠ 0 → y = x) :
    ∑ j, (x j).natAbs ≤ (2 * Fintype.card ρ * Δ + 1) ^ Fintype.card ρ := by
  classical
  by_contra hlt
  push Not at hlt
  set T := ∑ j, (x j).natAbs with hT
  set S := Σ j : τ, Fin (x j).natAbs
  have hS : Fintype.card S = T := by simp [S, Fintype.card_sigma, hT]
  set e : Fin T ≃ S := (Fintype.equivFinOfCardEq hS).symm
  set sg : τ → ℤ := fun j => Int.sign (x j)
  set vZ : Fin T → ρ → ℤ := fun k r => A r (e k).1 * sg (e k).1
  set v : Fin T → (ρ → ℝ) := fun k r => (vZ k r : ℝ)
  have hvZsum : ∀ r, ∑ k, vZ k r = 0 := by
    intro r
    have h1 : ∑ k, vZ k r = ∑ s : S, A r s.1 * sg s.1 := by
      exact Equiv.sum_comp e (fun s : S => A r s.1 * sg s.1)
    rw [h1]
    have h2 : ∑ s : S, A r s.1 * sg s.1 = ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j :=
      Fintype.sum_sigma (fun s : S => A r s.1 * sg s.1)
    rw [h2]
    have h3 : ∑ j : τ, ∑ _f : Fin (x j).natAbs, A r j * sg j = (A *ᵥ x) r := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro j _
      have := Int.sign_mul_natAbs (x j)
      simp only [sg]; linear_combination (A r j) * this
    rw [h3, hx]; rfl
  have hvsum : ∑ k, v k = 0 := by
    funext r; simp only [Finset.sum_apply, v, Pi.zero_apply]
    rw [← Int.cast_sum, hvZsum r]; simp
  have hvZb : ∀ k r, |vZ k r| ≤ (Δ : ℤ) := by
    intro k r
    simp only [vZ, sg, abs_mul]
    have : |Int.sign (x (e k).1)| ≤ 1 := by
      rcases Int.sign_trichotomy (x (e k).1) with h | h | h <;> rw [h] <;> simp
    have h0 := hA r (e k).1
    calc |A r (e k).1| * |Int.sign (x (e k).1)| ≤ Δ * 1 := by
          apply mul_le_mul h0 this (abs_nonneg _) (by positivity)
      _ = Δ := by ring
  have hvnorm : ∀ k, ‖v k‖ ≤ (Δ : ℝ) := by
    intro k
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r; simp only [v, Real.norm_eq_abs]
    rw [← Int.cast_abs]; exact_mod_cast hvZb k r
  set m := Fintype.card ρ
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin T), ∀ k : ℕ, 1 ≤ k → k ≤ T →
      ‖∑ j ∈ Finset.univ.filter (fun j : Fin T => (j : ℕ) < k), v (σ j)‖ ≤ (m : ℝ) * Δ := by
    rcases Nat.eq_zero_or_pos Δ with hΔ | hΔ
    · refine ⟨1, fun k _ _ => ?_⟩
      have hv0 : ∀ j, v j = 0 := by
        intro j; have := hvnorm j; rw [hΔ] at this; simpa using this
      simp [hv0]; positivity
    · have hdim : Module.finrank ℝ (ρ → ℝ) = m := Module.finrank_fintype_fun_eq_card ℝ
      have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
      obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hdim (fun k => (Δ : ℝ)⁻¹ • v k)
        (by rw [← Finset.smul_sum, hvsum, smul_zero])
        (by
          intro k; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr]
          rw [inv_mul_le_iff₀ hΔr, mul_one]; exact hvnorm k)
      refine ⟨σ, fun k h1 h2 => ?_⟩
      have := hσ k h1 h2
      rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hΔr,
        inv_mul_le_iff₀ hΔr] at this
      linarith
  set p : Fin T → ρ → ℤ := fun k r =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), vZ (σ i) r
  have hpb : ∀ k r, |p k r| ≤ ((m * Δ : ℕ) : ℤ) := by
    intro k r
    have h := hσ (k.val + 1) (by omega) (by omega)
    have hf : Finset.univ.filter (fun j : Fin T => (j : ℕ) < k.val + 1) =
        Finset.univ.filter (fun i : Fin T => i ≤ k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hf] at h
    set F : ρ → ℝ := ∑ j ∈ Finset.univ.filter (fun i : Fin T => i ≤ k), v (σ j) with hF
    have h2 : ‖F r‖ ≤ (m : ℝ) * Δ := (norm_le_pi_norm F r).trans h
    rw [hF] at h2
    rw [Finset.sum_apply, Real.norm_eq_abs] at h2
    simp only [v] at h2
    rw [← Int.cast_sum, ← Int.cast_abs] at h2
    apply (Int.cast_le (R := ℝ)).mp
    calc _ ≤ (m : ℝ) * Δ := h2
      _ = _ := by push_cast; ring
  set Bd : ℤ := ((m * Δ : ℕ) : ℤ)
  set box : Finset (ρ → ℤ) := Fintype.piFinset (fun _ : ρ => Finset.Icc (-Bd) Bd)
  have hbox : box.card = (2 * m * Δ + 1) ^ m := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    congr 1
    simp only [Bd]; push_cast
    have : (↑m * ↑Δ + 1 - -(↑m * ↑Δ) : ℤ) = ((2 * m * Δ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hcard : box.card < (Finset.univ : Finset (Fin T)).card := by
    rw [hbox, Finset.card_univ, Fintype.card_fin]; exact hlt
  have hmaps : Set.MapsTo p (Finset.univ : Finset (Fin T)) box := by
    intro k _
    simp only [box, Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
      Finset.coe_Icc, Set.mem_Icc, forall_const]
    intro r; have := hpb k r; rw [abs_le] at this; exact this
  obtain ⟨k1, -, k2, -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hT0 : 0 < T := by
    have : 0 < (2 * m * Δ + 1) ^ m := by positivity
    omega
  obtain ⟨a, b, hab, hpab⟩ : ∃ a b : Fin T, a < b ∧ p a = p b := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k1, k2, h, heq⟩
    · exact ⟨k2, k1, h, heq.symm⟩
  set W := Finset.univ.filter (fun i : Fin T => a < i ∧ i ≤ b)
  have hWsum : ∀ r, ∑ i ∈ W, vZ (σ i) r = 0 := by
    intro r
    have hu : Finset.univ.filter (fun i : Fin T => i ≤ b) =
        Finset.univ.filter (fun i : Fin T => i ≤ a) ∪ W := by
      ext i; simp only [W, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def]; have := Fin.lt_def.mp hab; omega
    have hd : Disjoint (Finset.univ.filter (fun i : Fin T => i ≤ a)) W := by
      rw [Finset.disjoint_left]; intro i hi hi'
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def] at hi hi'
      omega
    have h1 : p b r = p a r + ∑ i ∈ W, vZ (σ i) r := by
      simp only [p]; rw [hu, Finset.sum_union hd]
    rw [hpab] at h1; linarith
  set φ : Fin T → τ := fun i => (e (σ i)).1
  set cnt : τ → ℕ := fun j => (W.filter (fun i => φ i = j)).card
  have hfull : ∀ j, (Finset.univ.filter (fun i : Fin T => φ i = j)).card = (x j).natAbs := by
    intro j
    rw [← Fintype.card_subtype]
    have e1 : {i : Fin T // φ i = j} ≃ {s : S // s.1 = j} :=
      Equiv.subtypeEquiv ((σ.trans e)) (fun i => by simp [φ])
    rw [Fintype.card_congr (e1.trans (Equiv.sigmaSubtype j)), Fintype.card_fin]
  have hcnt_le : ∀ j, cnt j ≤ (x j).natAbs := by
    intro j; rw [← hfull j]
    apply Finset.card_le_card; intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  set y : τ → ℤ := fun j => sg j * (cnt j : ℤ)
  have hyker : A *ᵥ y = 0 := by
    funext r
    simp only [mulVec, dotProduct, y, Pi.zero_apply]
    rw [← hWsum r, ← Finset.sum_fiberwise W φ (fun i => vZ (σ i) r)]
    apply Finset.sum_congr rfl; intro j _
    have : ∀ i ∈ W.filter (fun i => φ i = j), vZ (σ i) r = A r j * sg j := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp only [vZ]; rw [← hi.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; simp only [cnt]; ring
  have hyconf : Conformal y x := by
    rw [conf_iff']; intro j
    have hc := hcnt_le j
    simp only [y, sg]
    rcases Int.sign_trichotomy (x j) with h | h | h <;> rw [h]
    · have : 0 < x j := Int.sign_eq_one_iff_pos.mp h
      left; constructor <;> omega
    · have : x j = 0 := Int.sign_eq_zero_iff_zero.mp h
      simp [this]
    · have : x j < 0 := Int.sign_eq_neg_one_iff_neg.mp h
      right; constructor <;> omega
  have hy0 : y ≠ 0 := by
    intro h0
    have hbW : b ∈ W := by simp [W, hab]
    have hpos : 1 ≤ cnt (φ b) := by
      apply Finset.card_pos.mpr; exact ⟨b, by simp [hbW]⟩
    have hx0 : x (φ b) ≠ 0 := by have := hcnt_le (φ b); omega
    have := congrFun h0 (φ b)
    simp only [y, sg, Pi.zero_apply] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hx0 (Int.sign_eq_zero_iff_zero.mp h)
    · omega
  have hyx : y ≠ x := by
    intro hyx
    set z : Fin T := ⟨0, hT0⟩
    have hzW : z ∉ W := by
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, z]; omega
    have hlt2 : cnt (φ z) < (x (φ z)).natAbs := by
      rw [← hfull (φ z)]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨z, by simp, by simp [hzW]⟩
      · intro i; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have := congrFun hyx (φ z)
    simp only [y, sg] at this
    have h2 := Int.sign_mul_natAbs (x (φ z))
    rcases Int.sign_trichotomy (x (φ z)) with h | h | h <;> rw [h] at this h2 <;> omega
  exact hyx (hmin y hyker hyconf hy0)
end MB
end FourBlockIP350.NF.Gen
namespace FourBlockIP350.MN.D
open FourBlockIP350.Main FourBlockIP350.NF FourBlockIP350.NF.Gen FourBlockIP350.MN Matrix
open scoped BigOperators
variable {k n : ℕ}
theorem sum_flatMap_id (L : List (List ℤ)) : sumAbs (L.flatMap id) = (L.map sumAbs).sum := by
  induction L with
  | nil => simp [sumAbs]
  | cons a L ih =>
    simp only [List.flatMap_cons, id, List.map_cons, List.sum_cons]
    rw [← ih]; simp [sumAbs, List.map_append, List.sum_append]
theorem sum_finRange_map {m : ℕ} (g : Fin m → ℤ) : ((List.finRange m).map g).sum = ∑ i, g i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
theorem sum_flatMap'' {α : Type} (L : List α) (f : α → List ℤ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]
theorem sum_blockOrder (f : BlockCol k n → ℤ) : ((blockOrder k n).map f).sum = ∑ j, f j := by
  unfold blockOrder
  rw [List.map_append, List.sum_append, List.map_flatMap, sum_flatMap'']
  simp only [List.map_map, Function.comp_def]
  rw [sum_finRange_map, sum_finRange_map]
  simp only [sum_finRange_map]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
theorem sumAbs_blockOrder (f : BlockCol k n → ℤ) : sumAbs ((blockOrder k n).map f) = ∑ j, |f j| := by
  unfold sumAbs; rw [List.map_map]; exact sum_blockOrder _
theorem sumAbs_nonneg (a : List ℤ) : 0 ≤ sumAbs a := by
  unfold sumAbs
  exact List.sum_nonneg (fun y hy => by obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z)
theorem sumAbsN_cast (a : List ℤ) : ((sumAbsN a : ℕ) : ℤ) = sumAbs a := by
  unfold sumAbsN; exact Int.toNat_of_nonneg (sumAbs_nonneg a)
theorem powFold_eq (b m : ℕ) : powFold b m = b ^ m := by
  unfold powFold
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.foldl_append, ih]; simp [pow_succ]
theorem length_blockOrder : (blockOrder k n).length = k + n * k := by
  simp [blockOrder, List.length_flatMap, List.sum_replicate]
def w0f : Option ℤ → Option ℤ → ℤ → ℤ
  | some _, some _, zj => zj
  | some l, none, _ => l
  | none, some u, _ => u
  | none, none, _ => 0
def InB (lo up : Option ℤ) (zj : ℤ) : Prop :=
  (∀ a, lo = some a → a ≤ zj) ∧ (∀ a, up = some a → zj ≤ a)
theorem w0f_bound (lo up : Option ℤ) (zj : ℤ) (h : InB lo up zj) :
    |w0f lo up zj| ≤ |(epOf lo).2| + |(epOf up).2| := by
  obtain ⟨h1, h2⟩ := h
  rcases lo with _ | l <;> rcases up with _ | u <;> simp only [w0f, epOf]
  · simp
  · simp
  · simp
  · have := h1 l rfl; have := h2 u rfl
    rw [abs_le]; constructor <;> cases abs_cases l <;> cases abs_cases u <;> omega
theorem coord_trunc (lo up : Option ℤ) (zj s Γ : ℤ) (h : InB lo up zj)
    (hc : (0 ≤ s ∧ s ≤ zj - w0f lo up zj) ∨ (zj - w0f lo up zj ≤ s ∧ s ≤ 0)) (hs : |s| ≤ Γ) :
    tLoL Γ (epOf lo) (epOf up) ≤ w0f lo up zj + s ∧ w0f lo up zj + s ≤ tHiL Γ (epOf lo) (epOf up) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at hs
  rcases lo with _ | l <;> rcases up with _ | u <;> simp only [w0f, epOf, tLoL, tHiL] at hc ⊢ <;>
    (try have := h1 _ rfl) <;> (try have := h2 _ rfl) <;> simp <;> omega
theorem coord_rec (lo up : Option ℤ) (zj s Γ : ℤ) (h : InB lo up zj)
    (hc : (0 ≤ s ∧ s ≤ zj - w0f lo up zj) ∨ (zj - w0f lo up zj ≤ s ∧ s ≤ 0)) (hs : |s| ≤ Γ) :
    (if (epOf lo).1 then 0 else -Γ) ≤ s ∧ s ≤ (if (epOf up).1 then 0 else Γ) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at hs
  rcases lo with _ | l <;> rcases up with _ | u <;> simp only [w0f, epOf] at hc ⊢ <;>
    (try have := h1 _ rfl) <;> (try have := h2 _ rfl) <;> simp <;> omega
theorem list_sum_apply {α β : Type} [AddCommMonoid β] (l : List (α → β)) (j : α) :
    l.sum j = (l.map (fun f => f j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]
theorem split_one {V : Type} (gs : List (Option V → ℤ))
    (h01 : ∀ g ∈ gs, g none = 0 ∨ g none = 1) (hs : (gs.map (fun g => g none)).sum = 1) :
    ∃ p ∈ gs, p none = 1 ∧ ∃ rest : List (Option V → ℤ),
      (∀ g ∈ rest, g ∈ gs ∧ g none = 0) ∧ gs.sum = p + rest.sum := by
  induction gs with
  | nil => simp at hs
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons] at hs
    rcases h01 h (by simp) with h0 | h1
    · rw [h0, zero_add] at hs
      obtain ⟨p, hp, hp1, rest, hr, hsum⟩ := ih (fun g hg => h01 g (by simp [hg])) hs
      refine ⟨p, by simp [hp], hp1, h :: rest, ?_, ?_⟩
      · intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact ⟨by simp, h0⟩
        · exact ⟨by simp [(hr g hg).1], (hr g hg).2⟩
      · rw [List.sum_cons, hsum, List.sum_cons]; abel
    · rw [h1] at hs
      have hz : ∀ g ∈ t, g none = 0 := by
        have hnn : ∀ g ∈ t, 0 ≤ g none := fun g hg => by
          rcases h01 g (by simp [hg]) with e | e <;> omega
        have hsum0 : (t.map (fun g => g none)).sum = 0 := by omega
        intro g hg
        have hle := List.single_le_sum (fun x hx => by
          obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx; exact hnn g' hg') _ (List.mem_map.2 ⟨g, hg, rfl⟩)
        have := hnn g hg
        omega
      exact ⟨h, by simp, h1, t, fun g hg => ⟨by simp [hg], hz g hg⟩, by simp⟩
theorem trunc_repr' {k n : ℕ} (I : FourBlock k n) (z : BlockCol k n → ℤ)
    (hz : Feasible I.program z) :
    ∃ zb : BlockCol k n → ℤ, Feasible (truncI I (gamL (data4 I))).program zb ∧
      ∃ gs : List (BlockCol k n → ℤ),
        (∀ g ∈ gs, Feasible (recI I (gamL (data4 I))).program g) ∧ z = zb + gs.sum := by
  classical
  set H := I.program.matrix with hH
  set w0 : BlockCol k n → ℤ := fun j => w0f (I.lower j) (I.upper j) (z j) with hw0
  have hInB : ∀ j, InB (I.lower j) (I.upper j) (z j) :=
    fun j => ⟨fun a ha => hz.2.1 j a ha, fun a ha => hz.2.2 j a ha⟩
  set A : Matrix (BlockRow k n) (Option (BlockCol k n)) ℤ := fun r o => match o with
    | some j => H r j
    | none => -(I.b r - ∑ j, H r j * w0 j) with hA
  set x : Option (BlockCol k n) → ℤ := fun o => match o with
    | some j => z j - w0 j
    | none => 1 with hx
  have hHz : ∀ r, ∑ j, H r j * z j = I.b r := fun r => by
    have := congrFun hz.1 r; simpa [Matrix.mulVec, dotProduct, hH, FourBlock.program] using this
  have hAg : ∀ (g : Option (BlockCol k n) → ℤ) r,
      (A *ᵥ g) r = ∑ j, H r j * g (some j) - (I.b r - ∑ j, H r j * w0 j) * g none := by
    intro g r
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, hA]; ring
  have hAx : A *ᵥ x = 0 := by
    funext r
    rw [hAg]; simp only [hx, Pi.zero_apply, mul_one, mul_sub, Finset.sum_sub_distrib, hHz r]; ring
  set Hs : ℤ := ∑ r, ∑ j, |H r j| with hHs
  set Bs : ℤ := ∑ r, |I.b r| with hBs
  set Ls : ℤ := (∑ j, |(epOf (I.lower j)).2|) + ∑ j, |(epOf (I.upper j)).2| with hLs
  have hHs0 : 0 ≤ Hs := Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg (fun r _ => abs_nonneg _)
  have hLs0 : 0 ≤ Ls := add_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _))
    (Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have hrow : ∀ r, ∑ j, |H r j| ≤ Hs := fun r =>
    Finset.single_le_sum (f := fun r => ∑ j, |H r j|)
      (fun r _ => Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Finset.mem_univ r)
  have hent : ∀ r j, |H r j| ≤ Hs := fun r j =>
    le_trans (Finset.single_le_sum (f := fun j => |H r j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)) (hrow r)
  have hw0b : ∀ j, |w0 j| ≤ Ls := fun j => by
    refine le_trans (w0f_bound _ _ _ (hInB j)) (add_le_add ?_ ?_)
    · exact Finset.single_le_sum (f := fun j => |(epOf (I.lower j)).2|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    · exact Finset.single_le_sum (f := fun j => |(epOf (I.upper j)).2|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
  set βZ : ℤ := 1 + Hs + Bs + (Hs + 1) * Ls with hβZ
  have hAbound : ∀ r o, |A r o| ≤ βZ := by
    intro r o
    rcases o with _ | j
    · simp only [hA, abs_neg]
      have h1 : |∑ j, H r j * w0 j| ≤ Hs * Ls := by
        calc |∑ j, H r j * w0 j| ≤ ∑ j, |H r j * w0 j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |H r j| * Ls := Finset.sum_le_sum (fun j _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw0b j) (abs_nonneg _))
          _ = (∑ j, |H r j|) * Ls := by rw [Finset.sum_mul]
          _ ≤ Hs * Ls := mul_le_mul_of_nonneg_right (hrow r) hLs0
      have h2 : |I.b r| ≤ Bs := Finset.single_le_sum (f := fun r => |I.b r|)
        (fun r _ => abs_nonneg _) (Finset.mem_univ r)
      calc |I.b r - ∑ j, H r j * w0 j| ≤ |I.b r| + |∑ j, H r j * w0 j| := abs_sub _ _
        _ ≤ βZ := by nlinarith
    · simp only [hA]; have := hent r j; nlinarith
  have hβeq : βZ = ((1 + sumAbsN ((data4 I).rows.flatMap id) + sumAbsN (data4 I).b +
      (sumAbsN ((data4 I).rows.flatMap id) + 1) *
        (sumAbsN ((data4 I).lo.map Prod.snd) + sumAbsN ((data4 I).hi.map Prod.snd)) : ℕ) : ℤ) := by
    push_cast [sumAbsN_cast]
    have e1 : sumAbs ((data4 I).rows.flatMap id) = Hs := by
      rw [sum_flatMap_id]
      simp only [data4, Data4.rows, List.map_map, Function.comp_def]
      rw [sum_blockOrder]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [sumAbs_blockOrder]
    have e2 : sumAbs (data4 I).b = Bs := by
      simp only [data4, Data4.b]; rw [sumAbs_blockOrder]
    have e3 : sumAbs ((data4 I).lo.map Prod.snd) = ∑ j, |(epOf (I.lower j)).2| := by
      simp only [data4, Data4.lo, List.map_map, Function.comp_def]; rw [sumAbs_blockOrder]
    have e4 : sumAbs ((data4 I).hi.map Prod.snd) = ∑ j, |(epOf (I.upper j)).2| := by
      simp only [data4, Data4.hi, List.map_map, Function.comp_def]; rw [sumAbs_blockOrder]
    rw [e1, e2, e3, e4]
  set βN : ℕ := 1 + sumAbsN ((data4 I).rows.flatMap id) + sumAbsN (data4 I).b +
      (sumAbsN ((data4 I).rows.flatMap id) + 1) *
        (sumAbsN ((data4 I).lo.map Prod.snd) + sumAbsN ((data4 I).hi.map Prod.snd)) with hβN
  have hAN : ∀ r o, |A r o| ≤ (βN : ℤ) := fun r o => hβeq ▸ hAbound r o
  have hb : (data4 I).b.length = k + n * k := by simp [data4, Data4.b, length_blockOrder]
  have hc : (data4 I).c.length = k + n * k := by simp [data4, Data4.c, length_blockOrder]
  have hΓ : gamL (data4 I) = (2 * ((k + n * k) + (k + n * k) + 1) * βN + 1) ^
      ((k + n * k) + (k + n * k) + 1) := by
    unfold gamL
    simp only [powFold_eq, hb, hc]
    rfl
  have hcard : Fintype.card (BlockRow k n) ≤ (k + n * k) + (k + n * k) + 1 := by
    simp [Fintype.card_prod, Fintype.card_option]; nlinarith
  have hmono : (2 * Fintype.card (BlockRow k n) * βN + 1) ^ Fintype.card (BlockRow k n) ≤
      gamL (data4 I) := by
    rw [hΓ]
    calc (2 * Fintype.card (BlockRow k n) * βN + 1) ^ Fintype.card (BlockRow k n)
        ≤ (2 * ((k + n * k) + (k + n * k) + 1) * βN + 1) ^ Fintype.card (BlockRow k n) := by
          apply Nat.pow_le_pow_left; gcongr
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hcard
  set Γ : ℤ := ((gamL (data4 I) : ℕ) : ℤ) with hΓdef
  obtain ⟨gs, hgs, hsum⟩ := decomp_min A x hAx
  have hpiece : ∀ g ∈ gs, ∀ o, |g o| ≤ Γ := by
    intro g hg o
    obtain ⟨h1, h2, h3, h4⟩ := hgs g hg
    have hb := minimal_bound A βN hAN g h1 (fun y hy hc hy0 => h4 y hy0 hy hc)
    have : (g o).natAbs ≤ gamL (data4 I) :=
      le_trans (le_trans (Finset.single_le_sum (f := fun o => (g o).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) hb) hmono
    rw [hΓdef, ← Int.natCast_natAbs]; exact_mod_cast this
  have hconf : ∀ g ∈ gs, ∀ o, (0 ≤ g o ∧ g o ≤ x o) ∨ (x o ≤ g o ∧ g o ≤ 0) :=
    fun g hg => (conf_iff' g x).1 (hgs g hg).2.1
  have h01 : ∀ g ∈ gs, g none = 0 ∨ g none = 1 := by
    intro g hg; have := hconf g hg none; simp only [hx] at this; omega
  have hs1 : (gs.map (fun g => g none)).sum = 1 := by
    rw [← list_sum_apply, hsum]
  obtain ⟨p, hp, hp1, rest, hrest, hgsum⟩ := split_one gs h01 hs1
  refine ⟨w0 + fun j => p (some j), ⟨?_, ?_, ?_⟩, rest.map (fun g j => g (some j)), ?_, ?_⟩
  · 
    funext r
    have h0 := congrFun (hgs p hp).1 r
    rw [hAg, hp1] at h0
    simp only [Pi.zero_apply, mul_one] at h0
    show (Matrix.mulVec H (w0 + fun j => p (some j))) r = I.b r
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith
  · intro j a ha
    have hc := hconf p hp (some j)
    simp only [hx] at hc
    have := (coord_trunc (I.lower j) (I.upper j) (z j) (p (some j)) Γ (hInB j) hc
      (hpiece p hp (some j))).1
    simp only [truncI, FourBlock.program] at ha
    rw [← Option.some.inj ha]; simpa [hw0] using this
  · intro j a ha
    have hc := hconf p hp (some j)
    simp only [hx] at hc
    have := (coord_trunc (I.lower j) (I.upper j) (z j) (p (some j)) Γ (hInB j) hc
      (hpiece p hp (some j))).2
    simp only [truncI, FourBlock.program] at ha
    rw [← Option.some.inj ha]; simpa [hw0] using this
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
    obtain ⟨hgm, hg0⟩ := hrest g hg
    refine ⟨?_, ?_, ?_⟩
    · funext r
      have h0 := congrFun (hgs g hgm).1 r
      rw [hAg, hg0] at h0
      simp only [Pi.zero_apply, mul_zero, sub_zero] at h0
      show (Matrix.mulVec H (fun j => g (some j))) r = (0 : BlockRow k n → ℤ) r
      simpa [Matrix.mulVec, dotProduct] using h0
    · intro j a ha
      have hc := hconf g hgm (some j)
      simp only [hx] at hc
      have := (coord_rec (I.lower j) (I.upper j) (z j) (g (some j)) Γ (hInB j) hc
        (hpiece g hgm (some j))).1
      simp only [recI, FourBlock.program] at ha
      rw [← Option.some.inj ha]; exact this
    · intro j a ha
      have hc := hconf g hgm (some j)
      simp only [hx] at hc
      have := (coord_rec (I.lower j) (I.upper j) (z j) (g (some j)) Γ (hInB j) hc
        (hpiece g hgm (some j))).2
      simp only [recI, FourBlock.program] at ha
      rw [← Option.some.inj ha]; exact this
  · funext j
    have e := congrFun hgsum (some j)
    rw [hsum] at e
    simp only [hx, Pi.add_apply] at e
    simp only [Pi.add_apply, list_sum_apply, List.map_map, Function.comp_def]
    rw [list_sum_apply] at e
    linarith
end FourBlockIP350.MN.D


