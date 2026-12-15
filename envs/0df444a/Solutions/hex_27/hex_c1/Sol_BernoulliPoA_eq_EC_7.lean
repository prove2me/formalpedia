-- Prove2me | solution 1 for BernoulliPoA.eq_EC_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:35:35.483954+00:00
-- url     : https://prove2.me/submissions/4718ff1d-583c-4b63-b59f-5f7ba5605f1a

import Mathlib
import Definitions.hex_7f.hex_a6.Def_BernoulliPoA_IsCostClass
import Definitions.hex_fe.hex_c8.Def_BernoulliPoA_gammaPr
import Definitions.hex_88.hex_df.Def_BernoulliPoA_triples
import Definitions.hex_2f.hex_08.Def_BernoulliPoA_PsiF
import Definitions.hex_8d.hex_43.Def_BernoulliPoA_Psi
open scoped ENNReal
open scoped NNReal
open BernoulliPoA

section Core
variable {ι : Type*} [DecidableEq ι]

noncomputable def TT (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) : ℝ :=
  ∑ J ∈ A.powerset, (∏ j ∈ A, if j ∈ J then p j else 1 - p j) * f ((J ∩ U).card)

noncomputable def BB (q : ℝ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g j

lemma TT_insert (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) (a : ι) (ha : a ∉ A) :
    TT p U (insert a A) f = (1 - p a) * TT p U A f +
      p a * TT p U A (fun m => f (m + if a ∈ U then 1 else 0)) := by
  unfold TT
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro J hJ
    have hJA := Finset.mem_powerset.mp hJ
    have haJ : a ∉ J := fun h => ha (hJA h)
    rw [Finset.prod_insert ha, if_neg haJ]; ring
  · apply Finset.sum_congr rfl
    intro J hJ
    have hJA := Finset.mem_powerset.mp hJ
    have haJ : a ∉ J := fun h => ha (hJA h)
    rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a J)]
    have h1 : ∏ j ∈ A, (if j ∈ insert a J then p j else 1 - p j) =
        ∏ j ∈ A, (if j ∈ J then p j else 1 - p j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have : j ≠ a := fun h => ha (h ▸ hj)
      simp [this]
    have h2 : ((insert a J) ∩ U).card = (J ∩ U).card + if a ∈ U then 1 else 0 := by
      by_cases haU : a ∈ U
      · rw [Finset.insert_inter_of_mem haU, if_pos haU, Finset.card_insert_of_notMem]
        intro h; exact haJ (Finset.mem_inter.mp h).1
      · rw [Finset.insert_inter_of_notMem haU, if_neg haU, add_zero]
    rw [h1, h2]; ring

lemma TT_empty (p : ι → ℝ) (U : Finset ι) (f : ℕ → ℝ) : TT p U ∅ f = f 0 := by
  simp [TT]

lemma TT_mono (p : ι → ℝ) (U A : Finset ι) (f g : ℕ → ℝ) (hp : ∀ j ∈ A, 0 ≤ p j ∧ p j ≤ 1)
    (h : ∀ m, f m ≤ g m) : TT p U A f ≤ TT p U A g := by
  unfold TT
  apply Finset.sum_le_sum
  intro J _
  apply mul_le_mul_of_nonneg_left (h _)
  apply Finset.prod_nonneg
  intro j hj
  have := hp j hj
  split_ifs <;> linarith

lemma TT_lin (p : ι → ℝ) (U A : Finset ι) (f g : ℕ → ℝ) (a b : ℝ) :
    TT p U A (fun m => a * f m + b * g m) = a * TT p U A f + b * TT p U A g := by
  unfold TT
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _; ring

lemma TT_smul (p : ι → ℝ) (U A : Finset ι) (f : ℕ → ℝ) (a : ℝ) :
    TT p U A (fun m => a * f m) = a * TT p U A f := by
  unfold TT
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J _; ring

lemma TT_const (p : ι → ℝ) (U A : Finset ι) (c : ℝ) : TT p U A (fun _ => c) = c := by
  induction A using Finset.induction_on with
  | empty => simp [TT_empty]
  | insert a A ha ih => rw [TT_insert p U A _ a ha, ih]; ring

lemma TT_congr (p : ι → ℝ) (U U' A : Finset ι) (f : ℕ → ℝ) (h : ∀ j ∈ A, (j ∈ U ↔ j ∈ U')) :
    TT p U A f = TT p U' A f := by
  unfold TT
  apply Finset.sum_congr rfl
  intro J hJ
  have hJA := Finset.mem_powerset.mp hJ
  have : J ∩ U = J ∩ U' := by
    ext j
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h j (hJA h1)).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (h j (hJA h1)).mpr h2⟩
  rw [this]

lemma BB_zero (q : ℝ) (g : ℕ → ℝ) : BB q g 0 = g 0 := by simp [BB]

lemma BB_succ (q : ℝ) (g : ℕ → ℝ) (m : ℕ) :
    BB q g (m+1) = (1 - q) * BB q g m + q * BB q (fun j => g (j+1)) m := by
  unfold BB
  have h1 : ∀ j ∈ Finset.range (m+1),
      ((m+1).choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m + 1 - (j+1)) * g (j+1) =
        q * ((m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g (j+1)) +
          (m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - j) * g (j+1) := by
    intro j _
    rw [Nat.choose_succ_succ, show m + 1 - (j+1) = m - j by omega]
    push_cast; ring
  have h2 : ∑ j ∈ Finset.range (m+1), (m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - j) * g (j+1) =
      ∑ j ∈ Finset.range m, (1 - q) *
        ((m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - (j+1)) * g (j+1)) := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have : m - j = (m - (j+1)) + 1 := by omega
    rw [this, pow_succ]; ring
  have h3 : (1 - q) * ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j) * g j =
      (∑ j ∈ Finset.range m, (1 - q) *
        ((m.choose (j+1) : ℝ) * q ^ (j+1) * (1 - q) ^ (m - (j+1)) * g (j+1))) + (1 - q) ^ (m+1) * g 0 := by
    rw [Finset.sum_range_succ' _ m, mul_add, Finset.mul_sum]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
    rw [pow_succ]; ring
  rw [Finset.sum_range_succ' _ (m+1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, h2, h3,
    Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul]
  ring

lemma BB_mono (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (g h : ℕ → ℝ) (hgh : ∀ j, g j ≤ h j) (m : ℕ) :
    BB q g m ≤ BB q h m := by
  unfold BB
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left (hgh j)
  have : 0 ≤ 1 - q := by linarith [hq.2]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg this _)

lemma BB_step_mono (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (g : ℕ → ℝ) (hg : ∀ j, g j ≤ g (j+1)) (m : ℕ) :
    BB q g m ≤ BB q g (m+1) := by
  rw [BB_succ]
  have := BB_mono q hq g (fun j => g (j+1)) hg m
  nlinarith [hq.1, hq.2]

lemma TT_thin (r : ι → ℝ) (q : ℝ) (U A : Finset ι) :
    ∀ g : ℕ → ℝ, TT (fun j => r j * q) U A g = TT r U A (BB q g) := by
  induction A using Finset.induction_on with
  | empty => intro g; simp [TT_empty, BB_zero]
  | insert a A ha ih =>
    intro g
    rw [TT_insert _ U A _ a ha, TT_insert _ U A _ a ha, ih, ih]
    by_cases haU : a ∈ U
    · simp only [if_pos haU]
      have : (fun m => BB q g (m+1)) = fun m => (1 - q) * BB q g m + q * BB q (fun j => g (j+1)) m := by
        funext m; exact BB_succ q g m
      rw [this, TT_lin]; ring
    · simp only [if_neg haU, add_zero]; ring

end Core

lemma EC1_binomExp_nonneg (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → 0 ≤ c k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : ℕ) : 0 ≤ binomExp c q m := by
  unfold binomExp
  apply mul_nonneg hq0
  apply Finset.sum_nonneg
  intro j _
  have : 0 ≤ 1 - q := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg this _))
    (hc _ (by omega))

lemma EC1_binomExp_zero (c : ℕ → ℝ) (hc : ∀ k, 1 ≤ k → c k = 0) (q : ℝ) (m : ℕ) :
    binomExp c q m = 0 := by
  unfold binomExp
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  rw [hc _ (by omega), mul_zero]

lemma EC1_key (q : ℝ) (hq : 0 < q) (t : (ℕ → ℝ) × ℕ × ℕ) (hk : 1 ≤ t.2.1) (hck : 0 < t.1 t.2.1)
    (ω : ℝ) (hω : 0 < ω) (γ : ℝ) :
    beta q t ω ≤ γ ↔ (1 / q) * t.2.1 * binomExp t.1 q (1 + t.2.2) ≤
      (γ / ω) * t.2.1 * t.1 t.2.1 + (1 - 1 / ω) * t.2.2 * binomExp t.1 q t.2.2 := by
  have hk' : (0:ℝ) < t.2.1 := by exact_mod_cast hk
  have e : beta q t ω - γ = (ω / (t.2.1 * t.1 t.2.1)) *
      ((1 / q) * t.2.1 * binomExp t.1 q (1 + t.2.2) -
        ((γ / ω) * t.2.1 * t.1 t.2.1 + (1 - 1 / ω) * t.2.2 * binomExp t.1 q t.2.2)) := by
    unfold beta
    field_simp
    ring
  have hpos : 0 < ω / (t.2.1 * t.1 t.2.1) := div_pos hω (mul_pos hk' hck)
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have := mul_pos hpos (sub_pos.mpr hc)
    linarith
  · intro h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)
    linarith

theorem EC1_main {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ((∃ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) ∧ ∃ k, 1 ≤ k ∧ c k = 0) →
      prophetSmoothParams C q = ∅ ∧ gammaPr C q = ⊤) ∧
    ((∀ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) → ∀ k, 1 ≤ k → 0 < c k) →
      gammaPr C q = ⨅ ω ∈ Set.Ici (1 : ℝ), Psi C q ω) := by
  constructor
  · rintro ⟨c, hc, ⟨j, hj1, hj⟩, ⟨k, hk1, hck⟩⟩
    have hempty : prophetSmoothParams C q = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h := hx.2.2.2 c hc k
      have hnn := EC1_binomExp_nonneg c (hC c hc).1 q hq0.le hq1
      have hk' : (0:ℝ) < k := by exact_mod_cast hk1
      have hall : ∀ m, binomExp c q m = 0 := by
        intro m
        induction m with
        | zero => simp [binomExp]
        | succ m ih =>
          have h1 := h m
          rw [hck, ih] at h1
          simp only [mul_zero, add_zero] at h1
          have h2 : 0 < 1 / q * (k:ℝ) := by positivity
          have h3 := hnn (1 + m)
          rw [add_comm m 1]
          nlinarith
      have hz := hall j
      unfold binomExp at hz
      have hsum : ∑ i ∈ Finset.range j, ((j - 1).choose i : ℝ) * q ^ i * (1 - q) ^ (j - 1 - i) * c (1 + i) = 0 := by
        rcases mul_eq_zero.mp hz with h0 | h0
        · exact absurd h0 hq0.ne'
        · exact h0
      have h1q : 0 ≤ 1 - q := by linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)) (pow_nonneg h1q _))
          ((hC c hc).1 _ (by omega)))).mp hsum (j - 1) (Finset.mem_range.mpr (by omega))
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one] at hterm
      rw [show 1 + (j - 1) = j by omega] at hterm
      rcases mul_eq_zero.mp hterm with h0 | h0
      · exact absurd h0 (pow_ne_zero _ hq0.ne')
      · exact hj h0
    refine ⟨hempty, ?_⟩
    unfold gammaPr
    rw [hempty]
    simp
  · intro hpos
    apply le_antisymm
    · apply le_iInf₂
      intro ω hω
      have hω1 : (1:ℝ) ≤ ω := hω
      have hω0 : 0 < ω := by linarith
      by_cases hP : Psi C q ω = ⊤
      · rw [hP]; exact le_top
      · set γ : ℝ := (Psi C q ω).toReal with hγ
        have hγ0 : 0 ≤ γ := ENNReal.toReal_nonneg
        have hγe : ENNReal.ofReal γ = Psi C q ω := ENNReal.ofReal_toReal hP
        have hx : ((γ / ω, 1 - 1 / ω) : ℝ × ℝ) ∈ prophetSmoothParams C q := by
          have h1 : 1 / ω ≤ 1 := by rw [div_le_one hω0]; exact hω1
          have h2 : 0 < 1 / ω := by positivity
          refine ⟨div_nonneg hγ0 hω0.le, by show 0 ≤ 1 - 1 / ω; linarith,
            by show 1 - 1 / ω < 1; linarith, ?_⟩
          intro c hc k m
          show (1 / q) * k * binomExp c q (1 + m) ≤ (γ / ω) * k * c k + (1 - 1 / ω) * m * binomExp c q m
          have hnn := EC1_binomExp_nonneg c (hC c hc).1 q hq0.le hq1
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk
            have := hnn m
            have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
            have : 0 ≤ (1 - 1 / ω) * m * binomExp c q m :=
              mul_nonneg (mul_nonneg (by linarith) hm) this
            simpa using this
          · by_cases hz : ∃ j, 1 ≤ j ∧ c j ≠ 0
            · have ht : ((c, k, m) : (ℕ → ℝ) × ℕ × ℕ) ∈ triples C := ⟨hc, hz, hk⟩
              have hle : ENNReal.ofReal (beta q (c, k, m) ω) ≤ ENNReal.ofReal γ := by
                rw [hγe]
                unfold Psi
                exact le_iSup₂ (f := fun t (_ : t ∈ triples C) => ENNReal.ofReal (beta q t ω)) (c, k, m) ht
              have hb := (ENNReal.ofReal_le_ofReal_iff hγ0).mp hle
              exact (EC1_key q hq0 (c, k, m) hk (hpos c hc hz k hk) ω hω0 γ).mp hb
            · push_neg at hz
              rw [EC1_binomExp_zero c hz, EC1_binomExp_zero c hz, hz k hk]
              simp
        unfold gammaPr
        refine le_trans (iInf₂_le _ hx) ?_
        rw [← hγe]
        apply ENNReal.ofReal_le_ofReal
        apply le_of_eq
        show γ / ω / (1 - (1 - 1 / ω)) = γ
        field_simp
        ring
    · unfold gammaPr
      apply le_iInf₂
      intro x hx
      obtain ⟨hlam, hmu0, hmu1, h28⟩ := hx
      have hmu : 0 < 1 - x.2 := by linarith
      set ω : ℝ := 1 / (1 - x.2) with hω
      have hω1 : 1 ≤ ω := by
        rw [hω, le_div_iff₀ hmu]; linarith
      have hω0 : 0 < ω := by linarith
      refine le_trans (iInf₂_le ω hω1) ?_
      unfold Psi
      apply iSup₂_le
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      rw [EC1_key q hq0 t ht.2.2 (hpos t.1 ht.1 ht.2.1 _ ht.2.2) ω hω0]
      have e1 : x.1 / (1 - x.2) / ω = x.1 := by rw [hω]; field_simp
      have e2 : 1 - 1 / ω = x.2 := by rw [hω]; field_simp; ring
      rw [e1, e2]
      exact h28 t.1 ht.1 t.2.1 t.2.2

lemma binomExp_eq (c : ℕ → ℝ) (q : ℝ) (m : ℕ) :
    binomExp c q (1 + m) = q * BB q (fun j => c (1 + j)) m := by
  unfold binomExp BB
  rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]

lemma gq_mono (c : ℕ → ℝ) (hc : ∀ k l, 1 ≤ k → k ≤ l → c k ≤ c l) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (m : ℕ) :
    binomExp c q (1 + m) ≤ binomExp c q (1 + (m + 1)) := by
  rw [binomExp_eq, binomExp_eq]
  apply mul_le_mul_of_nonneg_left _ hq.1
  apply BB_step_mono q hq
  intro j
  exact hc _ _ (by omega) (by omega)

lemma be_ge_one (c : ℕ → ℝ) (hc : ∀ k l, 1 ≤ k → k ≤ l → c k ≤ c l) (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) : binomExp c q 1 ≤ binomExp c q m := by
  have hmon : Monotone (fun m => binomExp c q (1 + m)) :=
    monotone_nat_of_le_succ (fun m => gq_mono c hc q hq m)
  have := hmon (Nat.zero_le (m - 1))
  simp only [add_zero] at this
  rwa [show 1 + (m - 1) = m by omega] at this

lemma beta_cont (q : ℝ) (t : (ℕ → ℝ) × ℕ × ℕ) : Continuous (fun ω => beta q t ω) := by
  unfold beta
  exact (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_const.sub continuous_id))

theorem solution {C : Set (ℕ → ℝ)} (hC : IsCostClass C) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hpos : ∀ c ∈ C, (∃ j, 1 ≤ j ∧ c j ≠ 0) → ∀ k, 1 ≤ k → 0 < c k)
    (M : ℝ≥0) (hM : (M : ℝ≥0∞) < gammaPr C q) :
    ∃ (F : Finset ((ℕ → ℝ) × ℕ × ℕ)) (hF : F.Nonempty),
      (↑F ⊆ triples C) ∧ (∃ c, (c, 1, 0) ∈ F) ∧
      (∀ ω : ℝ, 0 ≤ ω → (M : ℝ) < PsiF q F hF ω) ∧
      ∃ ωbar : ℝ, 0 ≤ ωbar ∧ ∀ ω : ℝ, 0 ≤ ω → PsiF q F hF ωbar ≤ PsiF q F hF ω := by
  classical
  have hgam : gammaPr C q = ⨅ ω ∈ Set.Ici (1 : ℝ), Psi C q ω := (EC1_main hC hq0 hq1).2 hpos
  have hpt1 : ∀ ω : ℝ, 1 ≤ ω → ∃ t ∈ triples C, (M : ℝ) < beta q t ω := by
    intro ω hω
    have h1 : (M : ℝ≥0∞) < Psi C q ω := by
      refine lt_of_lt_of_le hM ?_
      rw [hgam]
      exact iInf₂_le ω hω
    unfold Psi at h1
    rw [lt_iSup_iff] at h1
    obtain ⟨t, ht⟩ := h1
    rw [lt_iSup_iff] at ht
    obtain ⟨htT, hlt⟩ := ht
    refine ⟨t, htT, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg M.coe_nonneg).mp hlt
  obtain ⟨t1, ht1, _⟩ := hpt1 1 le_rfl
  set c0 := t1.1 with hc0def
  have hc0 : c0 ∈ C := ht1.1
  have hc0nz : ∃ j, 1 ≤ j ∧ c0 j ≠ 0 := ht1.2.1
  have hc0pos := hpos c0 hc0 hc0nz
  have hc01 : 0 < c0 1 := hc0pos 1 le_rfl
  obtain ⟨hnn, hmono⟩ := hC c0 hc0
  have ht0 : ((c0, 1, 0) : (ℕ → ℝ) × ℕ × ℕ) ∈ triples C := ⟨hc0, hc0nz, le_rfl⟩
  have hb1 : binomExp c0 q 1 = q * c0 1 := by simp [binomExp]
  have hbeta0 : ∀ ω : ℝ, beta q (c0, 1, 0) ω = ω := by
    intro ω
    unfold beta
    simp only [add_zero, Nat.cast_zero, zero_mul, zero_div]
    rw [hb1]
    field_simp
  have hpt0 : ∀ ω : ℝ, 0 ≤ ω → ω < 1 → ∃ t ∈ triples C, (M : ℝ) < beta q t ω := by
    intro ω hω0 hω1
    have h1ω : 0 < 1 - ω := by linarith
    set m : ℕ := ⌈(M : ℝ) / (q * (1 - ω))⌉₊ + 1 with hm
    have hm1 : 1 ≤ m := by omega
    have hmM : (M : ℝ) / (q * (1 - ω)) < m := by
      have := Nat.le_ceil ((M : ℝ) / (q * (1 - ω)))
      rw [hm]; push_cast; linarith
    have hmM' : (M : ℝ) < m * (q * (1 - ω)) := by
      rwa [div_lt_iff₀ (mul_pos hq0 h1ω)] at hmM
    refine ⟨(c0, 1, m), ⟨hc0, hc0nz, le_rfl⟩, ?_⟩
    unfold beta
    have hbm : q * c0 1 ≤ binomExp c0 q m := by
      rw [← hb1]; exact be_ge_one c0 hmono q ⟨hq0.le, hq1⟩ m hm1
    have hA : 0 ≤ binomExp c0 q (1 + m) / (q * c0 1) * ω :=
      mul_nonneg (div_nonneg (EC1_binomExp_nonneg c0 hnn q hq0.le hq1 _) (mul_pos hq0 hc01).le) hω0
    have hB : (m : ℝ) * q ≤ (m : ℝ) * binomExp c0 q m / (((1 : ℕ) : ℝ) * c0 1) := by
      rw [Nat.cast_one, one_mul, le_div_iff₀ hc01]
      have := mul_le_mul_of_nonneg_left hbm (Nat.cast_nonneg m : (0:ℝ) ≤ m)
      linarith
    have hB' := mul_le_mul_of_nonneg_right hB h1ω.le
    show (M : ℝ) < binomExp c0 q (1 + m) / (q * c0 1) * ω +
      (m : ℝ) * binomExp c0 q m / (((1 : ℕ) : ℝ) * c0 1) * (1 - ω)
    nlinarith
  let U : ↥(triples C) → Set ℝ := fun t => {ω | (M : ℝ) < beta q t.1 ω}
  have hUo : ∀ t, IsOpen (U t) := fun t => isOpen_lt continuous_const (beta_cont q t.1)
  have hcov : Set.Icc (0 : ℝ) M ⊆ ⋃ t, U t := by
    intro ω hω
    rw [Set.mem_iUnion]
    by_cases h1 : ω < 1
    · obtain ⟨t, ht, h⟩ := hpt0 ω hω.1 h1
      exact ⟨⟨t, ht⟩, h⟩
    · obtain ⟨t, ht, h⟩ := hpt1 ω (not_lt.mp h1)
      exact ⟨⟨t, ht⟩, h⟩
  obtain ⟨F', hF'⟩ := isCompact_Icc.elim_finite_subcover U hUo hcov
  set F : Finset ((ℕ → ℝ) × ℕ × ℕ) := insert (c0, 1, 0) (F'.map (Function.Embedding.subtype _)) with hFdef
  have hF : F.Nonempty := Finset.insert_nonempty _ _
  have hsub : (↑F : Set ((ℕ → ℝ) × ℕ × ℕ)) ⊆ triples C := by
    intro t ht
    rw [Finset.mem_coe, hFdef, Finset.mem_insert] at ht
    rcases ht with rfl | ht
    · exact ht0
    · rw [Finset.mem_map] at ht
      obtain ⟨a, _, rfl⟩ := ht
      exact a.2
  have hge : ∀ ω : ℝ, ω ≤ PsiF q F hF ω := by
    intro ω
    have := Finset.le_sup' (fun t => beta q t ω) (Finset.mem_insert_self (c0, 1, 0) _ : (c0, 1, 0) ∈ F)
    rw [hbeta0] at this
    exact this
  have hcont : Continuous (fun ω => PsiF q F hF ω) := by
    unfold PsiF
    exact Continuous.finset_sup'_apply hF (fun t _ => beta_cont q t)
  refine ⟨F, hF, hsub, ⟨c0, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · intro ω hω
    by_cases hωM : ω ≤ M
    · have := hF' ⟨hω, hωM⟩
      rw [Set.mem_iUnion₂] at this
      obtain ⟨a, ha, hlt⟩ := this
      refine lt_of_lt_of_le hlt ?_
      apply Finset.le_sup' (fun t => beta q t ω)
      rw [hFdef, Finset.mem_insert]
      right
      rw [Finset.mem_map]
      exact ⟨a, ha, rfl⟩
    · exact lt_of_lt_of_le (not_le.mp hωM) (hge ω)
  · set V := PsiF q F hF 0 with hV
    have hV0 : 0 ≤ V := hge 0
    obtain ⟨ωbar, hωbar, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := V)).exists_isMinOn
      ⟨0, le_rfl, hV0⟩ hcont.continuousOn
    refine ⟨ωbar, hωbar.1, ?_⟩
    intro ω hω
    by_cases hωV : ω ≤ V
    · exact hmin ⟨hω, hωV⟩
    · have h1 : PsiF q F hF ωbar ≤ V := hmin ⟨le_rfl, hV0⟩
      have h2 := hge ω
      linarith
