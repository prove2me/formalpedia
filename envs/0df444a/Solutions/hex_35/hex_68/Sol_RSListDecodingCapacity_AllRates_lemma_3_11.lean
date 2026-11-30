-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.lemma_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:55.071141+00:00
-- url     : https://prove2.me/submissions/1f879d26-e225-4d47-9ecb-91c83c50d2d8

import Mathlib
import Definitions.hex_64.hex_e4.Def_RSListDecodingCapacity_AllRates_LocalRank

open MvPolynomial

namespace RSListDecodingCapacity.AllRates

section ms311
variable {K : Type} [Field K] {d : ℕ}

def ms311_om (s : UVar d →₀ ℕ) : ℕ := omegaW (cOfU s)

theorem ms311_om_add (s t : UVar d →₀ ℕ) : ms311_om (s + t) = ms311_om s + ms311_om t := by
  simp [ms311_om, omegaW, cOfU, Finset.sum_add_distrib, mul_add]

theorem ms311_y1_add (s t : UVar d →₀ ℕ) : y1U (s + t) = y1U s + y1U t := by
  unfold y1U; split_ifs <;> simp

/-- monomials of `E`. -/
theorem ms311_E_term (i : Fin d) :
    (-1 : MvPolynomial (UVar d) K) ^ ((i : ℕ) + 2) * X UVar.T ^ (i : ℕ) * X (UVar.Y i) =
      monomial (Finsupp.single UVar.T (i : ℕ) + Finsupp.single (UVar.Y i) 1) ((-1 : K) ^ ((i : ℕ) + 2)) := by
  rw [X_pow_eq_monomial, X, mul_assoc, monomial_mul, show ((-1 : MvPolynomial (UVar d) K)) ^ ((i : ℕ) + 2) =
    C ((-1 : K) ^ ((i : ℕ) + 2)) by simp, C_mul_monomial, mul_one, mul_one]

theorem ms311_om_single_T (n : ℕ) : ms311_om (Finsupp.single (UVar.T : UVar d) n) = 0 := by
  classical
  simp [ms311_om, omegaW, cOfU, Finsupp.single_apply]

theorem ms311_om_single_U (n : ℕ) : ms311_om (Finsupp.single (UVar.U : UVar d) n) = 0 := by
  classical
  simp [ms311_om, omegaW, cOfU, Finsupp.single_apply]

theorem ms311_om_single_Y (i : Fin d) : ms311_om (Finsupp.single (UVar.Y i) 1) = (i : ℕ) := by
  classical
  simp only [ms311_om, omegaW, cOfU, Finsupp.single_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]; · simp
    intro h; have := congrArg Fin.val (UVar.Y.inj h); simp at this; omega
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · rw [if_pos]; · simp; omega
      exact congrArg UVar.Y (Fin.ext (by simp; omega))
    · intro j _ hj
      rw [if_neg]; · simp
      intro h; apply hj; have := congrArg Fin.val (UVar.Y.inj h); ext; simp at this; simp; omega
    · intro h; exact absurd (Finset.mem_univ _) h

theorem ms311_y1_single_T (hd : 0 < d) (n : ℕ) : y1U (Finsupp.single (UVar.T : UVar d) n) = 0 := by
  classical
  simp [y1U, hd, Finsupp.single_apply]

theorem ms311_y1_single_U (hd : 0 < d) (n : ℕ) : y1U (Finsupp.single (UVar.U : UVar d) n) = 0 := by
  classical
  simp [y1U, hd, Finsupp.single_apply]

theorem ms311_y1_single_Y (hd : 0 < d) (i : Fin d) :
    y1U (Finsupp.single (UVar.Y i) 1) = if (i : ℕ) = 0 then 1 else 0 := by
  classical
  simp only [y1U, hd, dif_pos, Finsupp.single_apply]
  by_cases h : (i : ℕ) = 0
  · rw [if_pos, if_pos h]; exact congrArg UVar.Y (Fin.ext (by simp [h]))
  · rw [if_neg, if_neg h]; intro h'; apply h; have := congrArg Fin.val (UVar.Y.inj h'); simp at this; omega

theorem ms311_support_E (hd : 0 < d) :
    ∀ e ∈ (Eelt K d).support, e UVar.T = ms311_om e ∧ e UVar.U + y1U e ≤ 1 := by
  classical
  intro e he
  have hs := support_sub (UVar d) (X UVar.U) (∑ i : Fin d, (-1 : MvPolynomial (UVar d) K) ^ ((i : ℕ) + 2) *
    X UVar.T ^ (i : ℕ) * X (UVar.Y i)) he
  rcases Finset.mem_union.mp hs with h1 | h2
  · rw [support_X] at h1
    rw [Finset.mem_singleton.mp h1]
    refine ⟨by simp [ms311_om_single_U], by simp [ms311_y1_single_U hd]⟩
  · have := support_sum h2
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp this
    rw [ms311_E_term] at hi
    have := support_monomial_subset hi
    rw [Finset.mem_singleton.mp this]
    refine ⟨?_, ?_⟩
    · rw [ms311_om_add, ms311_om_single_T, ms311_om_single_Y]; simp
    · rw [ms311_y1_add, ms311_y1_single_T hd, ms311_y1_single_Y hd]; simp; split_ifs <;> omega

theorem ms311_support_Epow (hd : 0 < d) (h : ℕ) :
    ∀ e ∈ ((Eelt K d) ^ h).support, e UVar.T = ms311_om e ∧ e UVar.U + y1U e ≤ h := by
  classical
  induction h with
  | zero =>
    intro e he
    rw [pow_zero, ← C_1, support_C] at he
    split_ifs at he
    · simp at he
    · rw [Finset.mem_singleton.mp he]; simp [ms311_om, omegaW, cOfU, y1U]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ he)
    obtain ⟨h1, h2⟩ := ih a ha
    obtain ⟨h3, h4⟩ := ms311_support_E hd b hb
    refine ⟨?_, ?_⟩
    · simp [ms311_om_add, h1, h3]
    · simp only [Finsupp.add_apply, ms311_y1_add]; omega

/-- truncation below `T`-degree `n`. -/
noncomputable def ms311_trunc (n : ℕ) (p : MvPolynomial (UVar d) K) : MvPolynomial (UVar d) K :=
  ∑ s ∈ p.support.filter (fun s => s UVar.T < n), monomial s (coeff s p)

theorem ms311_trunc_support (n : ℕ) (p : MvPolynomial (UVar d) K) :
    ∀ s ∈ (ms311_trunc n p).support, s ∈ p.support ∧ s UVar.T < n := by
  classical
  intro s hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (support_sum hs)
  have := support_monomial_subset hst
  rw [Finset.mem_singleton.mp this]
  exact Finset.mem_filter.mp ht

theorem ms311_trunc_sub (n : ℕ) (p : MvPolynomial (UVar d) K) :
    ∃ H, p - ms311_trunc n p = X UVar.T ^ n * H := by
  classical
  have hp : p = ∑ s ∈ p.support, monomial s (coeff s p) := p.as_sum
  have h1 : p - ms311_trunc n p =
      ∑ s ∈ p.support.filter (fun s => ¬ s UVar.T < n), monomial s (coeff s p) := by
    rw [ms311_trunc]
    nth_rewrite 1 [hp]
    rw [← Finset.sum_filter_add_sum_filter_not p.support (fun s => s UVar.T < n)]
    abel
  rw [h1]
  have : X UVar.T ^ n ∣ ∑ s ∈ p.support.filter (fun s => ¬ s UVar.T < n), monomial s (coeff s p) := by
    apply Finset.dvd_sum
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    refine ⟨monomial (s - Finsupp.single UVar.T n) (coeff s p), ?_⟩
    rw [X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le]
    intro v
    by_cases hv : v = UVar.T
    · subst hv; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hv]
  exact this

/-- exponent of `U^a Y₁^b Y^c`. -/
noncomputable def ms311_g (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) : UVar d →₀ ℕ :=
  Finsupp.single UVar.U a + Finsupp.single (UVar.Y ⟨0, hd⟩) b +
    ∑ i : Fin (d - 1), Finsupp.single (UVar.Y ⟨(i : ℕ) + 1, by omega⟩) (c i)

theorem ms311_g_T (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) : ms311_g hd a b c UVar.T = 0 := by
  classical
  simp [ms311_g, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem ms311_g_U (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) : ms311_g hd a b c UVar.U = a := by
  classical
  simp [ms311_g, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem ms311_g_Y0 (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) :
    ms311_g hd a b c (UVar.Y ⟨0, hd⟩) = b := by
  classical
  simp [ms311_g, Finsupp.single_apply, Finsupp.finsetSum_apply]

theorem ms311_g_Y (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) (i : Fin (d - 1)) :
    ms311_g hd a b c (UVar.Y ⟨(i : ℕ) + 1, by omega⟩) = c i := by
  classical
  simp only [ms311_g, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; have := congrArg Fin.val (UVar.Y.inj h); ext; simp at this; omega
  · simp

theorem ms311_g_y1 (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) : y1U (ms311_g hd a b c) = b := by
  simp only [y1U, hd, dif_pos]; exact ms311_g_Y0 hd a b c

theorem ms311_g_om (hd : 0 < d) (a b : ℕ) (c : Fin (d - 1) → ℕ) :
    ms311_om (ms311_g hd a b c) = omegaW c := by
  simp only [ms311_om, omegaW, cOfU]
  apply Finset.sum_congr rfl
  intro i _
  rw [ms311_g_Y]

theorem ms311_g_inj (hd : 0 < d) (a b a' b' : ℕ) (c c' : Fin (d - 1) → ℕ)
    (h : ms311_g hd a b c = ms311_g hd a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun s => s UVar.U) h; simpa [ms311_g_U] using this
  · have := congrArg (fun s => s (UVar.Y ⟨0, hd⟩)) h; simpa [ms311_g_Y0] using this
  · funext i
    have := congrArg (fun s => s (UVar.Y ⟨(i : ℕ) + 1, by omega⟩)) h
    simpa [ms311_g_Y] using this

/-- the spanning elements of `K_r`. -/
noncomputable def ms311_F (hd : 0 < d) (m r h a b : ℕ) (c : Fin (d - 1) → ℕ) :
    MvPolynomial (UVar d) K :=
  X UVar.T ^ r * ms311_trunc (m - r) (Eelt K d ^ h * monomial (ms311_g hd a b c) 1)

theorem ms311_F_memV (hd : 0 < d) (m W r h a b : ℕ) (c : Fin (d - 1) → ℕ)
    (har : a + h ≤ r) (hbm : b + h ≤ m) (hc : omegaW c ≤ W + r) :
    ms311_F (K := K) hd m r h a b c ∈ Vspace K d m W := by
  classical
  rw [Vspace, mem_restrictSupport_iff]
  intro s hs
  rw [ms311_F, X_pow_eq_monomial] at hs
  obtain ⟨t, ht, s0, hs0, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hs)
  rw [Finset.mem_singleton.mp (support_monomial_subset ht)] at *
  obtain ⟨hs0', hs0T⟩ := ms311_trunc_support _ _ s0 hs0
  obtain ⟨e, he, g, hg, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hs0')
  rw [Finset.mem_singleton.mp (support_monomial_subset hg)] at *
  obtain ⟨heT, heU⟩ := ms311_support_Epow hd h e he
  simp only [Set.mem_setOf_eq, Finsupp.add_apply, ms311_g_T, ms311_g_U, Finsupp.single_eq_same,
    Finsupp.single_apply] at hs0T ⊢
  simp only [ms311_y1_add, ms311_g_y1, ms311_y1_single_T hd]
  have hom : omegaW (cOfU (Finsupp.single UVar.T r + (e + ms311_g hd a b c))) =
      ms311_om e + omegaW c := by
    show ms311_om _ = _
    rw [ms311_om_add, ms311_om_add, ms311_om_single_T, ms311_g_om, zero_add]
  rw [hom]
  have hUT : (if (UVar.T : UVar d) = UVar.U then r else 0) = 0 := by simp
  refine ⟨by simp at hs0T ⊢; omega, by simp; omega, by omega, by simp; omega⟩

theorem ms311_ker (m W : ℕ) (F : Vspace K d m W) (r h : ℕ) (hrh : m ≤ r + d * h)
    (hdiv : ∃ G : MvPolynomial (UVar d) K,
      F.1 - X UVar.T ^ r * Eelt K d ^ h * G ∈
        Ideal.span {(X UVar.T : MvPolynomial (UVar d) K) ^ m}) :
    F ∈ LinearMap.ker (Gamma K d m W) := by
  obtain ⟨G, hG⟩ := hdiv
  rw [Ideal.mem_span_singleton] at hG
  obtain ⟨H, hH⟩ := hG
  have hF : F.1 = X UVar.T ^ r * Eelt K d ^ h * G + X UVar.T ^ m * H := by
    rw [← hH]; ring
  have hE : rewriteE K d (Eelt K d) = X LVar.E := by
    simp [Eelt, rewriteE, map_sub, map_sum, map_mul, map_pow]
  rw [LinearMap.mem_ker]
  funext s
  have hs1 : s.1 LVar.T + d * s.1 LVar.E < m := s.2.1
  show coeff s.1 (rewriteE K d F.1) = 0
  rw [hF, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hE]
  have hT : rewriteE K d (X UVar.T) = X LVar.T := by simp [rewriteE]
  rw [hT, coeff_add]
  have e1 : (X LVar.T : MvPolynomial (LVar d) K) ^ r * X LVar.E ^ h =
      monomial (Finsupp.single LVar.T r + Finsupp.single LVar.E h) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  have e2 : (X LVar.T : MvPolynomial (LVar d) K) ^ m =
      monomial (Finsupp.single LVar.T m) 1 := by
    rw [X_pow_eq_monomial]
  rw [e1, e2, coeff_monomial_mul', coeff_monomial_mul', if_neg, if_neg, add_zero]
  · intro hle
    have := hle LVar.T
    simp at this
    omega
  · intro hle
    have h1 := hle LVar.T
    have h2 := hle LVar.E
    simp at h1 h2
    have : d * h ≤ d * s.1 LVar.E := Nat.mul_le_mul_left d h2
    omega

theorem ms311_F_ker (hd : 0 < d) (m W r h a b : ℕ) (c : Fin (d - 1) → ℕ) (hrm : r ≤ m)
    (hrh : m ≤ r + d * h) (hV : ms311_F (K := K) hd m r h a b c ∈ Vspace K d m W) :
    (⟨_, hV⟩ : Vspace K d m W) ∈ LinearMap.ker (Gamma K d m W) := by
  apply ms311_ker m W _ r h hrh
  refine ⟨monomial (ms311_g hd a b c) 1, ?_⟩
  obtain ⟨H, hH⟩ := ms311_trunc_sub (m - r) (Eelt K d ^ h * monomial (ms311_g hd a b c) 1)
  rw [Ideal.mem_span_singleton]
  refine ⟨-H, ?_⟩
  show X UVar.T ^ r * ms311_trunc (m - r) (Eelt K d ^ h * monomial (ms311_g hd a b c) 1) - _ = _
  have : ms311_trunc (m - r) (Eelt K d ^ h * monomial (ms311_g hd a b c) 1) =
      Eelt K d ^ h * monomial (ms311_g hd a b c) 1 - X UVar.T ^ (m - r) * H := by
    rw [← hH]; ring
  rw [this, show m = r + (m - r) by omega, pow_add]
  rw [Nat.add_sub_cancel_left]
  ring

noncomputable def ms311_ev0 : MvPolynomial (UVar d) K →ₐ[K] MvPolynomial (UVar d) K :=
  aeval fun v => match v with
    | UVar.T => 0
    | UVar.U => X UVar.U
    | UVar.Y j => X (UVar.Y j)

theorem ms311_ev0_T : ms311_ev0 (K := K) (X (UVar.T : UVar d)) = 0 := by
  simp [ms311_ev0]

theorem ms311_ev0_E (hd : 0 < d) :
    ms311_ev0 (K := K) (Eelt K d) = X UVar.U - X (UVar.Y ⟨0, hd⟩) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  simp [ms311_ev0, Eelt, map_sub, map_sum, Fin.sum_univ_succ]

theorem ms311_ev0_mono (s : UVar d →₀ ℕ) (hs : s UVar.T = 0) :
    ms311_ev0 (K := K) (monomial s 1) = monomial s 1 := by
  classical
  rw [monomial_eq, map_mul, algHom_C, map_one, one_mul, Finsupp.prod, map_prod, C_1, one_mul]
  apply Finset.prod_congr rfl
  intro v hv
  rw [map_pow]
  congr 1
  rcases v with _ | _ | j
  · exact absurd hs (Finsupp.mem_support_iff.mp hv)
  · simp [ms311_ev0]
  · simp [ms311_ev0]

theorem ms311_ev0_trunc (n : ℕ) (hn : 1 ≤ n) (p : MvPolynomial (UVar d) K) :
    ms311_ev0 (ms311_trunc n p) = ms311_ev0 p := by
  obtain ⟨H, hH⟩ := ms311_trunc_sub n p
  have := congrArg ms311_ev0 hH
  rw [map_sub, map_mul, map_pow, ms311_ev0_T, zero_pow (by omega), zero_mul, sub_eq_zero] at this
  exact this.symm

abbrev ms311_Idx (d : ℕ) := Σ _ : ℕ, ℕ × ℕ × (Fin (d - 1) → ℕ)

def ms311_h (d m r : ℕ) : ℕ := (m - r + d - 1) / d

noncomputable def ms311_f (hd : 0 < d) (m : ℕ) (i : ms311_Idx d) : MvPolynomial (UVar d) K :=
  ms311_F hd m i.1 (ms311_h d m i.1) i.2.1 i.2.2.1 i.2.2.2

theorem ms311_D_ne (hd : 0 < d) : (X UVar.U - X (UVar.Y ⟨0, hd⟩) : MvPolynomial (UVar d) K) ≠ 0 := by
  classical
  intro h
  have := congrArg (coeff (Finsupp.single UVar.U 1)) h
  rw [coeff_sub, coeff_X, coeff_X', coeff_zero] at this
  have hne : ¬ (Finsupp.single (UVar.Y ⟨0, hd⟩) 1 = Finsupp.single UVar.U (1 : ℕ)) := by
    intro h'; have := Finsupp.single_left_injective one_ne_zero h'; cases this
  rw [if_neg hne, sub_zero, if_pos rfl] at this
  exact one_ne_zero this

theorem ms311_indep (hd : 0 < d) (m : ℕ) (I : Finset (ms311_Idx d)) (hI : ∀ i ∈ I, i.1 < m) :
    LinearIndependent K (fun i : I => ms311_f (K := K) hd m i.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set s' := s.filter (fun j => g j ≠ 0) with hs'
  have hne : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  obtain ⟨j0, hj0, hj0min⟩ := Finset.exists_mem_eq_inf' hne (fun j : I => j.1.1)
  set rs := s'.inf' hne (fun j : I => j.1.1) with hrs
  have hle : ∀ j ∈ s', rs ≤ j.1.1 := fun j hj => Finset.inf'_le _ hj
  set P : I → MvPolynomial (UVar d) K := fun j => ms311_trunc (m - j.1.1)
    (Eelt K d ^ ms311_h d m j.1.1 * monomial (ms311_g hd j.1.2.1 j.1.2.2.1 j.1.2.2.2) 1) with hP
  have h1 : ∑ j ∈ s', g j • ms311_f (K := K) hd m j.1 = 0 := by
    rw [hs', Finset.sum_filter_of_ne]
    · exact hsum
    · intro x _ hx h0; apply hx; rw [h0, zero_smul]
  have h2 : ∑ j ∈ s', g j • ms311_f (K := K) hd m j.1 =
      X UVar.T ^ rs * ∑ j ∈ s', g j • (X UVar.T ^ (j.1.1 - rs) * P j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [mul_smul_comm, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hle j hj)]
    rfl
  have h3 : ∑ j ∈ s', g j • (X UVar.T ^ (j.1.1 - rs) * P j) = 0 := by
    rw [h1] at h2
    rcases mul_eq_zero.mp h2.symm with h | h
    · exact absurd h (pow_ne_zero _ (X_ne_zero _))
    · exact h
  have hD := ms311_D_ne (K := K) hd
  set D : MvPolynomial (UVar d) K := X UVar.U - X (UVar.Y ⟨0, hd⟩)
  have h4 : D ^ ms311_h d m rs * ∑ j ∈ s', (if j.1.1 = rs then
      g j • monomial (ms311_g hd j.1.2.1 j.1.2.2.1 j.1.2.2.2) (1 : K) else 0) = 0 := by
    have := congrArg ms311_ev0 h3
    rw [map_sum, map_zero] at this
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) this
    intro j hj
    rw [map_smul, map_mul, map_pow, ms311_ev0_T]
    have hPj : ms311_ev0 (P j) = D ^ ms311_h d m j.1.1 *
        monomial (ms311_g hd j.1.2.1 j.1.2.2.1 j.1.2.2.2) 1 := by
      simp only [hP]
      rw [ms311_ev0_trunc _ (by have := hI j.1 j.2; omega), map_mul, map_pow, ms311_ev0_E hd,
        ms311_ev0_mono _ (ms311_g_T hd _ _ _)]
    rw [hPj]
    split_ifs with hjr
    · rw [hjr, Nat.sub_self, pow_zero, one_mul, mul_smul_comm]
    · rw [zero_pow (by have := hle j hj; omega), zero_mul, smul_zero, mul_zero]
  have h5 : ∑ j ∈ s', (if j.1.1 = rs then
      g j • monomial (ms311_g hd j.1.2.1 j.1.2.2.1 j.1.2.2.2) (1 : K) else 0) = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · exact absurd h (pow_ne_zero _ hD)
    · exact h
  have h6 := congrArg (coeff (ms311_g hd j0.1.2.1 j0.1.2.2.1 j0.1.2.2.2)) h5
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single j0] at h6
  · rw [if_pos hj0min.symm, coeff_smul, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one] at h6
    exact (Finset.mem_filter.mp hj0).2 h6
  · intro j hj hjne
    split_ifs with hjr
    · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
      intro hg
      obtain ⟨ha, hb, hc⟩ := ms311_g_inj hd _ _ _ _ _ _ hg
      apply hjne
      apply Subtype.ext
      apply Sigma.ext (hjr.trans hj0min)
      apply heq_of_eq
      exact Prod.ext ha (Prod.ext hb hc)
    · rw [coeff_zero]
  · intro h; exact absurd hj0 h

theorem ms311_UVar_finite : Finite (UVar d) := by
  classical
  refine Finite.of_injective (fun v : UVar d => match v with
    | UVar.T => (none : Option (Option (Fin d)))
    | UVar.U => some none
    | UVar.Y j => some (some j)) ?_
  intro a b h
  rcases a with _ | _ | i <;> rcases b with _ | _ | j <;> simp_all

theorem ms311_V_finite (m W : ℕ) : Module.Finite K (Vspace K d m W) := by
  classical
  have := ms311_UVar_finite (d := d)
  rw [Vspace, restrictSupport_eq_span]
  apply Module.Finite.span_of_finite
  apply Set.Finite.image
  let B : UVar d →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => W + 2 * m)
  apply (Set.finite_Icc (0 : UVar d →₀ ℕ) B).subset
  rintro s ⟨hT, hU, hY1, hom⟩
  have hB : ∀ v, B v = W + 2 * m := fun v => by simp [B]
  refine ⟨by simp, Finsupp.le_def.mpr fun v => ?_⟩
  rw [hB]
  rcases v with _ | _ | j
  · omega
  · omega
  · by_cases hj : (j : ℕ) = 0
    · have hd : 0 < d := by have := j.2; omega
      have : y1U s = s (UVar.Y j) := by
        simp only [y1U, hd, dif_pos]; congr 2; ext; simp [hj]
      omega
    · have hle : ((j : ℕ) - 1 + 1) * s (UVar.Y ⟨(j : ℕ) - 1 + 1, by omega⟩) ≤ omegaW (cOfU s) := by
        unfold omegaW cOfU
        exact Finset.single_le_sum (f := fun i : Fin (d - 1) => ((i : ℕ) + 1) * s (UVar.Y ⟨(i : ℕ) + 1, by omega⟩))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨(j : ℕ) - 1, by omega⟩ : Fin (d - 1)))
      have hj' : (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin d) = j := by ext; simp; omega
      rw [hj'] at hle
      have : s (UVar.Y j) ≤ ((j : ℕ) - 1 + 1) * s (UVar.Y j) := Nat.le_mul_of_pos_left _ (by omega)
      omega

theorem ms311_h_le (hd : 1 ≤ d) (m r : ℕ) (hr : r < m) : ms311_h d m r ≤ m - r := by
  unfold ms311_h
  apply Nat.div_le_of_le_mul
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, m - r = x + 1 := ⟨m - r - 1, by omega⟩
  rw [hx]
  have : x + 1 + (d' + 1) - 1 = x + d' + 1 := by omega
  rw [this]
  nlinarith [Nat.zero_le (d' * x)]

theorem ms311_h_ge (hd : 1 ≤ d) (m r : ℕ) (hr : r ≤ m) : m ≤ r + d * ms311_h d m r := by
  unfold ms311_h
  have h1 := Nat.lt_mul_div_succ (m - r + d - 1) (show 0 < d by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize d * ((m - r + d - 1) / d) = t at h1 ⊢
  omega

theorem ms311_hr_eq (hd : 1 ≤ d) (m r : ℕ) (hrm : r ≤ m) : hr d m r = (ms311_h d m r : ℤ) := by
  unfold hr ms311_h
  rw [Int.ceil_eq_iff]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set Q := (m - r + d - 1) / d with hQ
  have h1 : m - r ≤ d * Q := by
    have := ms311_h_ge hd m r hrm; unfold ms311_h at this; rw [← hQ] at this; omega
  have h2 : d * Q ≤ m - r + d - 1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
  have e : ((m : ℝ) - r) = ((m - r : ℕ) : ℝ) := by push_cast [hrm]; ring
  rw [e]
  push_cast
  constructor
  · rw [lt_div_iff₀ hdR]
    have h2' : ((d * Q : ℕ) : ℝ) ≤ ((m - r + d - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have h3 : ((m - r + d - 1 : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) + d - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at h2'
    rw [h3] at h2'
    nlinarith
  · rw [div_le_iff₀ hdR]
    have : ((m - r : ℕ) : ℝ) ≤ ((d * Q : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this
    linarith

noncomputable def ms311_C (d W r : ℕ) : Finset (Fin (d - 1) → ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin (d - 1) => Finset.range (⌊((W + r : ℕ) : ℝ)⌋₊ + 1)).filter
    fun c => (omegaW c : ℝ) ≤ ((W + r : ℕ) : ℝ))

theorem ms311_C_card (d W r : ℕ) : (ms311_C d W r).card = Lambda d ((W + r : ℕ) : ℝ) := rfl

theorem ms311_C_mem {d W r : ℕ} {c : Fin (d - 1) → ℕ} (hc : c ∈ ms311_C d W r) : omegaW c ≤ W + r := by
  classical
  unfold ms311_C at hc
  have := (Finset.mem_filter.mp hc).2
  exact_mod_cast this

end ms311
end RSListDecodingCapacity.AllRates

open RSListDecodingCapacity.AllRates

theorem solution (q : ℕ) (hq : q.Prime) (d m W : ℕ) (hd : 1 ≤ d) :
    (∑ r ∈ Finset.range m,
        max 0 (((r : ℤ) - hr d m r + 1) * ((m : ℤ) - hr d m r + 1) *
          (Lambda d ((W + r : ℕ) : ℝ) : ℤ))) ≤
      (Module.finrank (ZMod q) (LinearMap.ker (Gamma (ZMod q) d m W)) : ℤ) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hd0 : 0 < d := hd
  set I : Finset (ms311_Idx d) := (Finset.range m).sigma (fun r =>
    Finset.range (r + 1 - ms311_h d m r) ×ˢ Finset.range (m + 1 - ms311_h d m r) ×ˢ ms311_C d W r)
    with hI
  have hmem : ∀ i ∈ I, i.1 < m ∧ i.2.1 + ms311_h d m i.1 ≤ i.1 ∧
      i.2.2.1 + ms311_h d m i.1 ≤ m ∧ omegaW i.2.2.2 ≤ W + i.1 := by
    intro i hi
    rw [hI, Finset.mem_sigma] at hi
    obtain ⟨h1, h2⟩ := hi
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h2
    rw [Finset.mem_range] at h1
    exact ⟨h1, by omega, by omega, ms311_C_mem h2.2.2⟩
  have hV : ∀ i : I, ms311_f (K := ZMod q) hd0 m i.1 ∈ Vspace (ZMod q) d m W := fun i =>
    ms311_F_memV hd0 m W _ _ _ _ _ (hmem i.1 i.2).2.1 (hmem i.1 i.2).2.2.1 (hmem i.1 i.2).2.2.2
  have hK : ∀ i : I, (⟨_, hV i⟩ : Vspace (ZMod q) d m W) ∈ LinearMap.ker (Gamma (ZMod q) d m W) :=
    fun i => ms311_F_ker hd0 m W _ _ _ _ _ (hmem i.1 i.2).1.le (ms311_h_ge hd m _ (hmem i.1 i.2).1.le) _
  let vec : I → LinearMap.ker (Gamma (ZMod q) d m W) := fun i => ⟨⟨_, hV i⟩, hK i⟩
  have hli : LinearIndependent (ZMod q) vec := by
    apply LinearIndependent.of_comp ((Vspace (ZMod q) d m W).subtype ∘ₗ
      (LinearMap.ker (Gamma (ZMod q) d m W)).subtype)
    exact ms311_indep hd0 m I (fun i hi => (hmem i hi).1)
  have hfin := ms311_V_finite (K := ZMod q) (d := d) m W
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at hcard
  have hIcard : I.card = ∑ r ∈ Finset.range m,
      (r + 1 - ms311_h d m r) * (m + 1 - ms311_h d m r) * Lambda d ((W + r : ℕ) : ℝ) := by
    rw [hI, Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      ms311_C_card, mul_assoc]
  refine le_trans ?_ (Nat.cast_le.mpr hcard)
  rw [hIcard]
  push_cast
  apply Finset.sum_le_sum
  intro r hr
  rw [Finset.mem_range] at hr
  rw [ms311_hr_eq hd m r hr.le]
  have hhm := ms311_h_le hd m r hr
  set h := ms311_h d m r
  have hL : (0 : ℤ) ≤ (Lambda d ((W + r : ℕ) : ℝ) : ℤ) := Nat.cast_nonneg _
  have e2 : ((m + 1 - h : ℕ) : ℤ) = (m : ℤ) - h + 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e2]
  apply max_le
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by omega)) (Nat.cast_nonneg _)
  · by_cases hrh : h ≤ r + 1
    · have e1 : ((r + 1 - h : ℕ) : ℤ) = (r : ℤ) - h + 1 := by
        rw [Nat.cast_sub hrh]; push_cast; ring
      rw [e1]
    · have e1 : r + 1 - h = 0 := by omega
      rw [e1]
      push_cast
      rw [zero_mul, zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
        (Nat.cast_nonneg _)
