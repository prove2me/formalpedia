-- Prove2me | solution 1 for QIPCPQMA.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:25.752908+00:00
-- url     : https://prove2.me/submissions/ac5a04c5-ea08-489a-ad6f-55a9916b7e06

import Definitions.hex_1b.hex_24.Def_QIPCPQMA_StabTest

open QIPCPQMA Matrix

section Infra

variable {M : ℕ}

private lemma F2_add_self (e : F2Vec M) : e + e = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize e i = t
  fin_cases t <;> decide

private lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  fin_cases t <;> decide

private lemma h10 : (1 : ZMod 2) ≠ 0 := by decide
private lemma h11 : (1 : ZMod 2) + 1 = 0 := by decide

private lemma sgn_zero' : sgn 0 = 1 := by simp [sgn]
private lemma sgn_one' : sgn 1 = -1 := by simp [sgn, h10]

private lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  fin_cases x <;> fin_cases y
  · show sgn (0 + 0) = sgn 0 * sgn 0
    rw [add_zero, sgn_zero']; ring
  · show sgn (0 + 1) = sgn 0 * sgn 1
    rw [zero_add, sgn_zero']; ring
  · show sgn (1 + 0) = sgn 1 * sgn 0
    rw [add_zero, sgn_zero']; ring
  · show sgn (1 + 1) = sgn 1 * sgn 1
    rw [h11, sgn_zero', sgn_one']; ring

private lemma sgn_mul_self (x : ZMod 2) : sgn x * sgn x = 1 := by
  fin_cases x
  · show sgn 0 * sgn 0 = 1
    rw [sgn_zero']; ring
  · show sgn 1 * sgn 1 = 1
    rw [sgn_one']; ring

private lemma star_sgn (x : ZMod 2) : star (sgn x) = sgn x := by
  fin_cases x
  · show star (sgn 0) = sgn 0
    rw [sgn_zero']; simp
  · show star (sgn 1) = sgn 1
    rw [sgn_one']; simp

private lemma norm_sgn (x : ZMod 2) : ‖sgn x‖ = 1 := by
  fin_cases x
  · show ‖sgn 0‖ = 1
    rw [sgn_zero']; simp
  · show ‖sgn 1‖ = 1
    rw [sgn_one']; simp

private lemma pauliX_mulVec (e : F2Vec M) (v : QVec M) (y : F2Vec M) :
    (pauliX e *ᵥ v) y = v (y + e) := by
  simp only [pauliX, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + e)]
  · rw [add_assoc, F2_add_self, add_zero]; simp
  · intro x _ hx
    have : y ≠ x + e := by
      intro h; apply hx; rw [h, add_assoc, F2_add_self, add_zero]
    simp [this]
  · simp

private lemma pauliZ_mulVec (f : F2Vec M) (v : QVec M) (y : F2Vec M) :
    (pauliZ f *ᵥ v) y = sgn (f ⬝ᵥ y) * v y := by
  simp [pauliZ, mulVec_diagonal]

private lemma phi_apply (a b : F2Vec M) (η : QVec M) (y : F2Vec M) :
    ((pauliX a * pauliZ b) *ᵥ η) y = sgn (b ⬝ᵥ (y + a)) * η (y + a) := by
  rw [← mulVec_mulVec, pauliX_mulVec, pauliZ_mulVec]

private lemma qinner_smul_left (c : ℂ) (x y : QVec M) : qinner (c • x) y = star c * qinner x y := by
  simp only [qinner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma qinner_smul_right (c : ℂ) (x y : QVec M) : qinner x (c • y) = c * qinner x y := by
  simp only [qinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma qinner_sum_left {ι : Type*} (S : Finset ι) (x : ι → QVec M) (y : QVec M) :
    qinner (∑ i ∈ S, x i) y = ∑ i ∈ S, qinner (x i) y := by
  simp only [qinner, Finset.sum_apply, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma qinner_sum_right {ι : Type*} (S : Finset ι) (x : QVec M) (y : ι → QVec M) :
    qinner x (∑ i ∈ S, y i) = ∑ i ∈ S, qinner x (y i) := by
  simp only [qinner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma qinner_pauliX (e : F2Vec M) (x y : QVec M) :
    qinner (pauliX e *ᵥ x) y = qinner x (pauliX e *ᵥ y) := by
  simp only [qinner, pauliX_mulVec]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun z => by
    simp [add_assoc, F2_add_self])

private lemma qinner_pauliZ (f : F2Vec M) (x y : QVec M) :
    qinner (pauliZ f *ᵥ x) y = qinner x (pauliZ f *ᵥ y) := by
  simp only [qinner, pauliZ_mulVec, star_mul', star_sgn]
  refine Finset.sum_congr rfl (fun z _ => ?_); ring

private lemma nsq_eq_re_qinner (v : QVec M) : nsq v = (qinner v v).re := by
  rw [nsq, qinner, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

private lemma nsq_pauliX (e : F2Vec M) (v : QVec M) : nsq (pauliX e *ᵥ v) = nsq v := by
  simp only [nsq, pauliX_mulVec]
  exact Fintype.sum_equiv (Equiv.addRight e) _ _ (fun z => rfl)

private lemma nsq_pauliZ (f : F2Vec M) (v : QVec M) : nsq (pauliZ f *ᵥ v) = nsq v := by
  simp only [nsq, pauliZ_mulVec, norm_mul, norm_sgn, one_mul]

private lemma nsq_orth_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (v : ι → QVec M)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → qinner (v i) (v j) = 0) :
    nsq (∑ i ∈ S, c i • v i) = ∑ i ∈ S, ‖c i‖ ^ 2 * nsq (v i) := by
  rw [nsq_eq_re_qinner, qinner_sum_left]
  have h : ∀ i ∈ S, qinner (c i • v i) (∑ j ∈ S, c j • v j) =
      ((‖c i‖ ^ 2 : ℝ) : ℂ) * qinner (v i) (v i) := by
    intro i hi
    rw [qinner_sum_right, Finset.sum_eq_single i]
    · rw [qinner_smul_left, qinner_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul']
      push_cast; ring
    · intro j hj hji
      rw [qinner_smul_left, qinner_smul_right, horth i hi j hj (Ne.symm hji)]; ring
    · intro hi'; exact absurd hi hi'
  rw [Finset.sum_congr rfl h, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsq_eq_re_qinner, Complex.re_ofReal_mul]

private lemma list_map_prod_mulVec {n ι : Type*} [Fintype n] [DecidableEq n]
    (g : ι → Matrix n n ℂ) (lam : ι → ℂ) (φ : n → ℂ) (h : ∀ i, g i *ᵥ φ = lam i • φ) :
    ∀ l : List ι, (l.map g).prod *ᵥ φ = (l.map lam).prod • φ
  | [] => by simp
  | i :: l => by
      rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, list_map_prod_mulVec g lam φ h l,
        mulVec_smul, h i, smul_smul, List.map_cons, List.prod_cons, mul_comm]

private lemma halfPlus_eig (W : Matrix (F2Vec M) (F2Vec M) ℂ) (φ : QVec M) (t : ZMod 2)
    (h : W *ᵥ φ = sgn t • φ) :
    halfPlus W *ᵥ φ = (((if t = 0 then 1 else 0 : ℝ)) : ℂ) • φ := by
  rw [halfPlus, smul_mulVec, add_mulVec, one_mulVec, h]
  funext y
  by_cases ht : t = 0
  · simp [sgn, ht]; ring
  · simp [sgn, ht]

end Infra

section Code

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

private lemma eig_X (a b : F2Vec M) (η : QVec M) (hη : InCode HX HZ η) (k : Fin cX) :
    pauliX (HX k) *ᵥ ((pauliX a * pauliZ b) *ᵥ η) =
      sgn ((HX *ᵥ b) k) • ((pauliX a * pauliZ b) *ᵥ η) := by
  funext y
  rw [pauliX_mulVec, phi_apply, Pi.smul_apply, phi_apply, smul_eq_mul]
  have h1 : η (y + HX k + a) = η (y + a) := by
    have := congrFun (hη.1 k) (y + a)
    rw [pauliX_mulVec] at this
    rw [show y + HX k + a = y + a + HX k by abel]; exact this
  rw [h1, show y + HX k + a = (y + a) + HX k by abel, dotProduct_add, sgn_add]
  have h2 : b ⬝ᵥ HX k = (HX *ᵥ b) k := by
    rw [dotProduct_comm]; rfl
  rw [h2]; ring

private lemma eig_Z (a b : F2Vec M) (η : QVec M) (hη : InCode HX HZ η) (k : Fin cZ) :
    pauliZ (HZ k) *ᵥ ((pauliX a * pauliZ b) *ᵥ η) =
      sgn ((HZ *ᵥ a) k) • ((pauliX a * pauliZ b) *ᵥ η) := by
  funext y
  rw [pauliZ_mulVec, Pi.smul_apply, smul_eq_mul, phi_apply]
  have h1 : η (y + a) = sgn (HZ k ⬝ᵥ (y + a)) * η (y + a) := by
    have := congrFun (hη.2 k) (y + a)
    rw [pauliZ_mulVec] at this
    exact this.symm
  conv_lhs => rw [h1]
  rw [dotProduct_add (HZ k) y a, sgn_add]
  have h2 : HZ k ⬝ᵥ a = (HZ *ᵥ a) k := rfl
  rw [h2]
  have := sgn_mul_self (HZ k ⬝ᵥ y)
  linear_combination (sgn ((HZ *ᵥ a) k) * sgn (b ⬝ᵥ (y + a)) * η (y + a)) * this

/-- Pass indicator of a check on the error pair `ab`. -/
private noncomputable def passR (ab : F2Vec M × F2Vec M) : Fin cX ⊕ Fin cZ → ℝ
  | .inl k => if (HX *ᵥ ab.2) k = 0 then 1 else 0
  | .inr k => if (HZ *ᵥ ab.1) k = 0 then 1 else 0

private lemma checkProj_eig (ab : F2Vec M × F2Vec M) (η : QVec M) (hη : InCode HX HZ η)
    (σ : Fin cX ⊕ Fin cZ) :
    checkProj HX HZ σ *ᵥ ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) =
      ((passR HX HZ ab σ : ℝ) : ℂ) • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η) := by
  cases σ with
  | inl k => exact halfPlus_eig _ _ _ (eig_X HX HZ ab.1 ab.2 η hη k)
  | inr k => exact halfPlus_eig _ _ _ (eig_Z HX HZ ab.1 ab.2 η hη k)

private lemma passR_mem (ab : F2Vec M × F2Vec M) (σ : Fin cX ⊕ Fin cZ) :
    passR HX HZ ab σ = 0 ∨ passR HX HZ ab σ = 1 := by
  cases σ with
  | inl k => simp only [passR]; split_ifs <;> simp
  | inr k => simp only [passR]; split_ifs <;> simp

end Code

section Rank

private lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · left; rfl
  · right; rfl

private lemma sgn_ne {t t' : ZMod 2} (h : t ≠ t') : sgn t ≠ sgn t' := by
  rcases zmod2_cases t with rfl | rfl <;> rcases zmod2_cases t' with rfl | rfl
  · exact absurd rfl h
  · rw [sgn_zero', sgn_one']; norm_num
  · rw [sgn_zero', sgn_one']; norm_num
  · exact absurd rfl h

private lemma val_le_one (t : ZMod 2) : t.val ≤ 1 := by
  rcases zmod2_cases t with rfl | rfl <;> decide

private lemma lexRankVec_succ {M : ℕ} (a : F2Vec (M + 1)) :
    lexRankVec a = (a 0).val * 2 ^ M + lexRankVec (fun i : Fin M => a i.succ) := by
  unfold lexRankVec
  rw [Fin.sum_univ_succ]
  congr 1
  all_goals first
    | (simp; done)
    | (refine Finset.sum_congr rfl (fun i _ => ?_)
       simp only [Fin.val_succ]
       congr 2
       omega)

private lemma lexRankVec_lt : ∀ {M : ℕ} (a : F2Vec M), lexRankVec a < 2 ^ M
  | 0, a => by simp [lexRankVec]
  | M + 1, a => by
    rw [lexRankVec_succ]
    have h1 := lexRankVec_lt (fun i : Fin M => a i.succ)
    have h2 := val_le_one (a 0)
    rw [pow_succ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h | h <;> rw [h] <;> omega

private lemma lexRankVec_inj : ∀ {M : ℕ} (a a' : F2Vec M), lexRankVec a = lexRankVec a' → a = a'
  | 0, a, a' => fun _ => funext (fun i => Fin.elim0 i)
  | M + 1, a, a' => by
    intro h
    rw [lexRankVec_succ, lexRankVec_succ] at h
    have h1 := lexRankVec_lt (fun i : Fin M => a i.succ)
    have h1' := lexRankVec_lt (fun i : Fin M => a' i.succ)
    have hv := val_le_one (a 0)
    have hv' := val_le_one (a' 0)
    have hval : (a 0).val = (a' 0).val ∧
        lexRankVec (fun i : Fin M => a i.succ) = lexRankVec (fun i : Fin M => a' i.succ) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h0 | h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv' with h0' | h0' <;>
      rw [h0, h0'] at h ⊢ <;> omega
    have htail := lexRankVec_inj _ _ hval.2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ZMod.val_injective _ hval.1
    · exact congrFun htail j

private lemma lexRank_inj {M : ℕ} (a b a' b' : F2Vec M) (h : lexRank a b = lexRank a' b') :
    a = a' ∧ b = b' := by
  unfold lexRank at h
  have hb := lexRankVec_lt b
  have hb' := lexRankVec_lt b'
  have hP : 0 < 2 ^ M := by positivity
  have e1 : (lexRankVec a * 2 ^ M + lexRankVec b) / 2 ^ M = lexRankVec a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hb, zero_add]
  have e2 : (lexRankVec a' * 2 ^ M + lexRankVec b') / 2 ^ M = lexRankVec a' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hb', zero_add]
  have ha : lexRankVec a = lexRankVec a' := by rw [← e1, ← e2, h]
  refine ⟨lexRankVec_inj _ _ ha, lexRankVec_inj _ _ ?_⟩
  rw [ha] at h
  omega

private lemma repSet_unique {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (ab ab' : F2Vec M × F2Vec M)
    (hab : ab ∈ repSet HX HZ) (hab' : ab' ∈ repSet HX HZ)
    (h1 : HZ *ᵥ ab.1 = HZ *ᵥ ab'.1) (h2 : HX *ᵥ ab.2 = HX *ᵥ ab'.2) : ab = ab' := by
  unfold repSet at hab hab'
  rw [Finset.mem_filter] at hab hab'
  have c1 := hab.2 ab'.1 ab'.2 h1.symm h2.symm
  have c2 := hab'.2 ab.1 ab.2 h1 h2
  have hlex : lexRank ab.1 ab.2 = lexRank ab'.1 ab'.2 := by omega
  obtain ⟨e1, e2⟩ := lexRank_inj _ _ _ _ hlex
  exact Prod.ext e1 e2

end Rank

private lemma card_zero_eq {n : ℕ} (x : F2Vec n) :
    ((Finset.univ.filter fun i => x i = 0).card : ℝ) = n - hw x := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at h
  unfold hw
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

private lemma distCode_attained {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : F2Vec n) :
    ∃ y, H *ᵥ y = 0 ∧ hamming x y = distCode H x := by
  have hne : ((fun y => hamming x y) '' kerCode H).Nonempty :=
    ⟨hamming x 0, 0, by simp [kerCode], rfl⟩
  obtain ⟨y, hy, hyd⟩ := Nat.sInf_mem hne
  exact ⟨y, hy, hyd⟩

private lemma hamming_eq_hw_add {n : ℕ} (x y : F2Vec n) : hamming x y = hw (x + y) := by
  unfold hamming
  congr 1
  funext i
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

private lemma pauliWt_le {n : ℕ} (a b : F2Vec n) : pauliWt a b ≤ hw a + hw b := by
  unfold pauliWt hw
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

private lemma wtCent_le {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (a b : F2Vec M) :
    wtCent HX HZ a b ≤ distCode HZ a + distCode HX b := by
  obtain ⟨ya, hya, hdA⟩ := distCode_attained HZ a
  obtain ⟨yb, hyb, hdB⟩ := distCode_attained HX b
  have hmem : pauliWt (a + ya) (b + yb) ∈
      {k | ∃ a' b' : F2Vec M, HX *ᵥ b' = 0 ∧ HZ *ᵥ a' = 0 ∧ pauliWt (a + a') (b + b') = k} :=
    ⟨ya, yb, hyb, hya, rfl⟩
  have h1 := Nat.sInf_le hmem
  have h2 := pauliWt_le (a + ya) (b + yb)
  rw [← hamming_eq_hw_add, ← hamming_eq_hw_add, hdA, hdB] at h2
  unfold wtCent
  omega

theorem solution {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (hcX : 0 < cX) (hcZ : 0 < cZ)
    (ρ : ℝ) (hX : IsLTC HX ρ) (hZ : IsLTC HZ ρ)
    (α : F2Vec M × F2Vec M → ℂ) (η : F2Vec M × F2Vec M → QVec M)
    (hη : ∀ ab ∈ repSet HX HZ, InCode HX HZ (η ab) ∧ nsq (η ab) = 1)
    (ψ : QVec M) (hψdef : ψ = ∑ ab ∈ repSet HX HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab))
    (hψ : nsq ψ = 1) (c : ℕ) :
    stabTestAccept HX HZ c ψ ≤
      ∑ ab ∈ repSet HX HZ, ‖α ab‖ ^ 2 *
        (1 - ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ)) ^ c := by
  classical
  set S := repSet HX HZ with hS
  set φ : F2Vec M × F2Vec M → QVec M := fun ab => (pauliX ab.1 * pauliZ ab.2) *ᵥ η ab with hφ
  have hφn : ∀ ab ∈ S, nsq (φ ab) = 1 := by
    intro ab hab
    simp only [hφ]
    rw [← mulVec_mulVec, nsq_pauliX, nsq_pauliZ]
    exact (hη ab hab).2
  -- orthogonality of distinct components
  have horth : ∀ ab ∈ S, ∀ ab' ∈ S, ab ≠ ab' → qinner (φ ab) (φ ab') = 0 := by
    intro ab hab ab' hab' hne
    by_cases hX2 : HX *ᵥ ab.2 = HX *ᵥ ab'.2
    · have hZ1 : HZ *ᵥ ab.1 ≠ HZ *ᵥ ab'.1 := fun h => hne (repSet_unique HX HZ ab ab' hab hab' h hX2)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hZ1
      have e1 := eig_Z HX HZ ab.1 ab.2 (η ab) (hη ab hab).1 k
      have e2 := eig_Z HX HZ ab'.1 ab'.2 (η ab') (hη ab' hab').1 k
      have key := qinner_pauliZ (HZ k) (φ ab) (φ ab')
      simp only [hφ] at key
      rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
      have hs := sgn_ne hk
      have : (sgn ((HZ *ᵥ ab.1) k) - sgn ((HZ *ᵥ ab'.1) k)) * qinner (φ ab) (φ ab') = 0 := by
        simp only [hφ]; rw [sub_mul, key, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hX2
      have e1 := eig_X HX HZ ab.1 ab.2 (η ab) (hη ab hab).1 k
      have e2 := eig_X HX HZ ab'.1 ab'.2 (η ab') (hη ab' hab').1 k
      have key := qinner_pauliX (HX k) (φ ab) (φ ab')
      simp only [hφ] at key
      rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
      have hs := sgn_ne hk
      have : (sgn ((HX *ᵥ ab.2) k) - sgn ((HX *ᵥ ab'.2) k)) * qinner (φ ab) (φ ab') = 0 := by
        simp only [hφ]; rw [sub_mul, key, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)
  -- the product of check projectors on a component
  have hprod : ∀ s : Fin c → Fin cX ⊕ Fin cZ, ∀ ab ∈ S,
      ((List.ofFn fun j => checkProj HX HZ (s j)).reverse.prod) *ᵥ φ ab =
        (((∏ j, passR HX HZ ab (s j) : ℝ)) : ℂ) • φ ab := by
    intro s ab hab
    rw [show (List.ofFn fun j => checkProj HX HZ (s j)) = (List.ofFn s).map (checkProj HX HZ) by
      rw [List.map_ofFn]; rfl, ← List.map_reverse,
      list_map_prod_mulVec (checkProj HX HZ) (fun σ => ((passR HX HZ ab σ : ℝ) : ℂ)) (φ ab)
        (fun σ => checkProj_eig HX HZ ab (η ab) (hη ab hab).1 σ)]
    congr 1
    rw [List.map_reverse, List.prod_reverse, List.map_ofFn, List.prod_ofFn]
    push_cast
    rfl
  -- products of pass indicators are idempotent
  have hidem : ∀ ab (s : Fin c → Fin cX ⊕ Fin cZ),
      (∏ j, passR HX HZ ab (s j)) ^ 2 = ∏ j, passR HX HZ ab (s j) := by
    intro ab s
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rcases passR_mem HX HZ ab (s j) with h | h <;> rw [h] <;> norm_num
  -- value of each term
  have hterm : ∀ s : Fin c → Fin cX ⊕ Fin cZ,
      nsq (((List.ofFn fun j => checkProj HX HZ (s j)).reverse.prod) *ᵥ ψ) =
        ∑ ab ∈ S, ‖α ab‖ ^ 2 * ∏ j, passR HX HZ ab (s j) := by
    intro s
    rw [hψdef, mulVec_sum]
    have : ∀ ab ∈ S, ((List.ofFn fun j => checkProj HX HZ (s j)).reverse.prod) *ᵥ (α ab • φ ab) =
        (α ab * (((∏ j, passR HX HZ ab (s j) : ℝ)) : ℂ)) • φ ab := by
      intro ab hab
      rw [mulVec_smul, hprod s ab hab, smul_smul]
    rw [Finset.sum_congr rfl this, nsq_orth_sum S _ φ horth]
    refine Finset.sum_congr rfl (fun ab hab => ?_)
    rw [hφn ab hab, mul_one, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      hidem]
  -- the one-round acceptance probability of a component
  set p : F2Vec M × F2Vec M → ℝ := fun ab => ∑ σ, checkWeight σ * passR HX HZ ab σ with hp
  have hp_eq : ∀ ab, p ab = 1 - (hw (HX *ᵥ ab.2) : ℝ) / (2 * cX) - (hw (HZ *ᵥ ab.1) : ℝ) / (2 * cZ) := by
    intro ab
    simp only [hp, Fintype.sum_sum_type, checkWeight, passR, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero,
      add_zero, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_zero_eq, card_zero_eq]
    have hcX' : (0 : ℝ) < cX := by exact_mod_cast hcX
    have hcZ' : (0 : ℝ) < cZ := by exact_mod_cast hcZ
    field_simp
    ring
  have hp0 : ∀ ab, 0 ≤ p ab := fun ab => Finset.sum_nonneg (fun σ _ => by
    rcases passR_mem HX HZ ab σ with h | h <;> rw [h]
    · simp
    · cases σ <;> simp [checkWeight] <;> positivity)
  have hp_le : ∀ ab, p ab ≤ 1 - ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ) := by
    intro ab
    rw [hp_eq]
    have hcX' : (0 : ℝ) < cX := by exact_mod_cast hcX
    have hcZ' : (0 : ℝ) < cZ := by exact_mod_cast hcZ
    have hwX : (0 : ℝ) ≤ (hw (HX *ᵥ ab.2) : ℝ) / (2 * cX) := by positivity
    have hwZ : (0 : ℝ) ≤ (hw (HZ *ᵥ ab.1) : ℝ) / (2 * cZ) := by positivity
    have hwc : (wtCent HX HZ ab.1 ab.2 : ℝ) ≤ distCode HZ ab.1 + distCode HX ab.2 := by
      exact_mod_cast wtCent_le HX HZ ab.1 ab.2
    have hw0 : (0 : ℝ) ≤ wtCent HX HZ ab.1 ab.2 := Nat.cast_nonneg _
    rcases le_or_gt 0 ρ with hρ | hρ
    · have h1 := hX ab.2
      have h2 := hZ ab.1
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have hk : 0 ≤ ρ / (2 * M) := by positivity
      have e1 : ρ * (distCode HX ab.2 : ℝ) / M / 2 ≤ (hw (HX *ᵥ ab.2) : ℝ) / (2 * cX) := by
        calc ρ * (distCode HX ab.2 : ℝ) / M / 2 ≤ (hw (HX *ᵥ ab.2) : ℝ) / cX / 2 :=
              div_le_div_of_nonneg_right h1 (by norm_num)
          _ = (hw (HX *ᵥ ab.2) : ℝ) / (2 * cX) := by rw [div_div, mul_comm]
      have e2 : ρ * (distCode HZ ab.1 : ℝ) / M / 2 ≤ (hw (HZ *ᵥ ab.1) : ℝ) / (2 * cZ) := by
        calc ρ * (distCode HZ ab.1 : ℝ) / M / 2 ≤ (hw (HZ *ᵥ ab.1) : ℝ) / cZ / 2 :=
              div_le_div_of_nonneg_right h2 (by norm_num)
          _ = (hw (HZ *ᵥ ab.1) : ℝ) / (2 * cZ) := by rw [div_div, mul_comm]
      have e3 : ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ) ≤
          ρ * (distCode HX ab.2 : ℝ) / M / 2 + ρ * (distCode HZ ab.1 : ℝ) / M / 2 := by
        have : ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ) ≤
            ρ / (2 * M) * ((distCode HZ ab.1 : ℝ) + distCode HX ab.2) :=
          mul_le_mul_of_nonneg_left hwc hk
        have e : ρ / (2 * M) * ((distCode HZ ab.1 : ℝ) + distCode HX ab.2) =
            ρ * (distCode HX ab.2 : ℝ) / M / 2 + ρ * (distCode HZ ab.1 : ℝ) / M / 2 := by
          rw [div_div, div_div, mul_comm (M : ℝ) 2]; ring
        linarith
      linarith
    · have hk : ρ / (2 * M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hρ.le (by positivity)
      have : ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk hw0
      linarith
  -- assemble
  unfold stabTestAccept
  simp_rw [hterm]
  calc ∑ s : Fin c → Fin cX ⊕ Fin cZ, (∏ j, checkWeight (s j)) *
        ∑ ab ∈ S, ‖α ab‖ ^ 2 * ∏ j, passR HX HZ ab (s j)
      = ∑ ab ∈ S, ‖α ab‖ ^ 2 * p ab ^ c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ab _ => ?_)
        have : p ab ^ c = ∑ s : Fin c → Fin cX ⊕ Fin cZ,
            ∏ j, (checkWeight (s j) * passR HX HZ ab (s j)) := by
          rw [hp, ← Fintype.prod_sum (fun _ : Fin c => fun σ => checkWeight σ * passR HX HZ ab σ),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [this, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.prod_mul_distrib]
        ring
    _ ≤ ∑ ab ∈ S, ‖α ab‖ ^ 2 * (1 - ρ / (2 * M) * (wtCent HX HZ ab.1 ab.2 : ℝ)) ^ c := by
        refine Finset.sum_le_sum (fun ab _ => ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp0 ab) (hp_le ab) c) (by positivity)
