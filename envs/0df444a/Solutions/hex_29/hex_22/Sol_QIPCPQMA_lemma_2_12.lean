-- Prove2me | solution 1 for QIPCPQMA.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:43:44.312003+00:00
-- url     : https://prove2.me/submissions/b316af38-c761-4ac7-a41a-250dcc7a3195

import Definitions.hex_ac.hex_95.Def_QIPCPQMA_CSS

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


section Dual

private lemma dot_single {n : ℕ} (c : F2Vec n) (k : Fin n) : c ⬝ᵥ Pi.single k 1 = c k := by
  simp [dotProduct, Pi.single_apply]

private lemma dot_single_left {n : ℕ} (c : F2Vec n) (k : Fin n) : Pi.single k 1 ⬝ᵥ c = c k := by
  rw [dotProduct_comm, dot_single]

/-- Duality over `𝔽₂`: a vector outside the column space of `H` is detected by a vector of the
left kernel. -/
private lemma exists_dual_vec {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : F2Vec m)
    (hs : ∀ b, H *ᵥ b ≠ s) : ∃ c : F2Vec m, Hᵀ *ᵥ c = 0 ∧ c ⬝ᵥ s = 1 := by
  have hnot : s ∉ LinearMap.range (Matrix.mulVecLin H) := by
    rintro ⟨b, hb⟩; exact hs b hb
  obtain ⟨f, hfs, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  set c : F2Vec m := fun k => f (Pi.single k 1) with hc
  have hfc : ∀ x : F2Vec m, f x = c ⬝ᵥ x := by
    intro x
    have hx : x = ∑ k, x k • (Pi.single k 1 : F2Vec m) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, hc]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  refine ⟨c, ?_, ?_⟩
  · funext j
    have hmem : f (H *ᵥ Pi.single j 1) = 0 := by
      have : H *ᵥ Pi.single j 1 ∈ LinearMap.range (Matrix.mulVecLin H) := ⟨_, rfl⟩
      have h2 : f (H *ᵥ Pi.single j 1) ∈ (LinearMap.range (Matrix.mulVecLin H)).map f :=
        Submodule.mem_map_of_mem this
      rw [hf] at h2
      exact (Submodule.mem_bot _).mp h2
    rw [hfc, dotProduct_mulVec] at hmem
    simp only [Pi.zero_apply]
    rw [← hmem, dot_single]
    simp [vecMul, mulVec, dotProduct, transpose_apply, mul_comm]
  · rw [← hfc]
    rcases zmod2_cases (f s) with h | h
    · exact absurd h hfs
    · exact h

end Dual

section Proj

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

/-- The syndrome component of `v` for the syndrome pair `(sX, sZ)`. -/
private noncomputable def Qs (sX : F2Vec cX) (sZ : F2Vec cZ) (v : QVec M) : QVec M :=
  fun y => if HZ *ᵥ y = sZ then
    (1 / 2 ^ cX : ℂ) * ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) else 0

private lemma char_sum {n : ℕ} (c : F2Vec n) :
    ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = if c = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with hc
  · subst hc
    simp only [zero_dotProduct, sgn_zero', Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra h; push_neg at h; exact hc (funext h)
    have hk1 : c k = 1 := (zmod2_cases (c k)).resolve_left hk
    have key : ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = ∑ s : F2Vec n, -sgn (c ⬝ᵥ s) := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single k 1)) _ _ (fun s => ?_)
      simp only [Equiv.coe_addRight]
      rw [dotProduct_add, dot_single, hk1, sgn_add, sgn_one']; ring
    rw [Finset.sum_neg_distrib] at key
    have : (2 : ℂ) * ∑ s : F2Vec n, sgn (c ⬝ᵥ s) = 0 := by linear_combination key
    simpa using this

private lemma sum_ite_syn {n : ℕ} (z : F2Vec n) (X : ℂ) :
    (∑ s : F2Vec n, if z = s then X else 0) = X := by
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_Qs (v : QVec M) (y : F2Vec M) :
    ∑ sX : F2Vec cX, ∑ sZ : F2Vec cZ, Qs HX HZ sX sZ v y = v y := by
  simp only [Qs]
  simp_rw [sum_ite_syn]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  simp_rw [char_sum]
  rw [Finset.sum_eq_single 0]
  · simp only [if_true, mulVec_zero, add_zero]
    field_simp
  · intro c _ hc; simp [hc]
  · simp

private lemma css_HZ_HXt (hcss : IsCSS HX HZ) (c : F2Vec cX) : HZ *ᵥ (HXᵀ *ᵥ c) = 0 := by
  have h : HZ * HXᵀ = 0 := by
    have := congrArg Matrix.transpose hcss
    rw [transpose_mul, transpose_transpose, transpose_zero] at this
    exact this
  rw [mulVec_mulVec, h, zero_mulVec]

private lemma HXt_single (k : Fin cX) : HXᵀ *ᵥ (Pi.single k 1 : F2Vec cX) = HX k := by
  rw [mulVec_single_one]
  funext i
  rfl

private lemma css_HZ_HX (hcss : IsCSS HX HZ) (k : Fin cX) : HZ *ᵥ HX k = 0 := by
  rw [← HXt_single HX k, css_HZ_HXt HX HZ hcss]

private lemma Qs_zero_Z (sX : F2Vec cX) (sZ : F2Vec cZ) (h : ∀ a, HZ *ᵥ a ≠ sZ) (v : QVec M) :
    Qs HX HZ sX sZ v = 0 := by
  funext y
  simp [Qs, h y]

private lemma Qs_zero_X (sX : F2Vec cX) (sZ : F2Vec cZ) (h : ∀ b, HX *ᵥ b ≠ sX) (v : QVec M) :
    Qs HX HZ sX sZ v = 0 := by
  obtain ⟨c0, hc0, hc0s⟩ := exists_dual_vec HX sX h
  funext y
  simp only [Qs, Pi.zero_apply]
  split_ifs
  · have key : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) =
        ∑ c : F2Vec cX, -(sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c)) := by
      refine Fintype.sum_equiv (Equiv.addRight c0) _ _ (fun c => ?_)
      simp only [Equiv.coe_addRight]
      rw [add_dotProduct, hc0s, sgn_add, sgn_one', mulVec_add, hc0, add_zero]; ring
    rw [Finset.sum_neg_distrib] at key
    have : (2 : ℂ) * ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) = 0 := by
      linear_combination key
    have h2 : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (y + HXᵀ *ᵥ c) = 0 := by simpa using this
    rw [h2, mul_zero]
  · rfl

private lemma Qs_shift (hcss : IsCSS HX HZ) (sX : F2Vec cX) (sZ : F2Vec cZ) (v : QVec M)
    (z : F2Vec M) (k : Fin cX) :
    Qs HX HZ sX sZ v (z + HX k) = sgn (sX k) * Qs HX HZ sX sZ v z := by
  simp only [Qs]
  rw [mulVec_add, css_HZ_HX HX HZ hcss k, add_zero]
  split_ifs
  · have key : ∑ c : F2Vec cX, sgn (c ⬝ᵥ sX) * v (z + HX k + HXᵀ *ᵥ c) =
        ∑ c : F2Vec cX, sgn (sX k) * (sgn (c ⬝ᵥ sX) * v (z + HXᵀ *ᵥ c)) := by
      refine Fintype.sum_equiv (Equiv.addRight (Pi.single k 1)) _ _ (fun c => ?_)
      simp only [Equiv.coe_addRight]
      rw [add_dotProduct, dot_single_left, sgn_add, mulVec_add, HXt_single,
        show z + (HXᵀ *ᵥ c + HX k) = z + HX k + HXᵀ *ᵥ c by abel]
      have := sgn_mul_self (sX k)
      linear_combination (-(sgn (c ⬝ᵥ sX) * v (z + HX k + HXᵀ *ᵥ c))) * this
    rw [key, ← Finset.mul_sum]; ring
  · simp

end Proj

section Build

variable {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2)) (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2))

private lemma ZX_apply (a b : F2Vec M) (w : QVec M) (y : F2Vec M) :
    ((pauliZ b * pauliX a) *ᵥ w) y = sgn (b ⬝ᵥ y) * w (y + a) := by
  rw [← mulVec_mulVec, pauliZ_mulVec, pauliX_mulVec]

/-- The codeword part of a syndrome component. -/
private lemma inCode_of_Qs (hcss : IsCSS HX HZ) (a b : F2Vec M) (v : QVec M) :
    InCode HX HZ ((pauliZ b * pauliX a) *ᵥ Qs HX HZ (HX *ᵥ b) (HZ *ᵥ a) v) := by
  constructor
  · intro k
    funext y
    rw [pauliX_mulVec, ZX_apply, ZX_apply, show y + HX k + a = (y + a) + HX k by abel,
      Qs_shift HX HZ hcss, dotProduct_add, sgn_add]
    have h2 : b ⬝ᵥ HX k = (HX *ᵥ b) k := by rw [dotProduct_comm]; rfl
    rw [h2]
    have := sgn_mul_self ((HX *ᵥ b) k)
    linear_combination (sgn (b ⬝ᵥ y) * Qs HX HZ (HX *ᵥ b) (HZ *ᵥ a) v (y + a)) * this
  · intro k
    funext y
    rw [pauliZ_mulVec, ZX_apply]
    by_cases hq : Qs HX HZ (HX *ᵥ b) (HZ *ᵥ a) v (y + a) = 0
    · rw [hq]; ring
    · have hsyn : HZ *ᵥ (y + a) = HZ *ᵥ a := by
        by_contra hne
        apply hq
        simp [Qs, hne]
      have hy : HZ *ᵥ y = 0 := by
        rw [mulVec_add] at hsyn
        have := congrArg (· + HZ *ᵥ a) hsyn
        simp only [add_assoc, F2_add_self, add_zero] at this
        exact this
      have h0 : HZ k ⬝ᵥ y = 0 := by
        have := congrFun hy k
        simpa [mulVec] using this
      rw [h0, sgn_zero', one_mul]

private lemma XZ_ZX (a b : F2Vec M) (w : QVec M) :
    (pauliX a * pauliZ b) *ᵥ ((pauliZ b * pauliX a) *ᵥ w) = w := by
  funext y
  rw [phi_apply, ZX_apply, add_assoc, F2_add_self, add_zero, ← mul_assoc, sgn_mul_self, one_mul]

private lemma exists_rep (a0 b0 : F2Vec M) :
    ∃ ab ∈ repSet HX HZ, HZ *ᵥ ab.1 = HZ *ᵥ a0 ∧ HX *ᵥ ab.2 = HX *ᵥ b0 := by
  classical
  set T := Finset.univ.filter
    (fun ab : F2Vec M × F2Vec M => HZ *ᵥ ab.1 = HZ *ᵥ a0 ∧ HX *ᵥ ab.2 = HX *ᵥ b0) with hT
  have hne : T.Nonempty := ⟨(a0, b0), by simp [hT]⟩
  obtain ⟨ab, habT, hmin⟩ := Finset.exists_min_image T
    (fun ab : F2Vec M × F2Vec M => toLex (pauliWt ab.1 ab.2, lexRank ab.1 ab.2)) hne
  simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at habT
  refine ⟨ab, ?_, habT⟩
  unfold repSet
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun a' b' h1 h2 => ?_⟩
  have hmem : (a', b') ∈ T := by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1.trans habT.1, h2.trans habT.2⟩
  have := hmin (a', b') hmem
  rw [Prod.Lex.toLex_le_toLex] at this
  rcases this with h | ⟨h, h'⟩
  · left; exact h
  · right; exact ⟨h, h'⟩

/-- A unit codeword: the normalized indicator of the row space of `H_X`. -/
private lemma exists_unit_codeword (hcss : IsCSS HX HZ) :
    ∃ u : QVec M, InCode HX HZ u ∧ nsq u = 1 := by
  classical
  set R := Finset.univ.image (fun c : F2Vec cX => HXᵀ *ᵥ c) with hR
  have h0R : (0 : F2Vec M) ∈ R := by
    simp only [hR, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨0, mulVec_zero _⟩
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0R⟩
  have hshift : ∀ (y : F2Vec M) (k : Fin cX), (y + HX k ∈ R ↔ y ∈ R) := by
    intro y k
    simp only [hR, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c + Pi.single k 1, ?_⟩
      rw [mulVec_add, HXt_single, hc, add_assoc, F2_add_self, add_zero]
    · rintro ⟨c, hc⟩
      refine ⟨c + Pi.single k 1, ?_⟩
      rw [mulVec_add, HXt_single, hc]
  set u : QVec M := fun y => if y ∈ R then ((Real.sqrt R.card)⁻¹ : ℝ) else 0 with hu
  refine ⟨u, ⟨fun k => ?_, fun k => ?_⟩, ?_⟩
  · funext y
    rw [pauliX_mulVec]
    simp only [hu, hshift]
  · funext y
    rw [pauliZ_mulVec]
    by_cases hy : y ∈ R
    · have hy' := hy
      simp only [hR, Finset.mem_image, Finset.mem_univ, true_and] at hy'
      obtain ⟨c, rfl⟩ := hy'
      have h0 : HZ k ⬝ᵥ (HXᵀ *ᵥ c) = 0 := by
        have := congrFun (css_HZ_HXt HX HZ hcss c) k
        simpa [mulVec] using this
      rw [h0, sgn_zero', one_mul]
    · simp only [hu, hy, if_false, mul_zero]
  · simp only [nsq, hu]
    rw [show (∑ y : F2Vec M, ‖(if y ∈ R then (((Real.sqrt R.card)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2) =
        ∑ y ∈ R, ((Real.sqrt R.card)⁻¹) ^ 2 by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ R)]
      rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun y => y ∉ R)) (fun y hy => by
        simp only [Finset.mem_filter] at hy; simp [hy.2]), add_zero]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl (fun y hy => ?_)
      simp [hy, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]]
    rw [Finset.sum_const, nsmul_eq_mul, inv_pow, Real.sq_sqrt hRpos.le]
    field_simp

end Build

private lemma nsq_nonneg' {M : ℕ} (v : QVec M) : 0 ≤ nsq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma nsq_eq_zero' {M : ℕ} {v : QVec M} (h : nsq v = 0) : v = 0 := by
  funext y
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖v i‖)).mp h y (Finset.mem_univ y)
  simpa using this

private lemma nsq_smul' {M : ℕ} (c : ℂ) (v : QVec M) : nsq (c • v) = ‖c‖ ^ 2 * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma inCode_smul {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (c : ℂ) {v : QVec M} (hv : InCode HX HZ v) :
    InCode HX HZ (c • v) :=
  ⟨fun k => by rw [mulVec_smul, hv.1 k], fun k => by rw [mulVec_smul, hv.2 k]⟩

theorem solution {cX cZ M : ℕ} (HX : Matrix (Fin cX) (Fin M) (ZMod 2))
    (HZ : Matrix (Fin cZ) (Fin M) (ZMod 2)) (hcss : IsCSS HX HZ) (ψ : QVec M)
    (hψ : nsq ψ = 1) :
    ∃ (α : F2Vec M × F2Vec M → ℂ) (η : F2Vec M × F2Vec M → QVec M),
      (∀ ab ∈ repSet HX HZ, InCode HX HZ (η ab) ∧ nsq (η ab) = 1) ∧
      (∀ ab ∈ repSet HX HZ, ∀ ab' ∈ repSet HX HZ, ab ≠ ab' →
        qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab)
          ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab') = 0) ∧
      ∑ ab ∈ repSet HX HZ, ‖α ab‖ ^ 2 = 1 ∧
      ψ = ∑ ab ∈ repSet HX HZ, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) := by
  classical
  set S := repSet HX HZ with hS
  obtain ⟨u, hu, hun⟩ := exists_unit_codeword HX HZ hcss
  set Q : F2Vec M × F2Vec M → QVec M := fun ab => Qs HX HZ (HX *ᵥ ab.2) (HZ *ᵥ ab.1) ψ with hQ
  set η' : F2Vec M × F2Vec M → QVec M := fun ab => (pauliZ ab.2 * pauliX ab.1) *ᵥ Q ab with hη'
  have hη'code : ∀ ab, InCode HX HZ (η' ab) := fun ab => inCode_of_Qs HX HZ hcss ab.1 ab.2 ψ
  set nrm : F2Vec M × F2Vec M → ℝ := fun ab => Real.sqrt (nsq (η' ab)) with hnrm
  set α : F2Vec M × F2Vec M → ℂ := fun ab => ((nrm ab : ℝ) : ℂ) with hα
  set η : F2Vec M × F2Vec M → QVec M := fun ab =>
    if nsq (η' ab) = 0 then u else (((nrm ab)⁻¹ : ℝ) : ℂ) • η' ab with hη
  -- each component is recovered
  have hscale : ∀ ab, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) = Q ab := by
    intro ab
    have hrec : (pauliX ab.1 * pauliZ ab.2) *ᵥ η' ab = Q ab := XZ_ZX ab.1 ab.2 (Q ab)
    by_cases h0 : nsq (η' ab) = 0
    · have hz : η' ab = 0 := nsq_eq_zero' h0
      have hQ0 : Q ab = 0 := by rw [← hrec, hz, mulVec_zero]
      rw [hQ0]
      simp only [hα, hnrm, h0, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    · have hpos : 0 < nrm ab := Real.sqrt_pos.mpr (lt_of_le_of_ne (nsq_nonneg' _) (Ne.symm h0))
      simp only [hη, h0, if_false]
      rw [mulVec_smul, smul_smul, hrec]
      simp only [hα]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  -- properties of η
  have hηprop : ∀ ab, InCode HX HZ (η ab) ∧ nsq (η ab) = 1 := by
    intro ab
    by_cases h0 : nsq (η' ab) = 0
    · simp only [hη, h0, if_true]; exact ⟨hu, hun⟩
    · simp only [hη, h0, if_false]
      refine ⟨inCode_smul HX HZ _ (hη'code ab), ?_⟩
      have hpos : 0 < nrm ab := Real.sqrt_pos.mpr (lt_of_le_of_ne (nsq_nonneg' _) (Ne.symm h0))
      rw [nsq_smul', Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_pow]
      simp only [hnrm]
      rw [Real.sq_sqrt (nsq_nonneg' _)]
      exact inv_mul_cancel₀ h0
  -- the decomposition of ψ
  set syn : F2Vec M × F2Vec M → F2Vec cX × F2Vec cZ := fun ab => (HX *ᵥ ab.2, HZ *ᵥ ab.1) with hsyn
  have hinj : Set.InjOn syn S := by
    intro ab hab ab' hab' h
    simp only [hsyn, Prod.mk.injEq] at h
    exact repSet_unique HX HZ ab ab' hab hab' h.2 h.1
  have hdecomp : ψ = ∑ ab ∈ S, Q ab := by
    funext y
    rw [Finset.sum_apply]
    have h1 := (sum_Qs HX HZ ψ y).symm
    rw [h1, ← Fintype.sum_prod_type' (fun sX sZ => Qs HX HZ sX sZ ψ y)]
    rw [← Finset.sum_subset (Finset.subset_univ (S.image syn)) (fun p _ hp => ?_)]
    · rw [Finset.sum_image hinj]
    · by_cases hXa : ∃ b, HX *ᵥ b = p.1
      · by_cases hZa : ∃ a, HZ *ᵥ a = p.2
        · obtain ⟨b0, hb0⟩ := hXa
          obtain ⟨a0, ha0⟩ := hZa
          obtain ⟨ab, hab, h1', h2'⟩ := exists_rep HX HZ a0 b0
          exfalso; apply hp
          rw [Finset.mem_image]
          exact ⟨ab, hab, by simp only [hsyn]; rw [h1', h2', ha0, hb0]⟩
        · push_neg at hZa
          rw [Qs_zero_Z HX HZ p.1 p.2 hZa ψ]; rfl
      · push_neg at hXa
        rw [Qs_zero_X HX HZ p.1 p.2 hXa ψ]; rfl
  have hψeq : ψ = ∑ ab ∈ S, α ab • ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) := by
    rw [hdecomp]
    exact Finset.sum_congr rfl (fun ab _ => (hscale ab).symm)
  -- orthogonality
  have horth : ∀ ab ∈ S, ∀ ab' ∈ S, ab ≠ ab' →
      qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab') = 0 := by
    intro ab hab ab' hab' hne
    by_cases hX2 : HX *ᵥ ab.2 = HX *ᵥ ab'.2
    · have hZ1 : HZ *ᵥ ab.1 ≠ HZ *ᵥ ab'.1 := fun h => hne (repSet_unique HX HZ ab ab' hab hab' h hX2)
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hZ1
      have e1 := eig_Z HX HZ ab.1 ab.2 (η ab) (hηprop ab).1 k
      have e2 := eig_Z HX HZ ab'.1 ab'.2 (η ab') (hηprop ab').1 k
      have key := qinner_pauliZ (HZ k) ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab)
        ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab')
      rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
      have hs := sgn_ne hk
      have : (sgn ((HZ *ᵥ ab.1) k) - sgn ((HZ *ᵥ ab'.1) k)) *
          qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab') = 0 := by
        rw [sub_mul, key, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hX2
      have e1 := eig_X HX HZ ab.1 ab.2 (η ab) (hηprop ab).1 k
      have e2 := eig_X HX HZ ab'.1 ab'.2 (η ab') (hηprop ab').1 k
      have key := qinner_pauliX (HX k) ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab)
        ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab')
      rw [e1, e2, qinner_smul_left, qinner_smul_right, star_sgn] at key
      have hs := sgn_ne hk
      have : (sgn ((HX *ᵥ ab.2) k) - sgn ((HX *ᵥ ab'.2) k)) *
          qinner ((pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) ((pauliX ab'.1 * pauliZ ab'.2) *ᵥ η ab') = 0 := by
        rw [sub_mul, key, sub_self]
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hs)
  refine ⟨α, η, fun ab _ => hηprop ab, horth, ?_, hψeq⟩
  have h1 := nsq_orth_sum S α (fun ab => (pauliX ab.1 * pauliZ ab.2) *ᵥ η ab) horth
  rw [← hψeq, hψ] at h1
  rw [h1]
  refine Finset.sum_congr rfl (fun ab _ => ?_)
  rw [← mulVec_mulVec, nsq_pauliX, nsq_pauliZ, (hηprop ab).2, mul_one]
