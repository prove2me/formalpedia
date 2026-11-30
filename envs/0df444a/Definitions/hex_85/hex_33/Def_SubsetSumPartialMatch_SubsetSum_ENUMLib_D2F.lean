-- Prove2me | Definitions.hex_85.hex_33.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_D2F
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_D2F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:04:48.424307+00:00
-- url     : https://prove2.me/theorems/853392e3-3f3a-48ec-a960-e5ec6c20f4a1
-- title:
--   ENUM library D2F: the digit loop of a half-list key
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. Specification and cost of the digit loop: starting from a code $c$ in base $b\in\{2,3\}$, it adds $\sum_{j<\ell}\mathrm{val}(d_j)\,z_{s+j}$ to the key register, where $d_j$ is the $j$-th base-$b$ digit of $c$ and $\mathrm{val}(d)\in\{-1,0,1\}$. It also counts the nonzero digits, stores the digit values in a frame, and leaves $\lfloor c/b^{\ell}\rfloor$. The cost is $(\ell+1)\cdot 18\,U$.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_ff.hex_57.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_D
namespace SubsetSumPartialMatch.SubsetSum
namespace VM
section DL
variable {K Wb : ℕ} {low : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem Sem_dl (base c len st mult off OF ZT V Zmax : ℕ) (key0 nnz0 : ℤ) (σ : St)
    (hb : base = 2 ∨ base = 3) (hm : mult ≤ 1) (hOF : 2 ≤ OF) (hOFK : OF < K) (hZTK : ZT < K)
    (hOFZ : OF ≠ ZT) (hZT1 : ZT ≠ 1)
    (hZ : ∀ i, |σ ZT i| ≤ Zmax) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : c + st + len + off + OF + ZT + Zmax + 4 + |key0| + |nnz0| + len * Zmax + len ≤ V)
    (h60 : σ 1 60 = base) (h61 : σ 1 61 = len) (h62 : σ 1 62 = 0) (h11 : σ 1 11 = 1)
    (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h63 : σ 1 63 = st) (h64 : σ 1 64 = c)
    (h65 : σ 1 65 = mult) (h66 : σ 1 66 = off) (h67 : σ 1 67 = OF) (h76 : σ 1 76 = ZT)
    (h68 : σ 1 68 = key0) (h69 : σ 1 69 = nnz0) :
    Sem K Wb low dlS σ (fun σ' =>
      σ' 1 68 = key0 + ∑ j ∈ Finset.range len, val (dig base c j) * σ ZT (st + j) ∧
      σ' 1 69 = nnz0 + mult * ∑ j ∈ Finset.range len, (nzd (dig base c j) : ℤ) ∧
      σ' 1 64 = ((c / base ^ len : ℕ) : ℤ) ∧
      (∀ t i, t ≠ 1 → σ' t i = if t = OF ∧ off + st ≤ i ∧ i < off + st + len then
        val (dig base c (i - (off + st))) else σ t i) ∧
      (∀ r, r ∉ dlScr → σ' 1 r = σ 1 r))
      ((len + 1) * (15 * U K Wb + 3 * U K Wb)) := by
  have hbpos : 0 < base := by omega
  have hb3 : base ≤ 3 := by omega
  have ha1 := abs_nonneg key0
  have ha2 := abs_nonneg nnz0
  have ha3 : (0 : ℤ) ≤ (len : ℤ) * Zmax := by positivity
  have hV1 : c + st + len + off + OF + ZT + Zmax + 4 ≤ V := by
    have : ((c + st + len + off + OF + ZT + Zmax + 4 : ℕ) : ℤ) ≤ V := by push_cast; linarith
    exact_mod_cast this
  have hVk : |key0| + len * Zmax ≤ V := by linarith
  have hVn : |nnz0| + len ≤ V := by linarith
  let J : ℕ → St → Prop := fun k x =>
    x 1 64 = ((c / base ^ k : ℕ) : ℤ) ∧
    x 1 68 = key0 + ∑ j ∈ Finset.range k, val (dig base c j) * σ ZT (st + j) ∧
    x 1 69 = nnz0 + mult * ∑ j ∈ Finset.range k, (nzd (dig base c j) : ℤ) ∧
    (∀ t i, t ≠ 1 → x t i = if t = OF ∧ off + st ≤ i ∧ i < off + st + k then
        val (dig base c (i - (off + st))) else σ t i) ∧
    (∀ r, r ∉ [61, 62, 64, 68, 69, 70, 71, 72, 73, 74, 75] → x 1 r = σ 1 r)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.ops dlBody) len 0 le_rfl J (15 * U K Wb)
    (by have := U_nonneg (K := K) Wb; positivity) σ _ ?hJ ?h0 h61 h62 h11
    (wlV hVW (by simp; omega)) (wlV hVW (by simp; omega)) (wlV hVW (by simp; omega)) ?hbody ?hexit)
    (by norm_num)
  case hJ =>
    rintro k x v w ⟨j1, j2, j3, j4, j5⟩
    refine ⟨by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j1,
      by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j2,
      by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j3,
      fun t i ht => by rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact j4 t i ht,
      fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [vupd_reg_ne _ _ _ _ hr.1, vupd_reg_ne _ _ _ _ hr.2.1]
    exact j5 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.2.2.2.2])
  case h0 =>
    refine ⟨by rw [h64]; simp, by simp [h68], by simp [h69], fun t i _ => ?_, fun r _ => rfl⟩
    rw [if_neg (by omega)]
  case hexit =>
    rintro x ⟨j1, j2, j3, j4, j5⟩ _ _ _
    exact ⟨j2, j3, j1, j4, fun r hr => j5 r (by simpa [dlScr] using hr)⟩
  case hbody =>
    rintro k x hk ⟨j1, j2, j3, j4, j5⟩ hri hrc hone
    have rr : ∀ r, r ∉ [61, 62, 64, 68, 69, 70, 71, 72, 73, 74, 75] → x 1 r = σ 1 r := j5
    have r60 : x 1 60 = base := by rw [rr 60 (by decide), h60]
    have r63 : x 1 63 = st := by rw [rr 63 (by decide), h63]
    have r65 : x 1 65 = mult := by rw [rr 65 (by decide), h65]
    have r66 : x 1 66 = off := by rw [rr 66 (by decide), h66]
    have r67 : x 1 67 = OF := by rw [rr 67 (by decide), h67]
    have r76 : x 1 76 = ZT := by rw [rr 76 (by decide), h76]
    have r12 : x 1 12 = 2 := by rw [rr 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [rr 13 (by decide), h13]
    have r62 : x 1 62 = k := by rw [hri]; simp
    have hZx : ∀ i, x ZT i = σ ZT i := fun i => by
      rw [j4 ZT i hZT1, if_neg (fun h => hOFZ h.1.symm)]
    have hdlt : dig base c k < base := dig_lt base c k hbpos
    have hmod : ((c / base ^ k : ℕ) : ℤ) % (base : ℤ) = (dig base c k : ℤ) := by
      rw [dig]; push_cast; rfl
    have hdiv : ((c / base ^ k : ℕ) : ℤ) / (base : ℤ) = ((c / base ^ (k + 1) : ℕ) : ℤ) := by
      rw [div_pow_succ']; push_cast; rfl
    have hcqc : c / base ^ k ≤ c := Nat.div_le_self _ _
    generalize c / base ^ k = cq at hmod hdiv hcqc j1
    generalize hd : dig base c k = d at hdlt hmod
    have hkl : k + 1 ≤ len := hk
    have hd3 : d < 3 := by omega
    have hst : ((st : ℤ) + k).toNat = st + k := by omega
    have hoff : ((off : ℤ) + ((st : ℤ) + k)).toNat = off + st + k := by omega
    have hz := hZ (st + k)
    have hv : |(d : ℤ) - d / 2 * 3| ≤ 1 := by interval_cases d <;> norm_num
    have hvz := abs_val_mul_le d hd3 (σ ZT (st + k)) Zmax hz
    have hkey : |x 1 68| ≤ |key0| + k * Zmax := by
      rw [j2]; exact key_abs_bound base c k st (σ ZT) Zmax hbpos hb3 hZ key0
    have hnnz : |x 1 69| ≤ |nnz0| + k := by
      rw [j3]; exact nnz_abs_bound base c k mult hbpos hb3 hm nnz0
    have hW2 : 2 ≤ Wb := two_le_Wb hVW (by omega)
    have hzx : x ZT (((st : ℤ) + k).toNat) = σ ZT (st + k) := by rw [hst, hZx]
    refine ⟨by simp [Op.regs, dlBody], ?_, ?_, by norm_num [dlBody]⟩
    · simp only [dlBody, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [r60, r63, r65, r66, r67, r76, r12, r13, r62, j1, hone, hZT1, hmod]
      rw [hzx]
      repeat' apply And.intro
      all_goals try first
        | omega
        | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
        | (apply wlV hVW; linarith)
        | (apply wlV hVW; refine le_trans hnnz ?_; push_cast; linarith)
      · apply wlV hVW; refine le_trans hkey ?_
        have h1 : k * Zmax ≤ len * Zmax := Nat.mul_le_mul_right Zmax (Nat.le_of_succ_le hkl)
        have h2 : ((k * Zmax : ℕ) : ℤ) ≤ ((len * Zmax : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2; linarith only [h2, hVk]
      apply wlV hVW
      have hm1 : (mult : ℤ) ≤ 1 := by exact_mod_cast hm
      have h0 : (0 : ℤ) ≤ ((d : ℤ) + 1) / 2 := by omega
      have h1 : ((d : ℤ) + 1) / 2 ≤ 1 := by omega
      rw [abs_of_nonneg (mul_nonneg h0 (Int.natCast_nonneg _))]
      have h3 := mul_le_mul h1 hm1 (Int.natCast_nonneg _) zero_le_one
      have h4 : (4 : ℤ) ≤ V := by exact_mod_cast (le_trans (Nat.le_add_left 4 _) hV1)
      linarith only [h3, h4]
    · obtain ⟨y64, y68, y69, yreg, yfr⟩ := dl_run low x base cq d st k mult off OF ZT _ _
        (by omega) hZT1 r60 r63 r65 r66 r67 r76 r12 r13 r62 j1 hone rfl rfl hmod
      refine ⟨⟨by rw [y64, hdiv], ?_, ?_, fun t i ht => ?_, fun r hr => ?_⟩,
        yreg 62 (by decide), yreg 61 (by decide), by rw [yreg 11 (by decide), hone]⟩
      · rw [y68, j2, Finset.sum_range_succ, hZx, ← hd]; ring
      · rw [y69, j3, Finset.sum_range_succ, ← hd]; ring
      · rw [yfr t i ht, j4 t i ht]
        by_cases h : t = OF ∧ i = off + st + k
        · rw [if_pos h, if_pos ⟨h.1, by omega, by omega⟩, ← hd]
          congr 2; omega
        · rw [if_neg h]
          by_cases h2 : t = OF ∧ off + st ≤ i ∧ i < off + st + k
          · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, by omega⟩]
          · rw [if_neg h2, if_neg (fun h3 => by
              by_cases hi : i = off + st + k
              · exact h ⟨h3.1, hi⟩
              · exact h2 ⟨h3.1, h3.2.1, by omega⟩)]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [yreg r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2.2.2])]
        exact j5 r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2.2.1,
          hr.2.2.2.2.2.2.2.2.2.2])

end DL

end VM
end SubsetSumPartialMatch.SubsetSum


