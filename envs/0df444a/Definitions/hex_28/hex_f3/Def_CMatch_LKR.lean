-- Prove2me | Definitions.hex_28.hex_f3.Def_CMatch_LKR
-- name    : CMatch_LKR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:51:02.779836+00:00
-- url     : https://prove2.me/theorems/28f37a1b-0c7f-5e1a-bebb-870ce0b81c91
-- title:
--   Catalytic matching: basic macros, K-bit arithmetic, rank procedure
-- statement:
--   Implements and verifies the basic L1 macros (constants, multiplication, division, reading input and catalyst bit fields, writing bit fields), $K$-bit modular addition and multiply-accumulate on catalyst fields, and the catalytic rank and determinant-valuation procedures built on the coefficient engine. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
theorem padicValInt_emod_pow (c : ℤ) (K : ℕ) (hc : c ≠ 0) (hlt : padicValInt 2 c < K) :
    padicValInt 2 (c % (2 ^ K : ℤ)) = padicValInt 2 c := by
  generalize hv : padicValInt 2 c = v at hlt ⊢
  obtain ⟨u, hu, hcu⟩ : ∃ u : ℤ, ¬ (2 : ℤ) ∣ u ∧ c = 2 ^ v * u := by
    have hd : (2 : ℤ) ^ v ∣ c := by
      have := (padicValInt_dvd_iff (p := 2) v c).2 (Or.inr hv.ge); exact_mod_cast this
    obtain ⟨u, rfl⟩ := hd
    refine ⟨u, ?_, rfl⟩
    intro h2
    have hu0 : u ≠ 0 := by rintro rfl; simp at hc
    have : (2 : ℤ) ^ (v + 1) ∣ 2 ^ v * u := by
      rw [pow_succ]; exact mul_dvd_mul_left _ h2
    have := (padicValInt_dvd_iff (p := 2) (v + 1) (2 ^ v * u)).1 (by exact_mod_cast this)
    rcases this with h | h
    · exact hc h
    · omega
  have hK : (2 : ℤ) ^ K = 2 ^ v * 2 ^ (K - v) := by rw [← pow_add]; congr 1; omega
  have hm : c % (2 ^ K : ℤ) = 2 ^ v * (u % 2 ^ (K - v)) := by
    rw [hK, hcu, Int.mul_emod_mul_of_pos _ _ (by positivity)]
  have hodd : ¬ (2 : ℤ) ∣ u % 2 ^ (K - v) := by
    intro h; apply hu
    have h2 : (2 : ℤ) ∣ 2 ^ (K - v) := dvd_pow_self 2 (by omega)
    have := Int.emod_emod_of_dvd u h2
    rw [Int.dvd_iff_emod_eq_zero] at h ⊢; rw [← this]; exact h
  have hne : u % 2 ^ (K - v) ≠ 0 := by intro h; rw [h] at hodd; simp at hodd
  rw [hm, padicValInt.mul (by positivity) hne, padicValInt.eq_zero_of_not_dvd hodd, add_zero,
    show ((2:ℤ)^v) = ((2^v : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat]
  simp
theorem padicValInt_lt_of_abs_lt {c : ℤ} {K : ℕ} (hc : c ≠ 0) (hb : |c| < 2 ^ K) :
    padicValInt 2 c < K := by
  have hd : (2 : ℤ) ^ padicValInt 2 c ∣ c := padicValInt_dvd c
  have h1 : (2 : ℤ) ^ padicValInt 2 c ≤ |c| := Int.le_of_dvd (abs_pos.2 hc) ((dvd_abs _ _).2 hd)
  have : (2 : ℤ) ^ padicValInt 2 c < 2 ^ K := lt_of_le_of_lt h1 hb
  exact (pow_lt_pow_iff_right₀ (by norm_num)).1 this
theorem lowBitZ_eq_detVal {c : ℤ} {K : ℕ} (hb : |c| < 2 ^ K) : lowBitZ K c = detVal K c := by
  unfold lowBitZ detVal
  by_cases hc : c = 0
  · simp [hc]
  have hv := padicValInt_lt_of_abs_lt hc hb
  have hm := padicValInt_emod_pow c K hc hv
  have hne : c % (2 ^ K : ℤ) ≠ 0 := by
    intro h
    have hd := Int.dvd_of_emod_eq_zero h
    have := Int.le_of_dvd (abs_pos.2 hc) ((dvd_abs _ _).2 hd)
    omega
  rw [if_neg hne, if_neg hc, ← hm]
  have hnn : 0 ≤ c % (2 ^ K : ℤ) := Int.emod_nonneg _ (by positivity)
  conv_rhs => rw [← Int.toNat_of_nonneg hnn]
  rfl
theorem detVal_lt_iff {c : ℤ} {K : ℕ} (hb : |c| < 2 ^ K) : detVal K c < K ↔ c ≠ 0 := by
  unfold detVal
  by_cases hc : c = 0
  · simp [hc]
  · simp [hc, padicValInt_lt_of_abs_lt hc hb]
theorem detVal_neg (K : ℕ) (c : ℤ) : detVal K (-c) = detVal K c := by
  unfold detVal; simp [padicValInt]
theorem detVal_negOnePow (K N : ℕ) (c : ℤ) : detVal K ((-1) ^ N * c) = detVal K c := by
  rcases neg_one_pow_eq_or ℤ N with h | h <;> simp [h, detVal_neg]
theorem charpolyRev_coeff_dim (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) :
    A.charpolyRev.coeff N = (-1) ^ N * A.det := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, Polynomial.revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp
theorem charpolyRev_natDegree_le (N : ℕ) (A : Matrix (Fin N) (Fin N) ℤ) :
    A.charpolyRev.natDegree ≤ N := by
  rw [← Matrix.reverse_charpoly]
  calc _ ≤ A.charpoly.natDegree := Polynomial.reverse_natDegree_le _
    _ = N := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
def topNZ (p : Polynomial ℤ) (k : ℕ) : ℕ := ((Finset.range k).filter (fun j => p.coeff j ≠ 0)).sup id
theorem topNZ_zero (p : Polynomial ℤ) : topNZ p 0 = 0 := by simp [topNZ]
theorem topNZ_succ (p : Polynomial ℤ) (k : ℕ) :
    topNZ p (k + 1) = if p.coeff k ≠ 0 then k else topNZ p k := by
  unfold topNZ
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sup_insert]
    apply max_eq_left
    apply Finset.sup_le
    intro j hj; simp at hj; simp; omega
  · rfl
theorem topNZ_eq_natDegree (p : Polynomial ℤ) (N : ℕ) (hN : p.natDegree ≤ N) :
    topNZ p (N + 1) = p.natDegree := by
  unfold topNZ
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj; simp at hj
    exact Polynomial.le_natDegree_of_ne_zero hj.2
  · by_cases hp : p = 0
    · simp [hp]
    · have : p.natDegree ∈ (Finset.range (N + 1)).filter (fun j => p.coeff j ≠ 0) := by
        simp; refine ⟨by omega, ?_⟩
        exact hp
      exact Finset.le_sup (f := id) this
def gramF (N : ℕ) (M : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := ∑ k ∈ Finset.range N, M k i * M k j
theorem matOf_gram (N : ℕ) (M : ℕ → ℕ → ℤ) :
    matOf N (gramF N M) = (matOf N M).transpose * matOf N M := by
  ext i j
  simp only [matOf, gramF, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_range (fun k => M k i * M k j)]
theorem gramF_bound (N : ℕ) (M : ℕ → ℕ → ℤ) (mB : ℕ)
    (hB : ∀ i j, i < N → j < N → |M i j| ≤ mB) (i j : ℕ) (hi : i < N) (hj : j < N) :
    |gramF N M i j| ≤ (N * mB ^ 2 : ℕ) := by
  unfold gramF
  calc |∑ k ∈ Finset.range N, M k i * M k j| ≤ ∑ k ∈ Finset.range N, |M k i * M k j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, ((mB : ℤ) ^ 2) := by
        apply Finset.sum_le_sum; intro k hk; simp at hk
        rw [abs_mul, sq]
        exact mul_le_mul (hB k i hk hi) (hB k j hk hj) (abs_nonneg _) (by positivity)
    _ = (N * mB ^ 2 : ℕ) := by simp
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem REB_val : REB.val = 9 := rfl
theorem RDim_val : RDim.val = 16 := rfl
theorem RK_val : RK.val = 7 := rfl
theorem engCost_mono {d K m m' : ℕ} (h : m ≤ m') : engCost d K m ≤ engCost d K m' := by
  unfold engCost; gcongr
theorem lowScr {tb k : ℕ} {q : Reg} (htb : 64 ≤ tb) (hq : q.val < 64) : ¬ Scr tb k q := by
  unfold Scr; omega
theorem PStable.engStable {Pinv : St NR → Prop} {tb tot eb sz : ℕ} {outs : List Reg} {k : ℕ}
    (h : PStable Pinv tb tot eb sz outs) (hk : k ≤ tot) : EngStable Pinv tb k eb sz := by
  intro s s' hs hr hl ho hc
  exact h s s' hs (fun q _ hq => hr q (fun h' => hq ⟨h'.1, by have := h'.2; omega⟩)) hl ho hc
theorem PStable.outStable {Pinv : St NR → Prop} {tb tot eb sz : ℕ} {out : Reg} {k : ℕ}
    (h : PStable Pinv tb tot eb sz [out]) (hk : k ≤ tot) :
    ∀ s s' : St NR, Pinv s → (∀ q, q ≠ out → ¬ Scr tb k q → s'.reg q = s.reg q) →
      s'.cat = s.cat → s'.out = s.out → Pinv s' := by
  intro s s' hs hr hc ho
  refine h s s' hs (fun q hq hs' => hr q (by simpa using hq)
    (fun h' => hs' ⟨h'.1, by have := h'.2; omega⟩)) (by rw [hc]) ho (fun i _ => by rw [hc])
def vdetP (E : EngOps) (ent : EntCode) (oscr : ℕ) (out : Reg) (tb : ℕ) : Prog NR :=
  E.lowBit ent oscr REB RDim RDim RK out tb
theorem vdetP_ok (E : EngOps) (hE : EngOK E) (x : List Bool) (w : ℕ) (ent : EntCode) (oscr : ℕ)
    (Pinv : St NR → Prop) (M : ℕ → ℕ → ℤ) (Bo : ℕ) (out : Reg) (tb : ℕ) (s : St NR)
    (hpre : RkPre E x w Pinv oscr tb out s) (hent : EntOK x w ent oscr Pinv (s.reg RDim) M Bo)
    (hdet : |(matOf (s.reg RDim) M).det| < 2 ^ s.reg RK) :
    Terminates x w (vdetP E ent oscr out tb) s
      (fun s' => s'.reg out = detVal (s.reg RK) (matOf (s.reg RDim) M).det ∧
        RkPost x w tb (rkScr + oscr) out s s')
      (rkCost (s.reg RDim) (s.reg RK) (s.cat.length + w + Bo + 2)) := by
  obtain ⟨htb, htbN, hout, hout64, hst, hP, hR, hH, hK, hsz, hcl, hd3⟩ := hpre
  have hc : engScr ≤ rkScr := by simp [engScr, rkScr]
  have h := hE.lowBit x w ent oscr Pinv M Bo REB RDim RDim RK out tb s (by omega)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact lowScr htb (by rw [REB_val]; norm_num)
      · exact lowScr htb (by rw [RDim_val]; norm_num)
      · exact lowScr htb (by rw [RDim_val]; norm_num)
      · exact lowScr htb (by rw [RK_val]; norm_num)
      · exact fun h' => hout ⟨h'.1, by have := h'.2; omega⟩)
    (by
      intro hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h <;> (rw [h] at hout64; simp_all [REB_val, RDim_val, RK_val]))
    hent (hst.engStable (by omega)) (hst.outStable (by omega)) hP hR hH hK hsz hcl hd3 le_rfl
  refine h.mono ?_ ?_
  · rintro s' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, h3, h4, h5, h6⟩
    · rw [h1, charpolyRev_coeff_dim, lowBitZ_eq_detVal, detVal_negOnePow]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hdet
    · intro q hq hs; exact h2 q hq (fun h' => hs ⟨h'.1, by have := h'.2; omega⟩)
  · unfold rkCost
    have : engCost (s.reg RDim) (s.reg RK) (s.cat.length + w + Bo + 2) ≤
        engCost (s.reg RDim) (s.reg RK) (200 * (s.reg RDim + 2) * (s.cat.length + w + Bo + 2)) :=
      engCost_mono (by nlinarith)
    have h2 : 4 * (s.reg RK + 2) ≤ 1000 * (s.reg RDim + 2) * (s.reg RK + 2) := by nlinarith
    calc 4 * (s.reg RK + 2) * engCost _ _ _ ≤ 1000 * (s.reg RDim + 2) * (s.reg RK + 2) *
        engCost (s.reg RDim) (s.reg RK) (200 * (s.reg RDim + 2) * (s.cat.length + w + Bo + 2)) :=
      Nat.mul_le_mul h2 this
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def Insens (P : St NR → Prop) (ob k : ℕ) : Prop :=
  ∀ s₁ s₂ : St NR, P s₁ → (∀ q, ¬ Scr ob k q → s₂.reg q = s₁.reg q) → s₂.cat = s₁.cat →
    s₂.out = s₁.out → P s₂
theorem Insens.mono {P : St NR → Prop} {ob k ob' k' : ℕ} (h : Insens P ob k)
    (h1 : ob ≤ ob') (h2 : ob' + k' ≤ ob + k) : Insens P ob' k' := by
  intro s₁ s₂ hs hr hc ho
  exact h s₁ s₂ hs (fun q hq => hr q (fun h' => hq ⟨by have := h'.1; omega, by have := h'.2; omega⟩)) hc ho
theorem nodup5 {a b c d e : Reg} (h1 : a.val ≠ b.val) (h2 : a.val ≠ c.val) (h3 : a.val ≠ d.val)
    (h4 : a.val ≠ e.val) (h5 : b.val ≠ c.val) (h6 : b.val ≠ d.val) (h7 : b.val ≠ e.val)
    (h8 : c.val ≠ d.val) (h9 : c.val ≠ e.val) (h10 : d.val ≠ e.val) : [a, b, c, d, e].Nodup := by
  have f : ∀ {u v : Reg}, u.val ≠ v.val → u ≠ v := fun h e => h (congrArg _ e)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨f h1, f h2, f h3, f h4⟩, ⟨f h5, f h6, f h7⟩, ⟨f h8, f h9⟩, f h10⟩
theorem reg_ne_of_val {a b : Reg} (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg _ e)
def grK (ob : ℕ) : Reg := rg ob
def grP (ob : ℕ) : Reg := rg (ob + 1)
def grN (ob : ℕ) : Reg := rg (ob + 2)
def grSA (ob : ℕ) : Reg := rg (ob + 3)
def grMA (ob : ℕ) : Reg := rg (ob + 4)
def grHA (ob : ℕ) : Reg := rg (ob + 5)
def grSB (ob : ℕ) : Reg := rg (ob + 6)
def grMB (ob : ℕ) : Reg := rg (ob + 7)
def grHB (ob : ℕ) : Reg := rg (ob + 8)
def grPr (ob : ℕ) : Reg := rg (ob + 9)
def gAccG (sA sB pR nR pr : Reg) : Prog NR :=
  .ite (.zero sA)
    (.ite (.zero sB) (.op (.add pR pr)) (.op (.add nR pr)))
    (.ite (.zero sB) (.op (.add nR pr)) (.op (.add pR pr)))
def gBodyG (L : LibOps) (ent : EntCode) (ei ej kR sA mA hA sB mB hB pr pR nR : Reg) (ob : ℕ) : Prog NR :=
  .seq (ent kR ei sA mA hA (ob + 10))
    (.seq (ent kR ej sB mB hB (ob + 10))
      (.seq (L.mul pr mA mB (ob + 10)) (gAccG sA sB pR nR pr)))
def gBody (L : LibOps) (ent : EntCode) (ei ej : Reg) (ob : ℕ) : Prog NR :=
  gBodyG L ent ei ej (grK ob) (grSA ob) (grMA ob) (grHA ob) (grSB ob) (grMB ob) (grHB ob)
    (grPr ob) (grP ob) (grN ob) ob
def gFin (osg omag osh : Reg) (ob : ℕ) : Prog NR :=
  .seq (.ite (.lt (grP ob) (grN ob))
      (.seq (.op (.mov omag (grN ob))) (.seq (.op (.sub omag (grP ob)))
        (.seq (.op (.clr osg)) (.op (.inc osg)))))
      (.seq (.op (.mov omag (grP ob))) (.seq (.op (.sub omag (grN ob))) (.op (.clr osg)))))
    (.op (.clr osh))
def gramP (L : LibOps) (ent : EntCode) : EntCode := fun ei ej osg omag osh ob =>
  .seq (.op (.clr (grK ob))) (.seq (.op (.clr (grP ob))) (.seq (.op (.clr (grN ob)))
    (.seq (forUp (grK ob) RDim (gBody L ent ei ej ob)) (gFin osg omag osh ob))))
def GI (x : List Bool) (w ob G : ℕ) (kR pR nR : Reg) (M : ℕ → ℕ → ℤ) (mb i j : ℕ) (s0 : St NR)
    (l : ℕ) (s : St NR) : Prop :=
  (∀ q, ¬ Scr ob G q → s.reg q = s0.reg q) ∧ s.cat = s0.cat ∧ s.out = s0.out ∧
  (∀ q, q ≠ kR → s.reg q < 2 ^ w) ∧ HeadsOK x s ∧
  s.reg pR ≤ l * mb ^ 2 ∧ s.reg nR ≤ l * mb ^ 2 ∧
  (s.reg pR : ℤ) - s.reg nR = ∑ t ∈ Finset.range l, M t i * M t j
section
variable {x : List Bool} {w : ℕ}
theorem Terminates.heads {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P s Q B) (hH : HeadsOK x s) :
    Terminates x w P s (fun s' => Q s' ∧ HeadsOK x s') B := by
  obtain ⟨s', t, he, hq, ht⟩ := h
  exact ⟨s', t, he, ⟨hq, Exec.heads he hH.1 hH.2⟩, ht⟩
theorem gr_vals {ob oscr : ℕ} (h : ob + 18 + oscr ≤ NR) :
    (grK ob).val = ob ∧ (grP ob).val = ob + 1 ∧ (grN ob).val = ob + 2 ∧ (grSA ob).val = ob + 3 ∧
    (grMA ob).val = ob + 4 ∧ (grHA ob).val = ob + 5 ∧ (grSB ob).val = ob + 6 ∧
    (grMB ob).val = ob + 7 ∧ (grHB ob).val = ob + 8 ∧ (grPr ob).val = ob + 9 := by
  refine ⟨rg_val (by omega), rg_val (by omega), rg_val (by omega), rg_val (by omega),
    rg_val (by omega), rg_val (by omega), rg_val (by omega), rg_val (by omega), rg_val (by omega),
    rg_val (by omega)⟩
theorem sgn_mul_cases (a b : ℕ) (A B : ℕ) :
    sgn a * A * (sgn b * B) = if (a = 0 ↔ b = 0) then ((A * B : ℕ) : ℤ) else -((A * B : ℕ) : ℤ) := by
  unfold sgn
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
theorem scr_of_val {ob G c : ℕ} {r : Reg} (h : r.val = ob + c) (hc : c < G) : Scr ob G r := by
  unfold Scr; omega
theorem nscr_own {ob c k : ℕ} {r : Reg} (h : r.val = ob + c) (hc : c < 10) : ¬ Scr (ob + 10) k r := by
  unfold Scr; omega
theorem ne_of_vals {r r' : Reg} {ob c c' : ℕ} (h : r.val = ob + c) (h' : r'.val = ob + c')
    (hc : c ≠ c') : r ≠ r' := fun e => hc (by rw [e] at h; omega)
theorem nscr_sub10 {ob oscr : ℕ} {q : Reg} (hq : ¬ Scr ob (18 + oscr) q) : ¬ Scr (ob + 10) oscr q := by
  unfold Scr at *; omega
theorem nscr_sub10L {ob oscr : ℕ} {q : Reg} (hq : ¬ Scr ob (18 + oscr) q) :
    ¬ Scr (ob + 10) libScr q := by
  unfold Scr at *; simp only [libScr]; omega
theorem ne_of_nscr {ob G c : ℕ} {q r : Reg} (hq : ¬ Scr ob G q) (hr : r.val = ob + c) (hc : c < G) :
    q ≠ r := fun e => hq (e ▸ scr_of_val hr hc)
theorem lt18 {c oscr : ℕ} (hc : c < 18) : c < 18 + oscr := by omega
theorem nscr_own_or_out {ob oscr : ℕ} {q : Reg} (hq : ¬ (q.val < ob + 10 ∨ ob + 18 + oscr ≤ q.val)) :
    Scr (ob + 10) (8 + oscr) q := by unfold Scr; omega
theorem reg_cases {ob oscr : ℕ} (q : Reg) :
    ¬ Scr ob (18 + oscr) q ∨ (∃ c, c < 10 ∧ q.val = ob + c) ∨ Scr (ob + 10) (8 + oscr) q := by
  unfold Scr
  by_cases h1 : ob ≤ q.val ∧ q.val < ob + (18 + oscr)
  · right
    by_cases h2 : q.val < ob + 10
    · left; exact ⟨q.val - ob, by omega, by omega⟩
    · right; omega
  · left; exact h1
theorem gram_arith {N mb w l A B : ℕ} (hw : 4 * (N + 1) * (mb + 1) ^ 2 < 2 ^ w) (hl : l < N)
    (hA : A ≤ mb) (hB : B ≤ mb) :
    2 * (A * B) < 2 ^ w ∧ A * B ≤ mb ^ 2 ∧ (l + 1) * mb ^ 2 < 2 ^ w ∧ N < 2 ^ w := by
  have h1 : A * B ≤ mb * mb := Nat.mul_le_mul hA hB
  refine ⟨by nlinarith, by rw [sq]; exact h1, by nlinarith, by nlinarith⟩
theorem acc_arith {p r l m W : ℕ} (hp : p ≤ l * m) (hr : r ≤ m) (h : (l + 1) * m < W) :
    p + r < W ∧ p + r ≤ (l + 1) * m ∧ p ≤ (l + 1) * m := by
  rw [add_mul, one_mul] at *; omega
theorem mag_le_of_entVal {sg mg : ℕ} {z : ℤ} {mb : ℕ} (h : sgn sg * (mg : ℤ) = z) (hz : |z| ≤ mb) :
    mg ≤ mb := by
  rw [← h] at hz; unfold sgn at hz
  split_ifs at hz <;> simp at hz <;> exact_mod_cast hz
set_option maxHeartbeats 1000000 in
theorem gram_body (L : LibOps) (hL : LibOK L) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
    (N : ℕ) (M : ℕ → ℕ → ℤ) (mb Bo : ℕ) (hent : EntOKZ x w ent oscr Pinv N M Bo)
    (hBd : ∀ i j, i < N → j < N → |M i j| ≤ mb) (hw : 4 * (N + 1) * (mb + 1) ^ 2 < 2 ^ w)
    (ob : ℕ) (hob : 64 ≤ ob) (hobN : ob + 18 + oscr ≤ NR) (hins : Insens Pinv ob (18 + oscr))
    (ei ej kR pR nR sA mA hA sB mB hB pr : Reg)
    (vK : kR.val = ob + 0) (vP : pR.val = ob + 1) (vN : nR.val = ob + 2) (vSA : sA.val = ob + 3)
    (vMA : mA.val = ob + 4) (vHA : hA.val = ob + 5) (vSB : sB.val = ob + 6)
    (vMB : mB.val = ob + 7) (vHB : hB.val = ob + 8) (vPr : pr.val = ob + 9)
    (hei : ¬ Scr ob (18 + oscr) ei) (hej : ¬ Scr ob (18 + oscr) ej)
    (s0 : St NR) (hP0 : Pinv s0) (i j : ℕ) (hi : s0.reg ei = i) (hj : s0.reg ej = j)
    (hiN : i < N) (hjN : j < N) (l : ℕ) (s1 : St NR) (hl : l < N)
    (hGI : GI x w ob (18 + oscr) kR pR nR M mb i j s0 l s1) (hk : s1.reg kR = l) :
    Terminates x w (gBodyG L ent ei ej kR sA mA hA sB mB hB pr pR nR ob) s1
      (fun s2 => GI x w ob (18 + oscr) kR pR nR M mb i j s0 (l + 1) s2 ∧ s2.reg kR = l ∧
        (∀ q, ¬ Scr ob (18 + oscr) q → s2.reg q = s1.reg q))
      (Bo + (Bo + (20 * (w + 2) + 3))) := by
  obtain ⟨hfr, hcat, hout, hreg, hhd, hpos, hneg, hsum⟩ := hGI
  have hNw : N < 2 ^ w := (gram_arith (A := 0) (B := 0) hw hl (Nat.zero_le _) (Nat.zero_le _)).2.2.2
  have hRO : RegOK w s1 := fun q => if h : q = kR then by rw [h, hk]; exact lt_trans hl hNw else hreg q h
  have hP1 : Pinv s1 := hins s0 s1 hP0 (fun q hq => hfr q hq) hcat hout
  have hins2 : Insens Pinv (ob + 10) oscr := hins.mono (Nat.le_add_right _ _) (by omega)
  have hei' : s1.reg ei = i := by rw [hfr ei hei, hi]
  have hej' : s1.reg ej = j := by rw [hfr ej hej, hj]
  have hob10 : 64 ≤ ob + 10 := le_trans hob (Nat.le_add_right _ _)
  have hobN10 : ob + 10 + oscr ≤ NR := by omega
  have own : ∀ {r : Reg} {c : ℕ}, r.val = ob + c → c < 10 → ¬ Scr (ob + 10) oscr r :=
    fun h hc => nscr_own h hc
  have e1 := hent kR ei sA mA hA (ob + 10) s1 hobN10 hob10 hins2
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact own vK (by norm_num)
        · exact nscr_sub10 hei
        · exact own vSA (by norm_num)
        · exact own vMA (by norm_num)
        · exact own vHA (by norm_num))
    (nodup5 (fun e => ne_of_nscr hei vK (lt18 (by norm_num)) (Fin.ext e.symm))
      (by rw [vK, vSA]; simp) (by rw [vK, vMA]; simp) (by rw [vK, vHA]; simp)
      (fun e => ne_of_nscr hei vSA (lt18 (by norm_num)) (Fin.ext e))
      (fun e => ne_of_nscr hei vMA (lt18 (by norm_num)) (Fin.ext e))
      (fun e => ne_of_nscr hei vHA (lt18 (by norm_num)) (Fin.ext e))
      (by rw [vSA, vMA]; simp) (by rw [vSA, vHA]; simp) (by rw [vMA, vHA]; simp))
    hP1 hRO hhd (by rw [hk]; exact hl) (by rw [hei']; exact hiN)
  refine Terminates.seq e1 (fun s2 h2 => ?_)
  obtain ⟨hv2, hh2, ⟨hf2, hc2, ho2⟩, hR2, hH2, hm2⟩ := h2
  have hfr2 : ∀ q, q ≠ sA → q ≠ mA → q ≠ hA → ¬ Scr (ob + 10) oscr q → s2.reg q = s1.reg q :=
    fun q a b c d => hf2 q (fun h => h.elim a (fun h => h.elim b (fun h => h.elim c d)))
  have hfr2' : ∀ q, ¬ Scr ob (18 + oscr) q → s2.reg q = s1.reg q := fun q hq =>
    hfr2 q (ne_of_nscr hq vSA (lt18 (by norm_num))) (ne_of_nscr hq vMA (lt18 (by norm_num)))
      (ne_of_nscr hq vHA (lt18 (by norm_num))) (nscr_sub10 hq)
  have hP2 : Pinv s2 := hins s1 s2 hP1 hfr2' hc2 ho2
  have hk2 : s2.reg kR = l := by
    rw [hfr2 _ (ne_of_vals vK vSA (by norm_num)) (ne_of_vals vK vMA (by norm_num))
      (ne_of_vals vK vHA (by norm_num)) (own vK (by norm_num)), hk]
  have hej2 : s2.reg ej = j := by rw [hfr2' ej hej, hej']
  have e2 := hent kR ej sB mB hB (ob + 10) s2 hobN10 hob10 hins2
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact own vK (by norm_num)
        · exact nscr_sub10 hej
        · exact own vSB (by norm_num)
        · exact own vMB (by norm_num)
        · exact own vHB (by norm_num))
    (nodup5 (fun e => ne_of_nscr hej vK (lt18 (by norm_num)) (Fin.ext e.symm))
      (by rw [vK, vSB]; simp) (by rw [vK, vMB]; simp) (by rw [vK, vHB]; simp)
      (fun e => ne_of_nscr hej vSB (lt18 (by norm_num)) (Fin.ext e))
      (fun e => ne_of_nscr hej vMB (lt18 (by norm_num)) (Fin.ext e))
      (fun e => ne_of_nscr hej vHB (lt18 (by norm_num)) (Fin.ext e))
      (by rw [vSB, vMB]; simp) (by rw [vSB, vHB]; simp) (by rw [vMB, vHB]; simp))
    hP2 hR2 hH2 (by rw [hk2]; exact hl) (by rw [hej2]; exact hjN)
  refine Terminates.seq e2 (fun s3 h3 => ?_)
  obtain ⟨hv3, hh3, ⟨hf3, hc3, ho3⟩, hR3, hH3, hm3⟩ := h3
  have hfr3 : ∀ q, q ≠ sB → q ≠ mB → q ≠ hB → ¬ Scr (ob + 10) oscr q → s3.reg q = s2.reg q :=
    fun q a b c d => hf3 q (fun h => h.elim a (fun h => h.elim b (fun h => h.elim c d)))
  have hfr3' : ∀ q, ¬ Scr ob (18 + oscr) q → s3.reg q = s2.reg q := fun q hq =>
    hfr3 q (ne_of_nscr hq vSB (lt18 (by norm_num))) (ne_of_nscr hq vMB (lt18 (by norm_num)))
      (ne_of_nscr hq vHB (lt18 (by norm_num))) (nscr_sub10 hq)
  have k3 : ∀ {r : Reg} {c : ℕ}, r.val = ob + c → c < 10 → c ≠ 6 → c ≠ 7 → c ≠ 8 →
      s3.reg r = s2.reg r := fun h hc h6 h7 h8 =>
    hfr3 _ (ne_of_vals h vSB h6) (ne_of_vals h vMB h7) (ne_of_vals h vHB h8) (own h hc)
  have hMA : s3.reg mA = s2.reg mA := k3 vMA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSA : s3.reg sA = s2.reg sA := k3 vSA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hh2, hk, hei'] at hv2
  rw [hh3, hk2, hej2] at hv3
  simp only [entVal, pow_zero, mul_one] at hv2 hv3
  have hAb : s2.reg mA ≤ mb := mag_le_of_entVal hv2 (hBd l i hl hiN)
  have hBb : s3.reg mB ≤ mb := mag_le_of_entVal hv3 (hBd l j hl hjN)
  obtain ⟨hov, hprb, hlm, -⟩ := gram_arith hw hl hAb hBb
  have e3 := hL.mul x w pr mA mB (ob + 10) s3 (by simp only [libScr]; omega)
    (nscr_own vPr (by norm_num)) (nscr_own vMA (by norm_num)) (nscr_own vMB (by norm_num)) hR3
    (by rw [hMA]; exact hov)
  refine Terminates.seq (e3.heads hH3) (fun s4 h4 => ?_)
  obtain ⟨⟨hpr4, ⟨hf4, hc4, ho4⟩, hR4⟩, hHd4⟩ := h4
  have hfr4 : ∀ q, q ≠ pr → ¬ Scr (ob + 10) libScr q → s4.reg q = s3.reg q :=
    fun q a b => hf4 q (fun h => h.elim a b)
  have k4 : ∀ {r : Reg} {c : ℕ}, r.val = ob + c → c < 10 → c ≠ 9 → s4.reg r = s3.reg r :=
    fun h hc h9 => hfr4 _ (ne_of_vals h vPr h9) (nscr_own h hc)
  have hfr4' : ∀ q, ¬ Scr ob (18 + oscr) q → s4.reg q = s1.reg q := fun q hq => by
    rw [hfr4 q (ne_of_nscr hq vPr (lt18 (by norm_num))) (nscr_sub10L hq), hfr3' q hq, hfr2' q hq]
  have hP4 : s4.reg pR = s1.reg pR := by
    rw [k4 vP (by norm_num) (by norm_num), k3 vP (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hfr2 _ (ne_of_vals vP vSA (by norm_num)) (ne_of_vals vP vMA (by norm_num))
        (ne_of_vals vP vHA (by norm_num)) (own vP (by norm_num))]
  have hN4 : s4.reg nR = s1.reg nR := by
    rw [k4 vN (by norm_num) (by norm_num), k3 vN (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hfr2 _ (ne_of_vals vN vSA (by norm_num)) (ne_of_vals vN vMA (by norm_num))
        (ne_of_vals vN vHA (by norm_num)) (own vN (by norm_num))]
  have hK4 : s4.reg kR = l := by
    rw [k4 vK (by norm_num) (by norm_num), k3 vK (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      hk2]
  have hSB4 : s4.reg sB = s3.reg sB := k4 vSB (by norm_num) (by norm_num)
  have hSA4 : s4.reg sA = s2.reg sA := by rw [k4 vSA (by norm_num) (by norm_num), hSA]
  have hprod : M l i * M l j = if (s2.reg sA = 0 ↔ s3.reg sB = 0)
      then ((s4.reg pr : ℕ) : ℤ) else -((s4.reg pr : ℕ) : ℤ) := by
    rw [← hv2, ← hv3, sgn_mul_cases, hpr4, hMA]
  have hpb : s4.reg pr ≤ mb ^ 2 := by rw [hpr4, hMA]; exact hprb
  have hpos4 : s4.reg pR ≤ l * mb ^ 2 := hP4 ▸ hpos
  have hneg4 : s4.reg nR ≤ l * mb ^ 2 := hN4 ▸ hneg
  have hsum4 : (s4.reg pR : ℤ) - s4.reg nR = ∑ t ∈ Finset.range l, M t i * M t j := by
    rw [hP4, hN4]; exact hsum
  have hpn : pR ≠ nR := ne_of_vals vP vN (by norm_num)
  have aP := acc_arith hpos4 hpb hlm
  have aN := acc_arith hneg4 hpb hlm
  have common : ∀ s5 : St NR, (∀ q, q ≠ pR → q ≠ nR → s5.reg q = s4.reg q) →
      s5.cat = s4.cat → s5.out = s4.out → s5.ih = s4.ih → s5.ch = s4.ch →
      s5.reg pR ≤ (l + 1) * mb ^ 2 → s5.reg nR ≤ (l + 1) * mb ^ 2 →
      (s5.reg pR : ℤ) - s5.reg nR = ∑ t ∈ Finset.range (l + 1), M t i * M t j →
      GI x w ob (18 + oscr) kR pR nR M mb i j s0 (l + 1) s5 ∧ s5.reg kR = l ∧
        (∀ q, ¬ Scr ob (18 + oscr) q → s5.reg q = s1.reg q) := by
    intro s5 h5 hc5 ho5 hi5 hch5 hp5 hn5 hs5
    have fr : ∀ q, ¬ Scr ob (18 + oscr) q → s5.reg q = s1.reg q := fun q hq => by
      rw [h5 q (ne_of_nscr hq vP (lt18 (by norm_num))) (ne_of_nscr hq vN (lt18 (by norm_num))),
        hfr4' q hq]
    refine ⟨⟨fun q hq => (fr q hq).trans (hfr q hq), by rw [hc5, hc4, hc3, hc2, hcat],
      by rw [ho5, ho4, ho3, ho2, hout], ?_, ?_, hp5, hn5, hs5⟩, ?_, fr⟩
    · intro q _
      by_cases h1 : q = pR
      · rw [h1]; exact lt_of_le_of_lt hp5 hlm
      by_cases h2 : q = nR
      · rw [h2]; exact lt_of_le_of_lt hn5 hlm
      rw [h5 q h1 h2]; exact hR4 q
    · exact ⟨by rw [hi5]; exact hHd4.1, by rw [hch5, hc5]; exact hHd4.2⟩
    · rw [h5 _ (ne_of_vals vK vP (by norm_num)) (ne_of_vals vK vN (by norm_num)), hK4]
  have stepP : (s2.reg sA = 0 ↔ s3.reg sB = 0) →
      Terminates x w (.op (.add pR pr)) s4 (fun s5 => GI x w ob (18 + oscr) kR pR nR M mb i j s0 (l + 1) s5 ∧
        s5.reg kR = l ∧ (∀ q, ¬ Scr ob (18 + oscr) q → s5.reg q = s1.reg q)) 1 := by
    intro hs
    refine Terminates.op' (common _ (fun q h1 _ => setReg_reg_ne _ _ h1) rfl rfl rfl rfl ?_ ?_ ?_)
    · simp only [Op.sem, setReg_reg_self]
      rw [Nat.mod_eq_of_lt aP.1]; exact aP.2.1
    · simp only [Op.sem]; rw [setReg_reg_ne _ _ hpn.symm]; exact aN.2.2
    · simp only [Op.sem, setReg_reg_self]; rw [setReg_reg_ne _ _ hpn.symm,
        Nat.mod_eq_of_lt aP.1, Finset.sum_range_succ, hprod, if_pos hs, ← hsum4]
      push_cast; ring
  have stepN : ¬ (s2.reg sA = 0 ↔ s3.reg sB = 0) →
      Terminates x w (.op (.add nR pr)) s4 (fun s5 => GI x w ob (18 + oscr) kR pR nR M mb i j s0 (l + 1) s5 ∧
        s5.reg kR = l ∧ (∀ q, ¬ Scr ob (18 + oscr) q → s5.reg q = s1.reg q)) 1 := by
    intro hs
    refine Terminates.op' (common _ (fun q _ h2 => setReg_reg_ne _ _ h2) rfl rfl rfl rfl ?_ ?_ ?_)
    · simp only [Op.sem]; rw [setReg_reg_ne _ _ hpn]; exact aP.2.2
    · simp only [Op.sem, setReg_reg_self]
      rw [Nat.mod_eq_of_lt aN.1]; exact aN.2.1
    · simp only [Op.sem, setReg_reg_self]; rw [setReg_reg_ne _ _ hpn,
        Nat.mod_eq_of_lt aN.1, Finset.sum_range_succ, hprod, if_neg hs, ← hsum4]
      push_cast; ring
  unfold gAccG
  refine (Terminates.ite (fun hc => Terminates.ite (fun hc2 => stepP ?_) (fun hc2 => stepN ?_))
    (fun hc => Terminates.ite (fun hc2 => stepN ?_) (fun hc2 => stepP ?_))).mono (fun _ h => h) le_rfl
  all_goals simp only [Cond.eval, beq_iff_eq, beq_eq_false_iff_ne, ne_eq] at hc hc2
  all_goals rw [hSA4] at hc; rw [hSB4] at hc2
  all_goals tauto
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
section
variable {x : List Bool} {w : ℕ}
theorem gFin_ok (osg omag osh : Reg) (ob : ℕ) (sb : St NR)
    (h1 : osg ≠ omag) (h2 : osg ≠ osh) (h3 : omag ≠ osh)
    (p1 : grP ob ≠ osg) (p2 : grP ob ≠ omag) (p3 : grP ob ≠ osh)
    (n1 : grN ob ≠ osg) (n2 : grN ob ≠ omag) (n3 : grN ob ≠ osh) (hw1 : 1 < 2 ^ w) :
    Terminates x w (gFin osg omag osh ob) sb
      (fun s' => entVal (s'.reg osg) (s'.reg omag) (s'.reg osh) =
          (sb.reg (grP ob) : ℤ) - sb.reg (grN ob) ∧
        (∀ q, q ≠ osg → q ≠ omag → q ≠ osh → s'.reg q = sb.reg q) ∧ s'.cat = sb.cat ∧
        s'.out = sb.out ∧ s'.ih = sb.ih ∧ s'.ch = sb.ch ∧
        s'.reg omag ≤ max (sb.reg (grP ob)) (sb.reg (grN ob)) ∧ s'.reg osg ≤ 1 ∧ s'.reg osh = 0) 6 := by
  unfold gFin
  by_cases hlt : sb.reg (grP ob) < sb.reg (grN ob)
  · have hc : Cond.eval x (.lt (grP ob) (grN ob)) sb = true := by simp [Cond.eval, hlt]
    refine ⟨_, _, Exec.seq (Exec.iteT hc (Exec.seq (Exec.op _ _) (Exec.seq (Exec.op _ _)
      (Exec.seq (Exec.op _ _) (Exec.op _ _))))) (Exec.op _ _), ?_, by norm_num⟩
    simp only [Op.sem, setReg, Function.update_apply, if_true, h1, h2, h3, h1.symm, h2.symm,
      h3.symm, p1, p2, p3, n1, n2, n3, if_false, Nat.zero_add, Nat.mod_eq_of_lt hw1]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, ?_, ?_, trivial⟩
    · simp [entVal, sgn]; push_cast [Nat.cast_sub hlt.le]; ring
    · intro q a b c; simp [a, b, c]
    · omega
    · simp
  · have hc : Cond.eval x (.lt (grP ob) (grN ob)) sb = false := by simp [Cond.eval, hlt]
    refine ⟨_, _, Exec.seq (Exec.iteF hc (Exec.seq (Exec.op _ _) (Exec.seq (Exec.op _ _)
      (Exec.op _ _)))) (Exec.op _ _), ?_, by norm_num⟩
    simp only [Op.sem, setReg, Function.update_apply, if_true, h1, h2, h3, h1.symm, h2.symm,
      h3.symm, p1, p2, p3, n1, n2, n3, if_false]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, ?_, ?_, trivial⟩
    · simp [entVal, sgn]; push_cast [Nat.cast_sub (not_lt.1 hlt)]; ring
    · intro q a b c; simp [a, b, c]
    · omega
    · simp
theorem Terminates.opThen {o : Op NR} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P (o.sem x w s) Q B) : Terminates x w (.seq (.op o) P) s Q (1 + B) :=
  Terminates.seq (Terminates.op' (Q := fun s' => s' = o.sem x w s) rfl) (fun s' h' => h' ▸ h)
def gCost (N Bo w : ℕ) : ℕ := (N + 2) * (2 * Bo + 20 * (w + 2) + 10)
theorem gram_cost_le (N Bo w : ℕ) :
    1 + (1 + (1 + ((N - 0 + 1) * (Bo + (Bo + (20 * (w + 2) + 3)) + 2) + 6))) ≤ gCost N Bo w := by
  unfold gCost; rw [Nat.sub_zero]; nlinarith
theorem gram_arith2 {N mb w : ℕ} (hw : 4 * (N + 1) * (mb + 1) ^ 2 < 2 ^ w) :
    2 * (N * mb ^ 2) < 2 ^ w ∧ 1 < 2 ^ w ∧ N < 2 ^ w := by
  have h1 : N * mb ^ 2 ≤ (N + 1) * (mb + 1) ^ 2 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 1 ≤ (mb + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : N + 1 ≤ (N + 1) * (mb + 1) ^ 2 := Nat.le_mul_of_pos_right _ h2
  have h4 : 4 * (N + 1) * (mb + 1) ^ 2 = 4 * ((N + 1) * (mb + 1) ^ 2) := by ring
  rw [h4] at hw
  refine ⟨by omega, by omega, by omega⟩
theorem RDim_nscr {ob k : ℕ} (hob : 64 ≤ ob) : ¬ Scr ob k RDim := by
  unfold Scr; rw [RDim_val]; omega
set_option maxHeartbeats 1000000 in
theorem gramP_ok (L : LibOps) (hL : LibOK L) (ent : EntCode) (oscr : ℕ) (Pinv Pinv' : St NR → Prop)
    (N : ℕ) (M : ℕ → ℕ → ℤ) (mb Bo : ℕ) (hent : EntOKZ x w ent oscr Pinv N M Bo)
    (hBd : ∀ i j, i < N → j < N → |M i j| ≤ mb) (hw : 4 * (N + 1) * (mb + 1) ^ 2 < 2 ^ w)
    (hPP : ∀ s, Pinv' s → Pinv s ∧ s.reg RDim = N)
    (hScr : ∀ ob, 64 ≤ ob → ob + (18 + oscr) ≤ NR → Insens Pinv' ob (18 + oscr) →
      Insens Pinv ob (18 + oscr)) :
    EntOK x w (gramP L ent) (18 + oscr) Pinv' N (gramF N M) (gCost N Bo w) := by
  intro ei ej osg omag osh ob s hobN hob hinsP' hargs hnd hP' hR hH hi hj
  have hins := hScr ob hob hobN hinsP'
  obtain ⟨hP, hN⟩ := hPP s hP'
  have hobN' : ob + 18 + oscr ≤ NR := by omega
  obtain ⟨vK, vP, vN, vSA, vMA, vHA, vSB, vMB, vHB, vPr⟩ := gr_vals hobN'
  have vK' : (grK ob).val = ob + 0 := vK
  have hei : ¬ Scr ob (18 + oscr) ei := hargs ei (by simp)
  have hej : ¬ Scr ob (18 + oscr) ej := hargs ej (by simp)
  have hsg : ¬ Scr ob (18 + oscr) osg := hargs osg (by simp)
  have hmg : ¬ Scr ob (18 + oscr) omag := hargs omag (by simp)
  have hsh : ¬ Scr ob (18 + oscr) osh := hargs osh (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨-, -, -, -⟩, ⟨-, -, -⟩, ⟨d1, d2⟩, d3⟩ := hnd
  obtain ⟨a1, a2, a3⟩ := gram_arith2 hw
  have hl18 : ∀ {c : ℕ}, c < 18 → c < 18 + oscr := fun h => lt18 h
  have hKP : grK ob ≠ grP ob := ne_of_vals vK' vP (by norm_num)
  have hKN : grK ob ≠ grN ob := ne_of_vals vK' vN (by norm_num)
  have hPN : grP ob ≠ grN ob := ne_of_vals vP vN (by norm_num)
  set I : ℕ → St NR → Prop := fun l st =>
    GI x w ob (18 + oscr) (grK ob) (grP ob) (grN ob) M mb (s.reg ei) (s.reg ej) s l st with hIdef
  set sa := (Op.clr (grN ob)).sem x w ((Op.clr (grP ob)).sem x w ((Op.clr (grK ob)).sem x w s)) with hsa
  have saK : sa.reg (grK ob) = 0 := by
    simp only [hsa, Op.sem]; rw [setReg_reg_ne _ _ hKN, setReg_reg_ne _ _ hKP, setReg_reg_self]
  have saP : sa.reg (grP ob) = 0 := by
    simp only [hsa, Op.sem]; rw [setReg_reg_ne _ _ hPN, setReg_reg_self]
  have saN : sa.reg (grN ob) = 0 := by simp only [hsa, Op.sem]; rw [setReg_reg_self]
  have saFr : ∀ q, q ≠ grK ob → q ≠ grP ob → q ≠ grN ob → sa.reg q = s.reg q := by
    intro q a b c; simp only [hsa, Op.sem]
    rw [setReg_reg_ne _ _ c, setReg_reg_ne _ _ b, setReg_reg_ne _ _ a]
  have hIa : I 0 sa := by
    refine ⟨fun q hq => saFr q (ne_of_nscr hq vK' (hl18 (by norm_num)))
      (ne_of_nscr hq vP (hl18 (by norm_num))) (ne_of_nscr hq vN (hl18 (by norm_num))),
      rfl, rfl, ?_, hH, by rw [saP]; simp, by rw [saN]; simp, by rw [saP, saN]; simp⟩
    intro q _
    by_cases b : q = grP ob
    · rw [b, saP]; positivity
    by_cases c : q = grN ob
    · rw [c, saN]; positivity
    by_cases a : q = grK ob
    · rw [a, saK]; positivity
    rw [saFr q a b c]; exact hR q
  have hIi : ∀ l st v, I l st → I l (setReg st (grK ob) v) := by
    intro l st v ⟨f, c, o, r, h, p, n, sm⟩
    refine ⟨fun q hq => by rw [setReg_reg_ne _ _ (ne_of_nscr hq vK' (hl18 (by norm_num)))]; exact f q hq,
      c, o, fun q hq => by rw [setReg_reg_ne _ _ hq]; exact r q hq, h, ?_, ?_, ?_⟩
    · rw [setReg_reg_ne _ _ hKP.symm]; exact p
    · rw [setReg_reg_ne _ _ hKN.symm]; exact n
    · rw [setReg_reg_ne _ _ hKP.symm, setReg_reg_ne _ _ hKN.symm]; exact sm
  have hbody : ∀ l st, l < N → I l st → st.reg (grK ob) = l → st.reg RDim = N →
      Terminates x w (gBody L ent ei ej ob) st
        (fun s' => I (l + 1) s' ∧ s'.reg (grK ob) = l ∧ s'.reg RDim = N)
        (Bo + (Bo + (20 * (w + 2) + 3))) := by
    intro l st hl hI hk hd
    refine (gram_body L hL ent oscr Pinv N M mb Bo hent hBd hw ob hob hobN' hins ei ej (grK ob) (grP ob)
      (grN ob) (grSA ob) (grMA ob) (grHA ob) (grSB ob) (grMB ob) (grHB ob) (grPr ob) vK' vP vN vSA vMA
      vHA vSB vMB vHB vPr hei hej s hP (s.reg ei) (s.reg ej) rfl rfl hi hj l st hl hI hk).mono ?_ le_rfl
    rintro s' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h3 _ (RDim_nscr hob), hd]⟩
  have hloop := Terminates.forUp (x := x) (w := w) (i := grK ob) (n := RDim) (body := gBody L ent ei ej ob)
    I N _ a3 hIi hbody 0 sa (Nat.zero_le _) hIa saK
    (by simp only [hsa, Op.sem]; rw [setReg_reg_ne _ _ (ne_of_vals (ob := 0) (c := 16) (c' := ob + 2)
      RDim_val (by rw [vN]; omega) (by omega)), setReg_reg_ne _ _ (ne_of_vals (ob := 0) (c := 16)
      (c' := ob + 1) RDim_val (by rw [vP]; omega) (by omega)), setReg_reg_ne _ _ (ne_of_vals (ob := 0)
      (c := 16) (c' := ob) RDim_val (by rw [vK]; omega) (by omega)), hN])
  have hfin : ∀ sb, (I N sb ∧ sb.reg (grK ob) = N ∧ sb.reg RDim = N) →
      Terminates x w (gFin osg omag osh ob) sb (fun s' => ∃ sb : St NR, I N sb ∧ sb.reg (grK ob) = N ∧
        (entVal (s'.reg osg) (s'.reg omag) (s'.reg osh) = (sb.reg (grP ob) : ℤ) - sb.reg (grN ob) ∧
        (∀ q, q ≠ osg → q ≠ omag → q ≠ osh → s'.reg q = sb.reg q) ∧ s'.cat = sb.cat ∧
        s'.out = sb.out ∧ s'.ih = sb.ih ∧ s'.ch = sb.ch ∧
        s'.reg omag ≤ max (sb.reg (grP ob)) (sb.reg (grN ob)) ∧ s'.reg osg ≤ 1 ∧ s'.reg osh = 0)) 6 := by
    intro sb hb
    exact (gFin_ok osg omag osh ob sb d1 d2 d3 (ne_of_nscr hsg vP (hl18 (by norm_num))).symm
      (ne_of_nscr hmg vP (hl18 (by norm_num))).symm (ne_of_nscr hsh vP (hl18 (by norm_num))).symm
      (ne_of_nscr hsg vN (hl18 (by norm_num))).symm (ne_of_nscr hmg vN (hl18 (by norm_num))).symm
      (ne_of_nscr hsh vN (hl18 (by norm_num))).symm a2).mono
      (fun s' h' => ⟨sb, hb.1, hb.2.1, h'⟩) le_rfl
  unfold gramP
  refine (Terminates.opThen (Terminates.opThen (Terminates.opThen
    (Terminates.seq hloop hfin)))).mono ?_ (gram_cost_le N Bo w)
  rintro s' ⟨sb, ⟨f, c, o, r, h, p, n, sm⟩, hkb, ev, fr, c', o', ih', ch', om, sg, sh⟩
  have hmax : max (sb.reg (grP ob)) (sb.reg (grN ob)) ≤ N * mb ^ 2 := max_le p n
  refine ⟨by rw [ev, sm]; rfl, ⟨fun q hq => ?_, by rw [c', c], by rw [o', o]⟩, fun q => ?_,
    ⟨by rw [ih']; exact h.1, by rw [ch', c']; exact c ▸ h.2⟩, by omega⟩
  · rw [fr q (fun e => hq (Or.inl e)) (fun e => hq (Or.inr (Or.inl e)))
      (fun e => hq (Or.inr (Or.inr (Or.inl e)))), f q (fun e => hq (Or.inr (Or.inr (Or.inr e))))]
  · by_cases e1 : q = osg
    · rw [e1]; omega
    by_cases e2 : q = omag
    · rw [e2]; omega
    by_cases e3 : q = osh
    · rw [e3, sh]; positivity
    rw [fr q e1 e2 e3]
    by_cases e4 : q = grK ob
    · rw [e4, hkb]; exact a3
    exact r q e4
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def rkK (tb : ℕ) : Reg := rg tb
def rkN1 (tb : ℕ) : Reg := rg (tb + 1)
def rkLb (tb : ℕ) : Reg := rg (tb + 2)
def rkR (tb : ℕ) : Reg := rg (tb + 3)
def rankBody (L : LibOps) (E : EngOps) (ent : EntCode) (oscr tb : ℕ) : Prog NR :=
  .seq (E.lowBit (gramP L ent) (18 + oscr) REB RDim (rkK tb) RK (rkLb tb) (tb + 8))
    (.ite (.lt (rkLb tb) RK) (.op (.mov (rkR tb) (rkK tb))) .skip)
def rankP (L : LibOps) (E : EngOps) (ent : EntCode) (oscr : ℕ) (out : Reg) (tb : ℕ) : Prog NR :=
  .seq (.op (.clr (rkK tb))) (.seq (.op (.mov (rkN1 tb) RDim)) (.seq (.op (.inc (rkN1 tb)))
    (.seq (.op (.clr (rkR tb))) (.seq (forUp (rkK tb) (rkN1 tb) (rankBody L E ent oscr tb))
      (.op (.mov out (rkR tb)))))))
def RInv (Pinv : St NR → Prop) (N tb tot : ℕ) (out : Reg) (s0 s : St NR) : Prop :=
  Pinv s ∧ s.reg RDim = N ∧ ∀ q, ¬ Scr tb tot q → q ≠ out → s.reg q = s0.reg q
theorem rinv_insens {Pinv : St NR → Prop} {N tb tot eb sz : ℕ} {out : Reg} {s0 : St NR}
    (hst : PStable Pinv tb tot eb sz [out]) (h0 : RInv Pinv N tb tot out s0 s0) {ob k : ℕ}
    (hI : Insens (RInv Pinv N tb tot out s0) ob k) : Insens Pinv ob k := by
  have claim : ∀ q, Scr ob k q → Scr tb tot q ∨ q = out := by
    intro q hq
    by_contra hc
    push_neg at hc
    have h2 := hI s0 { s0 with reg := Function.update s0.reg q (s0.reg q + 1) } h0
      (fun q' hq' => by
        have : q' ≠ q := fun e => hq' (e ▸ hq)
        simp [Function.update_of_ne this]) rfl rfl
    have := h2.2.2 q hc.1 hc.2
    simp at this
  intro s₁ s₂ hs hr hc ho
  refine hst s₁ s₂ hs (fun q hq hs' => hr q (fun h => ?_)) (by rw [hc]) ho (fun i _ => by rw [hc])
  rcases claim q h with h' | h'
  · exact hs' h'
  · exact hq (by simp [h'])
theorem rinv_stable {Pinv : St NR → Prop} {N tb tot eb sz : ℕ} {out : Reg} {s0 : St NR}
    (hst : PStable Pinv tb tot eb sz [out]) (hd : ¬ Scr tb tot RDim) {s s' : St NR}
    (hs : RInv Pinv N tb tot out s0 s) (hr : ∀ q, ¬ Scr tb tot q → q ≠ out → s'.reg q = s.reg q)
    (hl : s'.cat.length = s.cat.length) (ho : s'.out = s.out)
    (hc : ∀ i, (i < eb ∨ eb + sz ≤ i) → s'.cat.getD i false = s.cat.getD i false)
    (hRD : s'.reg RDim = s.reg RDim) : RInv Pinv N tb tot out s0 s' := by
  refine ⟨hst s s' hs.1 (fun q hq hs' => hr q hs' (by simpa using hq)) hl ho hc, by rw [hRD, hs.2.1],
    fun q hq hqo => by rw [hr q hq hqo, hs.2.2 q hq hqo]⟩
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
def RI (x : List Bool) (w : ℕ) (Pinv : St NR → Prop) (N tb tot : ℕ) (out : Reg) (s0 : St NR)
    (p : Polynomial ℤ) (k : ℕ) (st : St NR) : Prop :=
  RInv Pinv N tb tot out s0 st ∧ (∀ q, q ≠ rkK tb → st.reg q < 2 ^ w) ∧ HeadsOK x st ∧
  st.cat = s0.cat ∧ st.out = s0.out ∧ st.reg (rkR tb) = topNZ p k
theorem scr_eng {tb oscr : ℕ} {q : Reg} (h : Scr (tb + 8) (engScr + (18 + oscr)) q) :
    Scr tb (rkScr + oscr) q := by
  unfold Scr at *; simp only [engScr, rkScr] at *; omega
theorem rk_vals {tb oscr : ℕ} (h : tb + rkScr + oscr ≤ NR) :
    (rkK tb).val = tb ∧ (rkN1 tb).val = tb + 1 ∧ (rkLb tb).val = tb + 2 ∧ (rkR tb).val = tb + 3 := by
  simp only [rkScr] at h
  exact ⟨rg_val (by omega), rg_val (by omega), rg_val (by omega), rg_val (by omega)⟩
theorem low_nscr {tb k : ℕ} {q : Reg} (htb : 64 ≤ tb) (hq : q.val < 64) : ¬ Scr tb k q := by
  unfold Scr; omega
theorem rk_nscr_eng {tb oscr c : ℕ} {q : Reg} (h : q.val = tb + c) (hc : c < 8) :
    ¬ Scr (tb + 8) (engScr + (18 + oscr)) q := by
  unfold Scr; omega
theorem rk_scr {tb oscr c : ℕ} {q : Reg} (h : q.val = tb + c) (hc : c < 8) :
    Scr tb (rkScr + oscr) q := by
  unfold Scr; simp only [rkScr]; omega
theorem lt_cube (N : ℕ) : N + 1 < (N + 2) ^ 3 := by
  have : N + 2 ≤ (N + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  omega
theorem coeff_bound_lt (hCB : CharpolyRevBound) (N : ℕ) (M : ℕ → ℕ → ℤ) (mb K : ℕ)
    (hBd : ∀ i j, i < N → j < N → |M i j| ≤ mb) (hK : (N * (N * mb ^ 2) + 1) ^ N < 2 ^ K) (k : ℕ) :
    |((matOf N (gramF N M)).charpolyRev.coeff k)| < 2 ^ K := by
  have h := hCB (matOf N (gramF N M)) (N * mb ^ 2)
    (fun i j => gramF_bound N M mb hBd i j i.2 j.2) k
  have hK' : (((N * (N * mb ^ 2) + 1 : ℕ) : ℤ)) ^ N < 2 ^ K := by exact_mod_cast hK
  exact lt_of_le_of_lt h hK'
section
variable {x : List Bool} {w : ℕ}
set_option maxHeartbeats 1000000 in
theorem rank_body (L : LibOps) (E : EngOps) (hL : LibOK L) (hE : EngOK E) (hCB : CharpolyRevBound)
    (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop) (M : ℕ → ℕ → ℤ) (mb Bo : ℕ) (out : Reg)
    (tb : ℕ) (s0 : St NR) (N K : ℕ) (hN : s0.reg RDim = N) (hKe : s0.reg RK = K)
    (hpre : RkPre E x w Pinv oscr tb out s0) (hent : EntOKZ x w ent oscr Pinv N M Bo)
    (hBd : ∀ i j, i < N → j < N → |M i j| ≤ mb) (hw : 4 * (N + 1) * (mb + 1) ^ 2 < 2 ^ w)
    (hK : (N * (N * mb ^ 2) + 1) ^ N < 2 ^ K) (k : ℕ) (st : St NR) (hk : k < N + 1)
    (hI : RI x w Pinv N tb (rkScr + oscr) out s0 (matOf N (gramF N M)).charpolyRev k st)
    (hkk : st.reg (rkK tb) = k) (hn : st.reg (rkN1 tb) = N + 1) :
    Terminates x w (rankBody L E ent oscr tb) st
      (fun s' => RI x w Pinv N tb (rkScr + oscr) out s0 (matOf N (gramF N M)).charpolyRev (k + 1) s' ∧
        s'.reg (rkK tb) = k ∧ s'.reg (rkN1 tb) = N + 1)
      (4 * (K + 2) * engCost N K (s0.cat.length + w + gCost N Bo w + 2) + (1 + 1)) := by
  obtain ⟨htb, htbN, hout, hout64, hst, hP0, hR0, hH0, hK1, hsz, hcl, hd3⟩ := hpre
  obtain ⟨hRI, hreg, hH, hcat, hO, hrr⟩ := hI
  obtain ⟨vK, vN1, vLb, vR⟩ := rk_vals htbN
  have vK0 : (rkK tb).val = tb + 0 := vK
  set p := (matOf N (gramF N M)).charpolyRev with hp
  have hNw : N + 1 < 2 ^ w := by rw [hN] at hd3; exact lt_trans (lt_cube N) hd3
  have hRO : RegOK w st := fun q => if h : q = rkK tb then by rw [h, hkk]; omega else hreg q h
  have hdim : ¬ Scr tb (rkScr + oscr) RDim := low_nscr htb (by rw [RDim_val]; norm_num)
  have hsREB : st.reg REB = s0.reg REB :=
    hRI.2.2 REB (low_nscr htb (by rw [REB_val]; norm_num)) (fun e => by rw [← e, REB_val] at hout64; omega)
  have hsRK : st.reg RK = K := by
    rw [hRI.2.2 RK (low_nscr htb (by rw [RK_val]; norm_num)) (fun e => by rw [← e, RK_val] at hout64; omega), hKe]
  have hsRD : st.reg RDim = N := hRI.2.1
  have h00 : RInv Pinv N tb (rkScr + oscr) out s0 s0 := ⟨hP0, hN, fun _ _ _ => rfl⟩
  have hgram := gramP_ok L hL ent oscr Pinv (RInv Pinv N tb (rkScr + oscr) out s0) N M mb Bo hent
    hBd hw (fun s hs => ⟨hs.1, hs.2.1⟩) (fun ob _ _ hI => rinv_insens hst h00 hI)
  have hlb := hE.lowBit x w (gramP L ent) (18 + oscr) (RInv Pinv N tb (rkScr + oscr) out s0)
    (gramF N M) (gCost N Bo w) REB RDim (rkK tb) RK (rkLb tb) (tb + 8) st
    (by simp only [engScr, rkScr] at htbN ⊢; omega)
    (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact low_nscr (by omega) (by rw [REB_val]; norm_num)
      · exact low_nscr (by omega) (by rw [RDim_val]; norm_num)
      · exact rk_nscr_eng vK0 (by norm_num)
      · exact low_nscr (by omega) (by rw [RK_val]; norm_num)
      · exact rk_nscr_eng vLb (by norm_num))
    (by
      intro hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h
      · have := congrArg Fin.val h; rw [vLb, REB_val] at this; omega
      · have := congrArg Fin.val h; rw [vLb, RDim_val] at this; omega
      · have := congrArg Fin.val h; rw [vLb, vK] at this; omega
      · have := congrArg Fin.val h; rw [vLb, RK_val] at this; omega)
    (by rw [hsRD]; exact hgram)
    (by
      intro s s' hs hr hl ho hc
      rw [hsREB, hsRD, hsRK, ← hN, ← hKe] at hc
      exact rinv_stable hst hdim hs (fun q hq _ => hr q (fun h => hq (scr_eng h))) hl ho hc
        (hr RDim (low_nscr (by omega) (by rw [RDim_val]; norm_num))))
    (by
      intro s s' hs hr hc ho
      refine rinv_stable hst hdim hs (fun q hq _ => hr q (fun e => hq (e ▸ rk_scr vLb (by norm_num)))
        (fun h => hq (scr_eng h))) (by rw [hc]) ho (fun i _ => by rw [hc]) ?_
      exact hr RDim (fun e => by have := congrArg Fin.val e; rw [vLb, RDim_val] at this; omega)
        (low_nscr (by omega) (by rw [RDim_val]; norm_num)))
    hRI hRO hH (by rw [hsRK]; rw [← hKe]; exact hK1)
    (by rw [hsREB, hsRD, hsRK, ← hN, ← hKe]; rw [hcat]; exact hsz)
    (by rw [hcat]; exact hcl) (by rw [hsRD, ← hN]; exact hd3) (by rw [hkk, hsRD]; omega)
  refine Terminates.seq (hlb.mono (fun s h => h) (by rw [hsRD, hsRK, hcat])) (fun s1 h1 => ?_)
  obtain ⟨hv1, hf1, hc1, ho1, hR1, hH1⟩ := h1
  rw [hsRK, hsRD, hkk] at hv1
  have hcb := coeff_bound_lt hCB N M mb K hBd hK k
  rw [lowBitZ_eq_detVal hcb] at hv1
  have keep1 : ∀ q, q ≠ rkLb tb → ¬ Scr (tb + 8) (engScr + (18 + oscr)) q → s1.reg q = st.reg q :=
    fun q a b => hf1 q a b
  have hk1 : s1.reg (rkK tb) = k := by
    rw [keep1 _ (fun e => by have := congrArg Fin.val e; rw [vK, vLb] at this; omega)
      (rk_nscr_eng vK0 (by norm_num)), hkk]
  have hn1 : s1.reg (rkN1 tb) = N + 1 := by
    rw [keep1 _ (fun e => by have := congrArg Fin.val e; rw [vN1, vLb] at this; omega)
      (rk_nscr_eng vN1 (by norm_num)), hn]
  have hRK1 : s1.reg RK = K := by
    rw [keep1 _ (fun e => by have := congrArg Fin.val e; rw [RK_val, vLb] at this; omega)
      (low_nscr (by omega) (by rw [RK_val]; norm_num)), hsRK]
  have hRI1 : RInv Pinv N tb (rkScr + oscr) out s0 s1 :=
    rinv_stable hst hdim hRI (fun q hq _ => keep1 q (fun e => hq (e ▸ rk_scr vLb (by norm_num)))
      (fun h => hq (scr_eng h))) (by rw [hc1]) ho1 (fun i _ => by rw [hc1])
      (keep1 RDim (fun e => by have := congrArg Fin.val e; rw [vLb, RDim_val] at this; omega)
        (low_nscr (by omega) (by rw [RDim_val]; norm_num)))
  have hRr1 : s1.reg (rkR tb) = topNZ p k := by
    rw [keep1 _ (fun e => by have := congrArg Fin.val e; rw [vR, vLb] at this; omega)
      (rk_nscr_eng vR (by norm_num)), hrr]
  have hrK : rkR tb ≠ rkK tb := fun e => by have := congrArg Fin.val e; rw [vR, vK] at this; omega
  have hrN : rkR tb ≠ rkN1 tb := fun e => by have := congrArg Fin.val e; rw [vR, vN1] at this; omega
  have hRDr : RDim ≠ rkR tb := fun e => by have := congrArg Fin.val e; rw [vR, RDim_val] at this; omega
  have hRO1 : ∀ q, q ≠ rkK tb → s1.reg q < 2 ^ w := fun q _ => hR1 q
  refine Terminates.ite (fun hc => Terminates.op' ?_) (fun hc => Terminates.skip ?_)
  · simp only [Cond.eval, decide_eq_true_eq] at hc
    rw [hv1, hRK1, detVal_lt_iff hcb] at hc
    simp only [Op.sem]
    refine ⟨⟨?_, fun q hq => ?_, ⟨hH1.1, hH1.2⟩, by rw [setReg_cat, hc1, hcat], by rw [setReg_out, ho1, hO], ?_⟩, ?_, ?_⟩
    · refine rinv_stable hst hdim hRI1 (fun q hq _ => ?_) rfl rfl (fun _ _ => rfl) (setReg_reg_ne _ _ hRDr)
      exact setReg_reg_ne _ _ (fun e => hq (e ▸ rk_scr vR (by norm_num)))
    · by_cases e : q = rkR tb
      · rw [e, setReg_reg_self, hk1]; omega
      · rw [setReg_reg_ne _ _ e]; exact hRO1 q hq
    · rw [setReg_reg_self, hk1, topNZ_succ, if_pos hc]
    · rw [setReg_reg_ne _ _ hrK.symm]; exact hk1
    · rw [setReg_reg_ne _ _ hrN.symm]; exact hn1
  · simp only [Cond.eval, decide_eq_false_iff_not] at hc
    rw [hv1, hRK1, detVal_lt_iff hcb, not_not] at hc
    exact ⟨⟨hRI1, hRO1, hH1, by rw [hc1, hcat], by rw [ho1, hO], by rw [hRr1, topNZ_succ, if_neg (by simpa using hc)]⟩, hk1, hn1⟩
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem engCost_pos (d K m : ℕ) (hm : 1 ≤ m) : 1 ≤ engCost d K m := by
  unfold engCost
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))
theorem rank_cost_abs (N K E0 E' : ℕ) (hE : E0 ≤ E') (hE1 : 1 ≤ E') :
    1 + (1 + (1 + (1 + ((N + 1 - 0 + 1) * (4 * (K + 2) * E0 + (1 + 1) + 2) + 1)))) ≤
      1000 * (N + 2) * (K + 2) * E' := by
  have h0 : 1 ≤ (K + 2) * E' := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h1 : 4 * (K + 2) * E0 + (1 + 1) + 2 ≤ 8 * ((K + 2) * E') := by
    have : 4 * (K + 2) * E0 ≤ 4 * ((K + 2) * E') := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
    omega
  rw [Nat.sub_zero]
  have h2 : (N + 1 + 1) * (4 * (K + 2) * E0 + (1 + 1) + 2) ≤ (N + 2) * (8 * ((K + 2) * E')) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : 1 ≤ (N + 2) * ((K + 2) * E') := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h4 : (N + 2) * (8 * ((K + 2) * E')) = 8 * ((N + 2) * ((K + 2) * E')) := by ring
  have h5 : 1000 * (N + 2) * (K + 2) * E' = 1000 * ((N + 2) * ((K + 2) * E')) := by ring
  rw [h5]; omega
theorem gcost_le (N C w Bo : ℕ) : C + w + gCost N Bo w + 2 ≤ 200 * (N + 2) * (C + w + Bo + 2) := by
  unfold gCost
  have h1 : (N + 2) * (2 * Bo + 20 * (w + 2) + 10) ≤ (N + 2) * (50 * (C + w + Bo + 2)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : C + w + Bo + 2 ≤ (N + 2) * (C + w + Bo + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : 200 * (N + 2) * (C + w + Bo + 2) = 50 * ((N + 2) * (C + w + Bo + 2)) +
      150 * ((N + 2) * (C + w + Bo + 2)) := by ring
  have h4 : (N + 2) * (50 * (C + w + Bo + 2)) = 50 * ((N + 2) * (C + w + Bo + 2)) := by ring
  omega
theorem rank_cost_le (N K C w Bo : ℕ) :
    1 + (1 + (1 + (1 + ((N + 1 - 0 + 1) * (4 * (K + 2) * engCost N K (C + w + gCost N Bo w + 2) +
      (1 + 1) + 2) + 1)))) ≤ rkCost N K (C + w + Bo + 2) := by
  unfold rkCost
  exact rank_cost_abs N K _ _ (engCost_mono (gcost_le N C w Bo))
    (engCost_pos _ _ _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))))
section
variable {x : List Bool} {w : ℕ}
set_option maxHeartbeats 1000000 in
theorem rankP_ok (L : LibOps) (E : EngOps) (hL : LibOK L) (hE : EngOK E) (hCB : CharpolyRevBound)
    (hRV : RankViaCharpolyRev) (ent : EntCode) (oscr : ℕ) (Pinv : St NR → Prop)
    (M : ℕ → ℕ → ℤ) (mB Bo : ℕ) (out : Reg) (tb : ℕ) (s : St NR)
    (hpre : RkPre E x w Pinv oscr tb out s) (hent : EntOKZ x w ent oscr Pinv (s.reg RDim) M Bo)
    (hBd : ∀ i j, i < s.reg RDim → j < s.reg RDim → |M i j| ≤ mB)
    (hw : 4 * (s.reg RDim + 1) * (mB + 1) ^ 2 < 2 ^ w)
    (hK : (s.reg RDim * (s.reg RDim * mB ^ 2) + 1) ^ s.reg RDim < 2 ^ s.reg RK) :
    Terminates x w (rankP L E ent oscr out tb) s
      (fun s' => s'.reg out = ((matOf (s.reg RDim) M).map (Int.cast : ℤ → ℚ)).rank ∧
        RkPost x w tb (rkScr + oscr) out s s')
      (rkCost (s.reg RDim) (s.reg RK) (s.cat.length + w + Bo + 2)) := by
  generalize hN : s.reg RDim = N at hent hBd hw hK ⊢
  generalize hKe : s.reg RK = K at hK ⊢
  have hpre' := hpre
  obtain ⟨htb, htbN, hout, hout64, hst, hP0, hR0, hH0, hK1, hsz, hcl, hd3⟩ := hpre'
  obtain ⟨vK, vN1, vLb, vR⟩ := rk_vals htbN
  set p := (matOf N (gramF N M)).charpolyRev with hp
  have hNw : N + 1 < 2 ^ w := by rw [hN] at hd3; exact lt_trans (lt_cube N) hd3
  have hdim : ¬ Scr tb (rkScr + oscr) RDim := low_nscr htb (by rw [RDim_val]; norm_num)
  have nK : RDim ≠ rkK tb := fun e => by have := congrArg Fin.val e; rw [vK, RDim_val] at this; omega
  have nN1 : RDim ≠ rkN1 tb := fun e => by have := congrArg Fin.val e; rw [vN1, RDim_val] at this; omega
  have nR : RDim ≠ rkR tb := fun e => by have := congrArg Fin.val e; rw [vR, RDim_val] at this; omega
  have kN1 : rkK tb ≠ rkN1 tb := fun e => by have := congrArg Fin.val e; rw [vK, vN1] at this; omega
  have kR : rkK tb ≠ rkR tb := fun e => by have := congrArg Fin.val e; rw [vK, vR] at this; omega
  have N1R : rkN1 tb ≠ rkR tb := fun e => by have := congrArg Fin.val e; rw [vN1, vR] at this; omega
  have vK0 : (rkK tb).val = tb + 0 := vK
  have sK := rk_scr (oscr := oscr) vK0 (by norm_num)
  have sN1 := rk_scr (oscr := oscr) vN1 (by norm_num)
  have sR := rk_scr (oscr := oscr) vR (by norm_num)
  set sa := (Op.clr (rkR tb)).sem x w ((Op.inc (rkN1 tb)).sem x w ((Op.mov (rkN1 tb) RDim).sem x w
    ((Op.clr (rkK tb)).sem x w s))) with hsa
  have saK : sa.reg (rkK tb) = 0 := by
    simp only [hsa, Op.sem]; rw [setReg_reg_ne _ _ kR, setReg_reg_ne _ _ kN1, setReg_reg_ne _ _ kN1,
      setReg_reg_self]
  have saN1 : sa.reg (rkN1 tb) = N + 1 := by
    simp only [hsa, Op.sem]; rw [setReg_reg_ne _ _ N1R, setReg_reg_self, setReg_reg_self,
      setReg_reg_ne _ _ nK, hN, Nat.mod_eq_of_lt hNw]
  have saR : sa.reg (rkR tb) = 0 := by simp only [hsa, Op.sem]; rw [setReg_reg_self]
  have saFr : ∀ q, q ≠ rkK tb → q ≠ rkN1 tb → q ≠ rkR tb → sa.reg q = s.reg q := by
    intro q a b c; simp only [hsa, Op.sem]
    rw [setReg_reg_ne _ _ c, setReg_reg_ne _ _ b, setReg_reg_ne _ _ b, setReg_reg_ne _ _ a]
  have h00 : RInv Pinv N tb (rkScr + oscr) out s s := ⟨hP0, hN, fun _ _ _ => rfl⟩
  have frScr : ∀ q, ¬ Scr tb (rkScr + oscr) q → sa.reg q = s.reg q := fun q hq =>
    saFr q (fun e => hq (e ▸ sK)) (fun e => hq (e ▸ sN1)) (fun e => hq (e ▸ sR))
  have hIa : RI x w Pinv N tb (rkScr + oscr) out s p 0 sa := by
    refine ⟨rinv_stable hst hdim h00 (fun q hq _ => frScr q hq) rfl rfl (fun _ _ => rfl)
      (frScr _ hdim), fun q _ => ?_, hH0, rfl, rfl, by rw [saR, topNZ_zero]⟩
    by_cases a : q = rkN1 tb
    · rw [a, saN1]; exact hNw
    by_cases b : q = rkR tb
    · rw [b, saR]; positivity
    by_cases c : q = rkK tb
    · rw [c, saK]; positivity
    rw [saFr q c a b]; exact hR0 q
  have hIi : ∀ k st v, RI x w Pinv N tb (rkScr + oscr) out s p k st →
      RI x w Pinv N tb (rkScr + oscr) out s p k (setReg st (rkK tb) v) := by
    intro k st v ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨rinv_stable hst hdim h1 (fun q hq _ => setReg_reg_ne _ _ (fun e => hq (e ▸ sK))) rfl rfl
      (fun _ _ => rfl) (setReg_reg_ne _ _ nK), fun q hq => by rw [setReg_reg_ne _ _ hq]; exact h2 q hq,
      h3, h4, h5, by rw [setReg_reg_ne _ _ kR.symm]; exact h6⟩
  have hloop := Terminates.forUp (x := x) (w := w) (i := rkK tb) (n := rkN1 tb)
    (body := rankBody L E ent oscr tb) (RI x w Pinv N tb (rkScr + oscr) out s p) (N + 1) _ hNw hIi
    (fun k st hk hI hkk hn => rank_body L E hL hE hCB ent oscr Pinv M mB Bo out tb s N K hN hKe hpre
      hent hBd hw hK k st hk hI hkk hn) 0 sa (Nat.zero_le _) hIa saK saN1
  unfold rankP
  refine (Terminates.opThen (Terminates.opThen (Terminates.opThen (Terminates.opThen
    (Terminates.seq hloop (fun sb hb => Terminates.op' (o := .mov out (rkR tb)) (s := sb)
      (Q := fun s' => s'.reg out = ((matOf N M).map (Int.cast : ℤ → ℚ)).rank ∧
        RkPost x w tb (rkScr + oscr) out s s') ?_)))))).mono (fun _ h => h)
    (rank_cost_le N K s.cat.length w Bo)
  obtain ⟨⟨hRb, hregb, hHb, hcb, hob, hrb⟩, hkb, -⟩ := hb
  simp only [Op.sem]
  have hrank : sb.reg (rkR tb) = ((matOf N M).map (Int.cast : ℤ → ℚ)).rank := by
    rw [hrb, topNZ_eq_natDegree _ _ (charpolyRev_natDegree_le _ _), matOf_gram, hRV]
  refine ⟨by rw [setReg_reg_self, hrank], fun q hq hs' => ?_, by rw [setReg_cat, hcb],
    by rw [setReg_out, hob], fun q => ?_, ⟨hHb.1, hHb.2⟩⟩
  · rw [setReg_reg_ne _ _ hq]; exact hRb.2.2 q hs' hq
  · by_cases e : q = out
    · rw [e, setReg_reg_self]; exact hregb _ kR.symm
    rw [setReg_reg_ne _ _ e]
    by_cases e2 : q = rkK tb
    · rw [e2, hkb]; exact hNw
    exact hregb q e2
end
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def mkRank (L : LibOps) (E : EngOps) : RankOps where
  rank := rankP L E
  vdet := vdetP E
theorem mkRank_ok (L : LibOps) (E : EngOps) (hL : LibOK L) (hE : EngOK E) :
    RankOK E (mkRank L E) where
  rank hCB hRV x w ent oscr Pinv M mB Bo out tb s hpre hent hBd hw hK :=
    rankP_ok L E hL hE hCB hRV ent oscr Pinv M mB Bo out tb s hpre hent hBd hw hK
  vdet x w ent oscr Pinv M Bo out tb s hpre hent hdet :=
    vdetP_ok E hE x w ent oscr Pinv M Bo out tb s hpre hent hdet
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
def bv (b : Bool) : ℕ := if b then 1 else 0
def sig (add : Bool) : ℤ := if add then 1 else -1
theorem bitsVal_succ (cat : List Bool) (a L : ℕ) :
    bitsVal cat a (L + 1) = bitsVal cat a L + bv (cat.getD (a + L) false) * 2 ^ L := by
  unfold bitsVal; rw [sum_range_succ]; simp only [bv]; split <;> simp
theorem bitsVal_zero (cat : List Bool) (a : ℕ) : bitsVal cat a 0 = 0 := by simp [bitsVal]
theorem bv_le_one (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]
theorem bitsVal_lt (cat : List Bool) (a L : ℕ) : bitsVal cat a L < 2 ^ L := by
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
    rw [bitsVal_succ, pow_succ]
    have := bv_le_one (cat.getD (a + L) false)
    have : bv (cat.getD (a + L) false) * 2 ^ L ≤ 2 ^ L := by nlinarith
    omega
theorem bitsVal_congr {c1 c2 : List Bool} {a L : ℕ}
    (h : ∀ t < L, c1.getD (a + t) false = c2.getD (a + t) false) :
    bitsVal c1 a L = bitsVal c2 a L := by
  unfold bitsVal
  refine sum_congr rfl (fun t ht => ?_)
  rw [h t (mem_range.mp ht)]
theorem bitsVal_split (cat : List Bool) (a i L : ℕ) :
    bitsVal cat a (i + L) = bitsVal cat a i + 2 ^ i * bitsVal cat (a + i) L := by
  induction L with
  | zero => simp [bitsVal]
  | succ L ih =>
    rw [← Nat.add_assoc, bitsVal_succ, ih, bitsVal_succ, pow_add, Nat.add_assoc a i L]
    ring
theorem bitsVal_succ' (cat : List Bool) (a L : ℕ) :
    bitsVal cat a (1 + L) = bv (cat.getD a false) + 2 * bitsVal cat (a + 1) L := by
  rw [bitsVal_split, bitsVal_succ, bitsVal_zero]; simp
theorem testBit_bitsVal (cat : List Bool) (a L t : ℕ) (ht : t < L) :
    (bitsVal cat a L).testBit t = cat.getD (a + t) false := by
  induction t generalizing a L with
  | zero =>
    obtain ⟨L, rfl⟩ : ∃ L', L = 1 + L' := ⟨L - 1, by omega⟩
    rw [bitsVal_succ', Nat.testBit_zero]
    cases h : cat.getD a false <;> simp [bv] <;> omega
  | succ t ih =>
    obtain ⟨L, rfl⟩ : ∃ L', L = 1 + L' := ⟨L - 1, by omega⟩
    rw [bitsVal_succ', Nat.testBit_succ]
    have : (bv (cat.getD a false) + 2 * bitsVal cat (a + 1) L) / 2 = bitsVal cat (a + 1) L := by
      have := bv_le_one (cat.getD a false); omega
    rw [this, ih (a + 1) L (by omega)]
    congr 1; omega
theorem getD_eq_iff_get {C : List Bool} {q : ℕ} (hq : q < C.length) : C.getD q false = C[q] := by
  simp [List.getD_eq_getElem?_getD, hq]
theorem eq_bitsSet_of {C C0 : List Bool} {a L v : ℕ} (hlen : C.length = C0.length)
    (hout : ∀ q, ¬ (a ≤ q ∧ q < a + L) → C.getD q false = C0.getD q false)
    (hin : ∀ t < L, a + t < C0.length → C.getD (a + t) false = v.testBit t) :
    C = bitsSet C0 a L v := by
  apply List.ext_getElem
  · simp [bitsSet, hlen]
  · intro q h1 h2
    simp only [bitsSet, List.getElem_mapIdx]
    split_ifs with hq
    · have := hin (q - a) (by omega) (by omega)
      rw [show a + (q - a) = q by omega, getD_eq_iff_get h1] at this
      exact this
    · have := hout q hq
      rw [getD_eq_iff_get h1, getD_eq_iff_get (by omega)] at this
      exact this
theorem sum_bits_eq_mod (n K : ℕ) : ∑ t ∈ range K, bv (n.testBit t) * 2 ^ t = n % 2 ^ K := by
  induction K with
  | zero => simp [Nat.mod_one]
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have : n / 2 ^ K % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : n / 2 ^ K % 2 = 0 ∨ n / 2 ^ K % 2 = 1) with h | h <;> simp [bv, h] <;> ring
def stepOut (add : Bool) (o v c : Bool) : Bool × Bool :=
  if v = c then (o, c) else (!o, if add then o else !o)
theorem stepOut_spec (add o v c : Bool) :
    (bv (stepOut add o v c).1 : ℤ) + sig add * 2 * bv (stepOut add o v c).2 =
      bv o + sig add * (bv v + bv c) := by
  cases add <;> cases o <;> cases v <;> cases c <;> simp [stepOut, bv, sig] <;> norm_num
def PassInv (C0 : List Bool) (p : ℕ) (add : Bool) (src : ℕ → Bool) (t : ℕ) (C : List Bool)
    (c : Bool) : Prop :=
  C.length = C0.length ∧ (∀ q, ¬ (p ≤ q ∧ q < p + t) → C.getD q false = C0.getD q false) ∧
  (bitsVal C p t : ℤ) + sig add * 2 ^ t * bv c =
    bitsVal C0 p t + sig add * ∑ u ∈ range t, (bv (src u) * 2 ^ u : ℕ)
theorem passInv_zero (C0 : List Bool) (p : ℕ) (add : Bool) (src : ℕ → Bool) :
    PassInv C0 p add src 0 C0 false := by
  refine ⟨rfl, fun _ _ => rfl, ?_⟩; simp [bitsVal, bv]
theorem getD_set_ne {C : List Bool} {i q : ℕ} {b : Bool} (h : q ≠ i) :
    (C.set i b).getD q false = C.getD q false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h]
theorem getD_set_self {C : List Bool} {i : ℕ} {b : Bool} (h : i < C.length) :
    (C.set i b).getD i false = b := by
  simp [List.getD_eq_getElem?_getD, h]
theorem passInv_step {C0 C : List Bool} {p : ℕ} {add : Bool} {src : ℕ → Bool} {t : ℕ} {c : Bool}
    (hI : PassInv C0 p add src t C c) (hp : p + t < C0.length) :
    PassInv C0 p add src (t + 1)
      (C.set (p + t) (stepOut add (C.getD (p + t) false) (src t) c).1)
      (stepOut add (C.getD (p + t) false) (src t) c).2 := by
  obtain ⟨hlen, hout, hval⟩ := hI
  have hC0 : C.getD (p + t) false = C0.getD (p + t) false := hout _ (by omega)
  refine ⟨by simp [hlen], fun q hq => ?_, ?_⟩
  · rw [getD_set_ne (by omega)]; exact hout q (by omega)
  · have hcong : bitsVal (C.set (p + t) (stepOut add (C.getD (p + t) false) (src t) c).1) p t =
        bitsVal C p t := bitsVal_congr (fun u hu => getD_set_ne (by omega))
    rw [bitsVal_succ, bitsVal_succ, hcong, getD_set_self (by omega), sum_range_succ]
    have hs := stepOut_spec add (C.getD (p + t) false) (src t) c
    rw [← hC0]
    push_cast at hval ⊢
    linear_combination hval + 2 ^ t * hs
theorem passInv_final {C0 C : List Bool} {p L : ℕ} {add : Bool} {src : ℕ → Bool} {c : Bool}
    (hI : PassInv C0 p add src L C c) (hp : p + L ≤ C0.length) :
    C = bitsSet C0 p L ((((bitsVal C0 p L : ℤ) +
      sig add * ∑ u ∈ range L, (bv (src u) * 2 ^ u : ℕ)) % 2 ^ L).toNat) := by
  obtain ⟨hlen, hout, hval⟩ := hI
  have hv : (((bitsVal C0 p L : ℤ) + sig add * ∑ u ∈ range L, (bv (src u) * 2 ^ u : ℕ)) % 2 ^ L).toNat
      = bitsVal C p L := by
    rw [← hval]
    have h1 : ((bitsVal C p L : ℤ) + sig add * 2 ^ L * bv c) % 2 ^ L = (bitsVal C p L : ℤ) := by
      rw [show (bitsVal C p L : ℤ) + sig add * 2 ^ L * bv c =
        (bitsVal C p L : ℤ) + (sig add * bv c) * 2 ^ L by ring, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast bitsVal_lt C p L)
    rw [h1]; simp
  rw [hv]
  exact eq_bitsSet_of hlen hout (fun t ht _ => (testBit_bitsVal C p L t ht).symm)
theorem window_update (low high i K : ℕ) (d S : ℤ) (hi : i ≤ K) (hlow : low < 2 ^ i)
    (hS : S % 2 ^ (K - i) = d % 2 ^ (K - i)) :
    ((low + 2 ^ i * ((high + S) % 2 ^ (K - i)).toNat : ℕ) : ℤ) =
      ((low + 2 ^ i * high : ℕ) + 2 ^ i * d) % 2 ^ K := by
  have hM : (0 : ℤ) < 2 ^ (K - i) := by positivity
  have hPM : (2 : ℤ) ^ K = 2 ^ i * 2 ^ (K - i) := by rw [← pow_add]; congr 1; omega
  have hr0 : 0 ≤ ((high : ℤ) + S) % 2 ^ (K - i) := Int.emod_nonneg _ hM.ne'
  have hr1 : ((high : ℤ) + S) % 2 ^ (K - i) < 2 ^ (K - i) := Int.emod_lt_of_pos _ hM
  have hcast : (((((high : ℤ) + S) % 2 ^ (K - i)).toNat : ℕ) : ℤ) = ((high : ℤ) + S) % 2 ^ (K - i) :=
    Int.toNat_of_nonneg hr0
  push_cast
  rw [hcast]
  have hlowZ : (low : ℤ) < 2 ^ i := by exact_mod_cast hlow
  have hP : (0 : ℤ) < 2 ^ i := by positivity
  set r := ((high : ℤ) + S) % 2 ^ (K - i)
  have hL0 : 0 ≤ (low : ℤ) + 2 ^ i * r := by positivity
  have hL1 : (low : ℤ) + 2 ^ i * r < 2 ^ K := by
    rw [hPM]; nlinarith
  symm
  rw [← Int.emod_eq_of_lt hL0 hL1]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  have hd : ((high : ℤ) + d - r) % 2 ^ (K - i) = 0 := by
    have hb : r % 2 ^ (K - i) = ((high : ℤ) + d) % 2 ^ (K - i) := by
      simp only [r, Int.emod_emod_of_dvd _ (dvd_refl _)]
      rw [Int.add_emod, hS, ← Int.add_emod]
    rw [Int.sub_emod, hb, Int.sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hd
  rw [show (low : ℤ) + 2 ^ i * high + 2 ^ i * d - (low + 2 ^ i * r) = 2 ^ K * k by
    rw [hPM]; linear_combination 2 ^ i * hk]
  exact Int.mul_emod_right _ _
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def sR (tb j : ℕ) : Reg := rg (tb + j)
theorem sR_val {tb j : ℕ} (h : tb + kScr ≤ NR) (hj : j < kScr) : (sR tb j).val = tb + j :=
  Nat.mod_eq_of_lt (by omega)
theorem sR_ne {tb i j : ℕ} (h : tb + kScr ≤ NR) (hi : i < kScr) (hj : j < kScr) (hij : i ≠ j) :
    sR tb i ≠ sR tb j := by
  intro he; have := congrArg Fin.val he; rw [sR_val h hi, sR_val h hj] at this; omega
theorem ne_sR {tb j : ℕ} {q : Reg} (hq : ¬ Scr tb kScr q) (h : tb + kScr ≤ NR) (hj : j < kScr) :
    q ≠ sR tb j := by
  rintro rfl; apply hq; unfold Scr; rw [sR_val h hj]; omega
theorem scr_sR {tb j : ℕ} (h : tb + kScr ≤ NR) (hj : j < kScr) : Scr tb kScr (sR tb j) := by
  unfold Scr; rw [sR_val h hj]; omega
@[simp] theorem kset_self (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).reg r = v := by
  simp [setReg]
theorem kset_ne (s : St NR) {r q : Reg} (v : ℕ) (h : q ≠ r) : (setReg s r v).reg q = s.reg q := by
  simp [setReg, Function.update_of_ne h]
@[simp] theorem kset_ih (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ih = s.ih := rfl
@[simp] theorem kset_ch (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).ch = s.ch := rfl
@[simp] theorem kset_cat (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).cat = s.cat := rfl
@[simp] theorem kset_out (s : St NR) (r : Reg) (v : ℕ) : (setReg s r v).out = s.out := rfl
theorem T_iteT {c : Cond NR} {P P' : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = true) (h : Terminates x w P s Q B) :
    Terminates x w (.ite c P P') s Q (B + 1) := by
  obtain ⟨s', t, he, hq, ht⟩ := h; exact ⟨s', t + 1, .iteT hc he, hq, by omega⟩
theorem T_iteF {c : Cond NR} {P P' : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (hc : c.eval x s = false) (h : Terminates x w P' s Q B) :
    Terminates x w (.ite c P P') s Q (B + 1) := by
  obtain ⟨s', t, he, hq, ht⟩ := h; exact ⟨s', t + 1, .iteF hc he, hq, by omega⟩
theorem T_opseq {o : Op NR} {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B : ℕ}
    (h : Terminates x w P (o.sem x w s) Q B) : Terminates x w (.seq (.op o) P) s Q (1 + B) :=
  Terminates.seq (Terminates.op (Q := fun s' => s' = o.sem x w s) rfl le_rfl) (fun s' h' => h' ▸ h)
theorem T_op {o : Op NR} {s : St NR} {Q : St NR → Prop} (h : Q (o.sem x w s)) :
    Terminates x w (.op o) s Q 1 := Terminates.op h le_rfl
theorem T_skip {s : St NR} {Q : St NR → Prop} (h : Q s) : Terminates x w (.skip : Prog NR) s Q 0 :=
  Terminates.skip h
def seek (k pos : Reg) : Prog NR :=
  .seq (.loop (.neg .catOrigin) (.op .catL)) (.seq (.op (.clr k)) (forUp k pos (.op .catR)))
def SeekPost (k : Reg) (P : ℕ) (s s' : St NR) : Prop :=
  s'.ch = P ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ s'.reg k = P ∧ ∀ q, q ≠ k → s'.reg q = s.reg q
theorem seek_spec (k pos : Reg) (hkp : k ≠ pos) (s : St NR) (hpos : s.reg pos ≤ s.cat.length)
    (hw : s.reg pos < 2 ^ w) :
    Terminates x w (seek k pos) s (SeekPost k (s.reg pos) s) (2 * s.ch + 3 * s.reg pos + 6) := by
  have hL := Terminates.loop (x := x) (w := w) (c := .neg .catOrigin) (p := .op .catL)
    (fun s' => s'.cat = s.cat ∧ s'.reg = s.reg ∧ s'.out = s.out) (fun s' => s'.ch) 1
    (by
      rintro s' ⟨h1, h2, h3⟩ hc
      simp only [Cond.eval, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
      exact T_op ⟨⟨h1, h2, h3⟩, by simp [Op.sem]; omega⟩)
    s ⟨rfl, rfl, rfl⟩
  have hB : (s.ch + 1) * (1 + 1) = 2 * s.ch + 2 := by ring
  rw [hB] at hL
  refine (Terminates.seq hL (fun s1 hs1 => ?_)).mono (fun _ h => h) (show _ ≤ _ by omega :
    2 * s.ch + 2 + (1 + (s.reg pos - 0 + 1) * (1 + 2)) ≤ 2 * s.ch + 3 * s.reg pos + 6)
  obtain ⟨⟨h1, h2, h3⟩, hc⟩ := hs1
  simp only [Cond.eval, Bool.not_eq_false', beq_iff_eq] at hc
  refine T_opseq ?_
  have hF := Terminates.forUp (x := x) (w := w) (i := k) (n := pos) (body := .op .catR)
    (fun j s' => s'.ch = j ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ ∀ q, q ≠ k → s'.reg q = s.reg q)
    (s.reg pos) 1 hw
    (by rintro j s' v ⟨a, b, c, d⟩; exact ⟨a, b, c, fun q hq => by rw [kset_ne _ _ hq]; exact d q hq⟩)
    (by
      rintro j s' hj ⟨a, b, c, d⟩ hi hn
      refine T_op ⟨⟨?_, ?_, ?_, d⟩, hi, hn⟩
      · simp only [Op.sem]; rw [if_pos (by rw [b, a]; omega)]; omega
      · simp [Op.sem, b]
      · simp [Op.sem, c])
  refine (hF 0 _ (Nat.zero_le _) ⟨by simp [Op.sem, hc], by simp [Op.sem, h1],
    by simp [Op.sem, h3], fun q hq => by simp [Op.sem, kset_ne _ _ hq, h2]⟩
    (by simp [Op.sem]) (by simp [Op.sem, kset_ne _ _ hkp.symm, h2])).mono ?_ le_rfl
  rintro s' ⟨⟨a, b, c, d⟩, e, f⟩
  exact ⟨a, b, c, e, d⟩
def setC1 (c : Reg) : Prog NR := .seq (.op (.clr c)) (.op (.inc c))
def flip (c sg : Reg) : Prog NR :=
  .ite (.catSym (some true))
    (.seq (.op (.catW false)) (.ite (.zero sg) (setC1 c) (.op (.clr c))))
    (.seq (.op (.catW true)) (.ite (.zero sg) (.op (.clr c)) (setC1 c)))
def stepProg (v c sg : Reg) : Prog NR :=
  .ite (.zero v) (.ite (.zero c) .skip (flip c sg)) (.ite (.zero c) (flip c sg) .skip)
def StepPost (c : Reg) (n : Bool) (c' : Bool) (s s' : St NR) : Prop :=
  s'.cat = s.cat.set s.ch n ∧ s'.reg c = bv c' ∧ (∀ q, q ≠ c → s'.reg q = s.reg q) ∧
  s'.ch = s.ch ∧ s'.out = s.out
theorem catSym_eval {s : St NR} (h : s.ch < s.cat.length) :
    (Cond.catSym (some true) : Cond NR).eval x s = s.cat.getD s.ch false := by
  simp [Cond.eval, List.getD_eq_getElem?_getD, h]
theorem bv_eq_reg {n : ℕ} (h : n ≤ 1) : bv (decide (n = 1)) = n := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp [bv]
theorem set_getD_self {C : List Bool} {i : ℕ} : C.set i (C.getD i false) = C := by
  rcases Nat.lt_or_ge i C.length with h | h
  · rw [getD_eq_iff_get h]; simp
  · simp [List.set_eq_of_length_le h]
theorem flip_spec (c sg : Reg) (s : St NR) (hw : 1 ≤ w) (hch : s.ch < s.cat.length) :
    Terminates x w (flip c sg) s
      (StepPost c (!s.cat.getD s.ch false)
        (if decide (s.reg sg = 0) then s.cat.getD s.ch false else !s.cat.getD s.ch false) s) 5 := by
  have h1 : (1 : ℕ) % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  unfold flip setC1
  cases ho : s.cat.getD s.ch false
  · by_cases hs : s.reg sg = 0
    · refine (T_iteF (by rw [catSym_eval hch, ho]) (T_opseq
        (T_iteT (by simp [Cond.eval, Op.sem, hs]) (T_op ?_)))).mono (fun _ h => h) (by norm_num)
      refine ⟨by simp [Op.sem], by simp [Op.sem, hs, bv], fun q hq => ?_, rfl, rfl⟩
      simp [Op.sem, kset_ne _ _ hq]
    · refine (T_iteF (by rw [catSym_eval hch, ho]) (T_opseq
        (T_iteF (by simp [Cond.eval, Op.sem, hs]) (T_opseq (T_op ?_))))).mono (fun _ h => h) (by norm_num)
      refine ⟨by simp [Op.sem], by simp [Op.sem, hs, bv, h1], fun q hq => ?_, rfl, rfl⟩
      simp [Op.sem, kset_ne _ _ hq]
  · by_cases hs : s.reg sg = 0
    · refine (T_iteT (by rw [catSym_eval hch, ho]) (T_opseq
        (T_iteT (by simp [Cond.eval, Op.sem, hs]) (T_opseq (T_op ?_))))).mono (fun _ h => h) (by norm_num)
      refine ⟨by simp [Op.sem], by simp [Op.sem, hs, bv, h1], fun q hq => ?_, rfl, rfl⟩
      simp [Op.sem, kset_ne _ _ hq]
    · refine (T_iteT (by rw [catSym_eval hch, ho]) (T_opseq
        (T_iteF (by simp [Cond.eval, Op.sem, hs]) (T_op ?_)))).mono (fun _ h => h) (by norm_num)
      refine ⟨by simp [Op.sem], by simp [Op.sem, hs, bv], fun q hq => ?_, rfl, rfl⟩
      simp [Op.sem, kset_ne _ _ hq]
theorem step_spec (v c sg : Reg) (hvc : v ≠ c) (s : St NR) (hw : 1 ≤ w) (hch : s.ch < s.cat.length)
    (hv : s.reg v ≤ 1) (hc : s.reg c ≤ 1) :
    Terminates x w (stepProg v c sg) s
      (StepPost c (stepOut (decide (s.reg sg = 0)) (s.cat.getD s.ch false) (decide (s.reg v = 1))
          (decide (s.reg c = 1))).1
        (stepOut (decide (s.reg sg = 0)) (s.cat.getD s.ch false) (decide (s.reg v = 1))
          (decide (s.reg c = 1))).2 s) 7 := by
  have hskip : StepPost c (s.cat.getD s.ch false) (decide (s.reg c = 1)) s s :=
    ⟨set_getD_self.symm, (bv_eq_reg hc).symm, fun _ _ => rfl, rfl, rfl⟩
  unfold stepProg
  rcases (by omega : s.reg v = 0 ∨ s.reg v = 1) with hv0 | hv1 <;>
    rcases (by omega : s.reg c = 0 ∨ s.reg c = 1) with hc0 | hc1
  · refine T_iteT (by simp [Cond.eval, hv0]) ((T_iteT (by simp [Cond.eval, hc0]) (T_skip ?_)).mono
      (fun _ h => h) (by omega))
    simpa [stepOut, hv0, hc0] using hskip
  · refine T_iteT (by simp [Cond.eval, hv0]) (T_iteF (by simp [Cond.eval, hc1]) ?_)
    simpa [stepOut, hv0, hc1] using flip_spec c sg s hw hch
  · refine T_iteF (by simp [Cond.eval, hv1]) (T_iteT (by simp [Cond.eval, hc0]) ?_)
    simpa [stepOut, hv1, hc0] using flip_spec c sg s hw hch
  · refine T_iteF (by simp [Cond.eval, hv1]) ((T_iteF (by simp [Cond.eval, hc1]) (T_skip ?_)).mono
      (fun _ h => h) (by omega))
    simpa [stepOut, hv1, hc1] using hskip
end CatalyticMatching.Impl.KA
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl
theorem kset_apply (s : St NR) (r q : Reg) (v : ℕ) :
    (setReg s r v).reg q = if q = r then v else s.reg q := by
  by_cases h : q = r
  · subst h; simp
  · rw [kset_ne _ _ h, if_neg h]
theorem sR_eq_iff {tb i j : ℕ} (h : tb + kScr ≤ NR) (hi : i < kScr) (hj : j < kScr) :
    sR tb i = sR tb j ↔ i = j := by
  constructor
  · intro he; have := congrArg Fin.val he; rw [sR_val h hi, sR_val h hj] at this; omega
  · rintro rfl; rfl
theorem nsc_eq {tb j : ℕ} {q : Reg} (hq : ¬ Scr tb kScr q) (h : tb + kScr ≤ NR) (hj : j < kScr) :
    (q = sR tb j) ↔ False := ⟨fun he => ne_sR hq h hj he, False.elim⟩
theorem nsc_eq' {tb j : ℕ} {q : Reg} (hq : ¬ Scr tb kScr q) (h : tb + kScr ≤ NR) (hj : j < kScr) :
    (sR tb j = q) ↔ False := ⟨fun he => ne_sR hq h hj he.symm, False.elim⟩
theorem decide_bv (b : Bool) : decide (bv b = 1) = b := by cases b <;> simp [bv]
end CatalyticMatching.Impl.KA
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl
theorem kregok_set {w : ℕ} {s : St NR} (h : RegOK w s) {r : Reg} {v : ℕ} (hv : v < 2 ^ w) :
    RegOK w (setReg s r v) := by
  intro q; rw [kset_apply]; split_ifs
  · exact hv
  · exact h q
theorem kregok_sem {x : List Bool} {w : ℕ} {s : St NR} (h : RegOK w s) (o : Op NR) :
    RegOK w (o.sem x w s) := by
  have hp : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  cases o with
  | inc r => exact kregok_set h (Nat.mod_lt _ hp)
  | dec r => exact kregok_set h (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | clr r => exact kregok_set h hp
  | mov r t => exact kregok_set h (h t)
  | add r t => exact kregok_set h (Nat.mod_lt _ hp)
  | sub r t => exact kregok_set h (lt_of_le_of_lt (Nat.sub_le _ _) (h r))
  | shl r => exact kregok_set h (Nat.mod_lt _ hp)
  | shr r => exact kregok_set h (lt_of_le_of_lt (Nat.div_le_self _ _) (h r))
  | inL => exact h
  | inR => exact h
  | catL => exact h
  | catR => exact h
  | catW b => exact h
  | emit b => exact h
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
variable {x : List Bool} {w : ℕ}
def passBody (tb : ℕ) (sg : Reg) (getSrc : Prog NR) : Prog NR :=
  .seq getSrc (.seq (.op (.mov (sR tb 0) (sR tb 6))) (.seq (.op (.add (sR tb 0) (sR tb 2)))
    (.seq (seek (sR tb 1) (sR tb 0)) (stepProg (sR tb 5) (sR tb 4) sg))))
def passProg (tb : ℕ) (sg : Reg) (getSrc : Prog NR) : Prog NR :=
  .seq (.op (.clr (sR tb 4))) (.seq (.op (.clr (sR tb 2)))
    (forUp (sR tb 2) (sR tb 3) (passBody tb sg getSrc)))
def PMod (tb : ℕ) (q : Reg) : Prop :=
  q = sR tb 0 ∨ q = sR tb 1 ∨ q = sR tb 2 ∨ q = sR tb 4 ∨ q = sR tb 5 ∨ q = sR tb 7
def GMod (tb : ℕ) (q : Reg) : Prop := q = sR tb 0 ∨ q = sR tb 1 ∨ q = sR tb 5 ∨ q = sR tb 7
structure PS (w tb : ℕ) (C0 : List Bool) (p : ℕ) (add : Bool) (src : ℕ → Bool)
    (J : ℕ → St NR → Prop) (s0 : St NR) (k : ℕ) (s : St NR) : Prop where
  carry : ∃ cb, s.reg (sR tb 4) = bv cb ∧ PassInv C0 p add src k s.cat cb
  frame : ∀ q, ¬ PMod tb q → s.reg q = s0.reg q
  out : s.out = s0.out
  regok : ∀ q, q ≠ sR tb 2 → s.reg q < 2 ^ w
  ch : s.ch ≤ s.cat.length
  J : J k s
theorem pass_spec (tb : ℕ) (sg : Reg) (getSrc : Prog NR) (J : ℕ → St NR → Prop) (src : ℕ → Bool)
    (G : ℕ) (C0 : List Bool) (p L : ℕ) (s0 : St NR)
    (hD : tb + kScr ≤ NR) (hsg : ¬ Scr tb kScr sg) (hw : 1 ≤ w) (hok : RegOK w s0)
    (hC : s0.cat = C0) (hpw : s0.reg (sR tb 6) = p) (hL : s0.reg (sR tb 3) = L)
    (hp : p + L ≤ C0.length) (hn : C0.length < 2 ^ w) (hch : s0.ch ≤ C0.length)
    (hJ0 : J 0 s0)
    (hJ : ∀ k s s', J k s → (∀ q, q ≠ sR tb 0 → q ≠ sR tb 1 → q ≠ sR tb 2 → q ≠ sR tb 4 →
      s'.reg q = s.reg q) → J k s')
    (hsrc : ∀ k s, k < L → PS w tb C0 p (decide (s0.reg sg = 0)) src J s0 k s → s.reg (sR tb 2) = k →
      Terminates x w getSrc s (fun s' => s'.reg (sR tb 5) = bv (src k) ∧ J (k + 1) s' ∧
        s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ s'.ch ≤ s'.cat.length ∧
        ∀ q, ¬ GMod tb q → s'.reg q = s.reg q) G) :
    Terminates x w (passProg tb sg getSrc) s0
      (fun s' => s'.cat = bitsSet C0 p L ((((bitsVal C0 p L : ℤ) +
          sig (decide (s0.reg sg = 0)) * ∑ u ∈ range L, (bv (src u) * 2 ^ u : ℕ)) % 2 ^ L).toNat) ∧
        (∀ q, ¬ PMod tb q → s'.reg q = s0.reg q) ∧ s'.out = s0.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (2 + (L + 1) * (G + 5 * C0.length + 17)) := by
  have hpow1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hsgPM : ¬ PMod tb sg := by
    simp only [PMod, nsc_eq hsg hD (by decide : (0:ℕ) < kScr), nsc_eq hsg hD (by decide : (1:ℕ) < kScr),
      nsc_eq hsg hD (by decide : (2:ℕ) < kScr), nsc_eq hsg hD (by decide : (4:ℕ) < kScr),
      nsc_eq hsg hD (by decide : (5:ℕ) < kScr), nsc_eq hsg hD (by decide : (7:ℕ) < kScr)]; simp
  have h3PM : ¬ PMod tb (sR tb 3) := by simp (disch := decide) [PMod, sR_eq_iff hD]
  have h6PM : ¬ PMod tb (sR tb 6) := by simp (disch := decide) [PMod, sR_eq_iff hD]
  have hF := Terminates.forUp (x := x) (w := w) (i := sR tb 2) (n := sR tb 3)
    (body := passBody tb sg getSrc)
    (PS w tb C0 p (decide (s0.reg sg = 0)) src J s0) L (G + 5 * C0.length + 15) (by omega)
    (by
      rintro k s v ⟨⟨cb, hc1, hc2⟩, hfr, hout, hrg, hchk, hJk⟩
      refine ⟨⟨cb, by rw [kset_ne _ _ (by simp (disch := decide) [sR_eq_iff hD])]; exact hc1, hc2⟩, fun q hq => ?_,
        hout, fun q hq => by rw [kset_ne _ _ hq]; exact hrg q hq, hchk, ?_⟩
      · rw [kset_ne _ _ (fun h => hq (Or.inr (Or.inr (Or.inl h))))]; exact hfr q hq
      · exact hJ k s _ hJk (fun q _ _ h2 _ => kset_ne _ _ h2))
    (by
      intro k s hk hPS hik hnk
      obtain ⟨⟨cb, hc1, hc2⟩, hfr, hout, hrg, hchk, hJk⟩ := hPS
      have hscat : s.cat.length = C0.length := hc2.1
      unfold passBody
      refine (Terminates.seq (hsrc k s hk ⟨⟨cb, hc1, hc2⟩, hfr, hout, hrg, hchk, hJk⟩ hik)
        (fun s1 hs1 => ?_)).mono (fun _ h => h) (le_refl (G + (5 * C0.length + 15)) |>.trans
          (by omega))
      obtain ⟨hv1, hJ1, hcat1, hout1, hok1, hch1, hfr1⟩ := hs1
      have g1 : ∀ q, ¬ GMod tb q → s1.reg q = s.reg q := hfr1
      have hpw1 : s1.reg (sR tb 6) = p := by
        rw [g1 _ (by simp (disch := decide) [GMod, sR_eq_iff hD]), hfr _ h6PM, hpw]
      have ht1 : s1.reg (sR tb 2) = k := by rw [g1 _ (by simp (disch := decide) [GMod, sR_eq_iff hD]), hik]
      have hsg1 : s1.reg sg = s0.reg sg := by
        rw [g1 _ (by simp only [GMod, nsc_eq hsg hD (by decide : (0:ℕ) < kScr),
          nsc_eq hsg hD (by decide : (1:ℕ) < kScr), nsc_eq hsg hD (by decide : (5:ℕ) < kScr),
          nsc_eq hsg hD (by decide : (7:ℕ) < kScr)]; simp), hfr _ hsgPM]
      have hc1' : s1.reg (sR tb 4) = bv cb := by rw [g1 _ (by simp (disch := decide) [GMod, sR_eq_iff hD]), hc1]
      refine (T_opseq (T_opseq ?_) : Terminates x w _ s1 _ (1 + (1 + (5 * C0.length + 13)))).mono
        (fun _ h => h) (by omega)
      set s3 := Op.sem x w (Op.add (sR tb 0) (sR tb 2)) (Op.sem x w (Op.mov (sR tb 0) (sR tb 6)) s1)
        with hs3
      have hpk : p + k < 2 ^ w := by omega
      have h3pos : s3.reg (sR tb 0) = p + k := by
        simp (disch := decide) [hs3, Op.sem, kset_apply, sR_eq_iff hD, hpw1, ht1, Nat.mod_eq_of_lt hpk]
      have h3 : ∀ q, q ≠ sR tb 0 → s3.reg q = s1.reg q := by
        intro q hq; simp [hs3, Op.sem, kset_ne _ _ hq]
      have h3cat : s3.cat = s.cat := by simp [hs3, Op.sem, hcat1]
      have h3ch : s3.ch = s1.ch := by simp [hs3, Op.sem]
      have h3out : s3.out = s1.out := by simp [hs3, Op.sem]
      refine (Terminates.seq (seek_spec (sR tb 1) (sR tb 0) (by simp (disch := decide) [sR_eq_iff hD]) s3
        (by rw [h3pos, h3cat]; omega) (by omega)) (fun s4 hs4 => ?_) :
          Terminates x w _ s3 _ (2 * s3.ch + 3 * s3.reg (sR tb 0) + 6 + 7)).mono (fun _ h => h)
        (by rw [h3pos, h3ch]; rw [hcat1, hscat] at hch1; omega)
      obtain ⟨h4ch, h4cat, h4out, h4k, h4fr⟩ := hs4
      rw [h3pos] at h4ch h4k
      have h4c : s4.reg (sR tb 4) = bv cb := by
        rw [h4fr _ (by simp (disch := decide) [sR_eq_iff hD]), h3 _ (by simp (disch := decide) [sR_eq_iff hD]), hc1']
      have h4v : s4.reg (sR tb 5) = bv (src k) := by
        rw [h4fr _ (by simp (disch := decide) [sR_eq_iff hD]), h3 _ (by simp (disch := decide) [sR_eq_iff hD]), hv1]
      have h4sg : s4.reg sg = s0.reg sg := by
        rw [h4fr _ (ne_sR hsg hD (by decide)), h3 _ (ne_sR hsg hD (by decide)), hsg1]
      have h4cat' : s4.cat = s.cat := by rw [h4cat, h3cat]
      refine (step_spec (sR tb 5) (sR tb 4) sg (by simp (disch := decide) [sR_eq_iff hD]) s4 hw
        (by rw [h4ch, h4cat']; omega) (by rw [h4v]; exact bv_le_one _)
        (by rw [h4c]; exact bv_le_one _)).mono ?_ le_rfl
      rintro s5 ⟨h5cat, h5c, h5fr, h5ch, h5out⟩
      rw [h4sg, h4v, h4c, decide_bv, decide_bv, h4ch, h4cat'] at h5cat h5c
      have hstep := passInv_step hc2 (by omega : p + k < C0.length)
      have r5 : ∀ q, q ≠ sR tb 0 → q ≠ sR tb 1 → q ≠ sR tb 4 → s5.reg q = s1.reg q := by
        intro q h0 h1 h4; rw [h5fr q h4, h4fr q h1, h3 q h0]
      refine ⟨⟨⟨_, h5c, h5cat ▸ hstep⟩, fun q hq => ?_, ?_, fun q hq => ?_, ?_, ?_⟩, ?_, ?_⟩
      · have hq0 : q ≠ sR tb 0 := fun h => hq (Or.inl h)
        have hq1 : q ≠ sR tb 1 := fun h => hq (Or.inr (Or.inl h))
        have hq4 : q ≠ sR tb 4 := fun h => hq (Or.inr (Or.inr (Or.inr (Or.inl h))))
        rw [r5 q hq0 hq1 hq4, g1 q (fun h => by
          rcases h with h | h | h | h
          · exact hq (Or.inl h)
          · exact hq (Or.inr (Or.inl h))
          · exact hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · exact hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))), hfr q hq]
      · rw [h5out, h4out, h3out, hout1, hout]
      · by_cases hq4 : q = sR tb 4
        · subst hq4; rw [h5c]; exact lt_of_le_of_lt (bv_le_one _) hpow1
        by_cases hq1 : q = sR tb 1
        · subst hq1; rw [h5fr _ hq4, h4k]; exact hpk
        by_cases hq0 : q = sR tb 0
        · subst hq0; rw [h5fr _ hq4, h4fr _ hq1, h3pos]; exact hpk
        rw [r5 q hq0 hq1 hq4]; exact hok1 q
      · rw [h5ch, h5cat, h4ch, List.length_set, hscat]; omega
      · exact hJ _ s1 s5 hJ1 (fun q h0 h1 _ h4 => r5 q h0 h1 h4)
      · rw [r5 _ (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD]), ht1]
      · rw [r5 _ (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD]),
          g1 _ (by simp (disch := decide) [GMod, sR_eq_iff hD]), hnk])
  unfold passProg
  refine (T_opseq (T_opseq ?_) : Terminates x w _ s0 _
    (1 + (1 + (L - 0 + 1) * (G + 5 * C0.length + 15 + 2)))).mono (fun _ h => h)
    (le_of_eq (by simp only [Nat.sub_zero]; ring))
  set s1 := Op.sem x w (Op.clr (sR tb 2)) (Op.sem x w (Op.clr (sR tb 4)) s0) with hs1
  have hs1r : ∀ q, (s1.reg q = if q = sR tb 2 then 0 else if q = sR tb 4 then 0 else s0.reg q) := by
    intro q; simp [hs1, Op.sem, kset_apply]
  have hPS0 : PS w tb C0 p (decide (s0.reg sg = 0)) src J s0 0 s1 := by
    refine ⟨⟨false, by rw [hs1r]; simp (disch := decide) [sR_eq_iff hD, bv], ?_⟩, fun q hq => ?_, rfl, fun q _ => ?_,
      by simp [hs1, Op.sem, hC, hch], ?_⟩
    · simpa [hs1, Op.sem, hC] using passInv_zero C0 p (decide (s0.reg sg = 0)) src
    · rw [hs1r, if_neg (fun h => hq (Or.inr (Or.inr (Or.inl h)))),
        if_neg (fun h => hq (Or.inr (Or.inr (Or.inr (Or.inl h)))))]
    · rw [hs1r]; split_ifs <;> first | omega | exact hok q
    · exact hJ 0 s0 s1 hJ0 (fun q _ _ h2 h4 => by rw [hs1r, if_neg h2, if_neg h4])
  refine (hF 0 s1 (Nat.zero_le _) hPS0 (by rw [hs1r]; simp)
    (by rw [hs1r, if_neg (by simp (disch := decide) [sR_eq_iff hD]), if_neg (by simp (disch := decide) [sR_eq_iff hD]), hL])).mono ?_
    (by simp)
  rintro s' ⟨⟨⟨cb, _, hinv⟩, hfr, hout, hrg, hchk, _⟩, hti, _⟩
  refine ⟨passInv_final hinv hp, hfr, hout, fun q => ?_, hchk⟩
  by_cases hq : q = sR tb 2
  · subst hq; rw [hti]; omega
  · exact hrg q hq
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
variable {x : List Bool} {w : ℕ}
theorem sig_decide (n : ℕ) : sig (decide (n = 0)) = sgn n := by
  by_cases h : n = 0 <;> simp [sig, sgn, h]
theorem emod_mul_congr (V σ N M : ℤ) : (V + σ * (N % M)) % M = (V + σ * N) % M := by
  rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.mul_emod,
    ← Int.add_emod]
def getSrcA (tb : ℕ) (sh : Reg) : Prog NR :=
  .ite (.lt (sR tb 2) sh) (.op (.clr (sR tb 5)))
    (.seq (.ite (.odd (sR tb 7)) (.seq (.op (.clr (sR tb 5))) (.op (.inc (sR tb 5))))
      (.op (.clr (sR tb 5)))) (.op (.shr (sR tb 7))))
def addValProg (a sg mag sh K : Reg) (tb : ℕ) : Prog NR :=
  .seq (.op (.mov (sR tb 6) a)) (.seq (.op (.mov (sR tb 3) K)) (.seq (.op (.mov (sR tb 7) mag))
    (passProg tb sg (getSrcA tb sh))))
theorem srcA_sum (M sh K : ℕ) :
    ∑ u ∈ range K, bv (decide (sh ≤ u) && M.testBit (u - sh)) * 2 ^ u = (M * 2 ^ sh) % 2 ^ K := by
  rw [← sum_bits_eq_mod]
  refine sum_congr rfl (fun u _ => ?_)
  rw [show M * 2 ^ sh = M <<< sh from (Nat.shiftLeft_eq _ _).symm, Nat.testBit_shiftLeft]
theorem addVal_ok (x : List Bool) (w : ℕ) (a sg mag sh K : Reg) (tb : ℕ) (s : St NR)
    (hD : tb + kScr ≤ NR) (hreg : ∀ q ∈ [a, sg, mag, sh, K], ¬ Scr tb kScr q) (hok : RegOK w s)
    (hK : 1 ≤ s.reg K) (hch : s.ch ≤ s.cat.length) (haK : s.reg a + s.reg K ≤ s.cat.length)
    (hn : s.cat.length < 2 ^ w) :
    Terminates x w (addValProg a sg mag sh K tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg K)
          (zadd (s.reg K) (bitsVal s.cat (s.reg a) (s.reg K))
            (sgn (s.reg sg) * s.reg mag * 2 ^ s.reg sh)) ∧
        (∀ q, ¬ Scr tb kScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (100 * (s.reg K + 2) * (s.cat.length + w + 2)) := by
  have ha : ¬ Scr tb kScr a := hreg a (by simp)
  have hsg : ¬ Scr tb kScr sg := hreg sg (by simp)
  have hmag : ¬ Scr tb kScr mag := hreg mag (by simp)
  have hsh : ¬ Scr tb kScr sh := hreg sh (by simp)
  have hKs : ¬ Scr tb kScr K := hreg K (by simp)
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; rw [pow_zero] at hn; omega
    · exact h
  have hpow1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  set n := s.cat.length with hndef
  set M := s.reg mag
  set S := s.reg sh
  set KV := s.reg K
  set aV := s.reg a
  unfold addValProg
  refine (T_opseq (T_opseq (T_opseq ?_)) : Terminates x w _ s _
    (1 + (1 + (1 + (2 + (KV + 1) * (6 + 5 * n + 17)))))).mono (fun _ h => h) (by nlinarith)
  set s0 := Op.sem x w (Op.mov (sR tb 7) mag) (Op.sem x w (Op.mov (sR tb 3) K)
    (Op.sem x w (Op.mov (sR tb 6) a) s)) with hs0
  have hs0r : ∀ q, s0.reg q = if q = sR tb 7 then M else if q = sR tb 3 then KV else
      if q = sR tb 6 then aV else s.reg q := by
    intro q
    simp (disch := decide) [hs0, Op.sem, kset_apply, nsc_eq' ha hD, nsc_eq' hmag hD, nsc_eq' hKs hD,
      nsc_eq ha hD, nsc_eq hmag hD, nsc_eq hKs hD,
      sR_eq_iff hD]
    split_ifs <;> rfl
  have hns : ∀ q, ¬ Scr tb kScr q → s0.reg q = s.reg q := by
    intro q hq
    rw [hs0r, if_neg (ne_sR hq hD (by decide)), if_neg (ne_sR hq hD (by decide)),
      if_neg (ne_sR hq hD (by decide))]
  have hs0cat : s0.cat = s.cat := by simp [hs0, Op.sem]
  have hs0ch : s0.ch = s.ch := by simp [hs0, Op.sem]
  have hs0out : s0.out = s.out := by simp [hs0, Op.sem]
  have hok0 : RegOK w s0 := by
    intro q; rw [hs0r]; split_ifs <;> first | exact hok _ | exact hok q
  have hsg0 : s0.reg sg = s.reg sg := hns sg hsg
  have hsh0 : s0.reg sh = S := hns sh hsh
  have key := pass_spec (x := x) tb sg (getSrcA tb sh) (fun k s' => s'.reg (sR tb 7) = M / 2 ^ (k - S))
    (fun u => decide (S ≤ u) && M.testBit (u - S)) 6 s.cat aV KV s0 hD hsg hw hok0 hs0cat
    (by rw [hs0r]; simp (disch := decide) [sR_eq_iff hD])
    (by rw [hs0r]; simp (disch := decide) [sR_eq_iff hD]) haK hn hch
    (by rw [hs0r]; simp)
    (fun k s1 s2 h1 h2 => by rw [h2 _ (by simp (disch := decide) [sR_eq_iff hD])
      (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD])
      (by simp (disch := decide) [sR_eq_iff hD]), h1])
    (by
      intro k s1 hk hPS ht
      have hshv : s1.reg sh = S := by
        rw [hPS.frame sh (fun h => by
          rcases h with h | h | h | h | h | h <;> exact ne_sR hsh hD (by decide) h), hsh0]
      have hok1 : RegOK w s1 := by
        intro q; by_cases hq : q = sR tb 2
        · subst hq; rw [ht]; omega
        · exact hPS.regok q hq
      have hJ1 := hPS.J
      unfold getSrcA
      by_cases hkS : k < S
      · refine (T_iteT (by simp [Cond.eval, ht, hshv, hkS]) (T_op ?_)).mono (fun _ h => h)
          (by norm_num)
        refine ⟨by simp [Op.sem, bv, hkS], ?_, by simp [Op.sem], by simp [Op.sem],
          kregok_sem hok1 _, by simpa [Op.sem] using hPS.ch, fun q hq => ?_⟩
        · simp only [Op.sem]
          rw [kset_ne _ _ (by simp (disch := decide) [sR_eq_iff hD]), hJ1,
            show k - S = 0 by omega, show k + 1 - S = 0 by omega]
        · simp only [Op.sem]; rw [kset_ne _ _ (fun h => hq (Or.inr (Or.inr (Or.inl h))))]
      · have hbit : (M / 2 ^ (k - S)) % 2 = 1 ↔ M.testBit (k - S) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; simp
        have hJ' : M / 2 ^ (k - S) / 2 = M / 2 ^ (k + 1 - S) := by
          rw [Nat.div_div_eq_div_mul, show k + 1 - S = (k - S) + 1 by omega, pow_succ]
        have hpost : ∀ (vv : ℕ), vv = bv (decide (S ≤ k) && M.testBit (k - S)) →
            (fun s' => s'.reg (sR tb 5) = bv (decide (S ≤ k) && M.testBit (k - S)) ∧
              s'.reg (sR tb 7) = M / 2 ^ (k + 1 - S) ∧ s'.cat = s1.cat ∧ s'.out = s1.out ∧
              RegOK w s' ∧ s'.ch ≤ s'.cat.length ∧ ∀ q, ¬ GMod tb q → s'.reg q = s1.reg q)
            (Op.sem x w (Op.shr (sR tb 7)) (setReg s1 (sR tb 5) vv)) := by
          rintro vv rfl
          refine ⟨?_, ?_, rfl, rfl, ?_, by simpa [Op.sem] using hPS.ch, fun q hq => ?_⟩
          · simp only [Op.sem]; rw [kset_ne _ _ (by simp (disch := decide) [sR_eq_iff hD])]; simp
          · simp only [Op.sem]; simp (disch := decide) [kset_apply, sR_eq_iff hD, hJ1, hJ']
          · exact kregok_sem (kregok_set hok1 (lt_of_le_of_lt (bv_le_one _) hpow1)) _
          · simp only [Op.sem]
            rw [kset_ne _ _ (fun h => hq (Or.inr (Or.inr (Or.inr h)))),
              kset_ne _ _ (fun h => hq (Or.inr (Or.inr (Or.inl h))))]
        by_cases hodd : M.testBit (k - S) = true
        · have hfin := hpost 1 (by simp [bv, hodd]; omega)
          refine (T_iteF (by simp [Cond.eval, ht, hshv, hkS]) (Terminates.seq
            (T_iteT (by simp [Cond.eval, hJ1]; exact hbit.mpr hodd)
              (T_opseq (T_op (Q := fun s2 => s2 = setReg s1 (sR tb 5) 1) ?_)))
            (fun s2 hs2 => by rw [hs2]; exact T_op hfin))).mono (fun _ h => h) (by norm_num)
          simp [Op.sem, setReg, Nat.mod_eq_of_lt hpow1]
        · have hfin := hpost 0 (by simp [bv, hodd])
          refine (T_iteF (by simp [Cond.eval, ht, hshv, hkS]) (Terminates.seq
            (T_iteF (by
                simp [Cond.eval, hJ1]
                rcases Nat.mod_two_eq_zero_or_one (M / 2 ^ (k - S)) with h | h
                · exact h
                · exact absurd (hbit.mp h) hodd)
              (T_op (Q := fun s2 => s2 = setReg s1 (sR tb 5) 0) rfl))
            (fun s2 hs2 => by rw [hs2]; exact T_op hfin))).mono (fun _ h => h) (by norm_num))
  refine key.mono ?_ le_rfl
  rintro s' ⟨hcat, hfr, hout, hok', hch'⟩
  refine ⟨?_, fun q hq => ?_, by rw [hout, hs0out], hok', hch'⟩
  · rw [hcat, hsg0, srcA_sum, sig_decide]
    unfold zadd
    congr 2
    push_cast
    rw [emod_mul_congr]; ring_nf
  · rw [hfr q (fun h => by rcases h with h | h | h | h | h | h <;> exact ne_sR hq hD (by decide) h),
      hns q hq]
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
theorem length_bitsSet (C : List Bool) (p L v : ℕ) : (bitsSet C p L v).length = C.length := by
  simp [bitsSet]
theorem getD_bitsSet_out {C : List Bool} {p L v q : ℕ} (hq : ¬ (p ≤ q ∧ q < p + L)) :
    (bitsSet C p L v).getD q false = C.getD q false := by
  rcases Nat.lt_or_ge q C.length with h | h
  · rw [getD_eq_iff_get (by rw [length_bitsSet]; exact h), getD_eq_iff_get h]
    simp [bitsSet, List.getElem_mapIdx, hq]
  · rw [List.getD_eq_default _ _ (by rw [length_bitsSet]; exact h), List.getD_eq_default _ _ h]
theorem getD_bitsSet_in {C : List Bool} {p L v t : ℕ} (ht : t < L) (hp : p + t < C.length) :
    (bitsSet C p L v).getD (p + t) false = v.testBit t := by
  rw [getD_eq_iff_get (by rw [length_bitsSet]; exact hp)]
  simp [bitsSet, List.getElem_mapIdx, ht]
theorem bitsVal_bitsSet_self {C : List Bool} {p L v : ℕ} (hp : p + L ≤ C.length) :
    bitsVal (bitsSet C p L v) p L = v % 2 ^ L := by
  rw [← sum_bits_eq_mod]
  unfold bitsVal
  refine sum_congr rfl (fun t ht => ?_)
  rw [getD_bitsSet_in (mem_range.mp ht) (by have := mem_range.mp ht; omega)]
  cases v.testBit t <;> simp [bv]
theorem srcM_sum (ab : Bool) (C : List Bool) (b L : ℕ) :
    ∑ u ∈ range L, bv (ab && C.getD (b + u) false) * 2 ^ u = bv ab * bitsVal C b L := by
  rw [bitsVal, Finset.mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  cases ab <;> cases C.getD (b + u) false <;> simp [bv]
theorem bv_testBit (A i : ℕ) : bv (A.testBit i) = A / 2 ^ i % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (A / 2 ^ i) with h | h <;> simp [bv, h]
theorem mul_outer_step {C0 Cs : List Bool} {r b K i R0 A B : ℕ} {σ : ℤ}
    (hlen : Cs.length = C0.length) (hrK : r + K ≤ C0.length) (hbK : b + K ≤ C0.length)
    (hi : i < K) (hB : B = bitsVal C0 b K)
    (hout : ∀ q, ¬ (r ≤ q ∧ q < r + K) → Cs.getD q false = C0.getD q false)
    (hval : bitsVal Cs r K = zadd K R0 (σ * (A % 2 ^ i : ℕ) * B)) :
    let C' := bitsSet Cs (r + i) (K - i) ((((bitsVal Cs (r + i) (K - i) : ℤ) +
      σ * ∑ u ∈ range (K - i), (bv (A.testBit i && C0.getD (b + u) false) * 2 ^ u : ℕ)) %
        2 ^ (K - i)).toNat)
    C'.length = C0.length ∧ (∀ q, ¬ (r ≤ q ∧ q < r + K) → C'.getD q false = C0.getD q false) ∧
      bitsVal C' r K = zadd K R0 (σ * (A % 2 ^ (i + 1) : ℕ) * B) := by
  intro C'
  refine ⟨by simp [C', length_bitsSet, hlen], fun q hq => ?_, ?_⟩
  · rw [getD_bitsSet_out (by omega)]; exact hout q hq
  have hsplit : ∀ C : List Bool, bitsVal C r K = bitsVal C r i + 2 ^ i * bitsVal C (r + i) (K - i) :=
    fun C => by rw [← bitsVal_split]; congr 1; omega
  have hlow : bitsVal C' r i = bitsVal Cs r i :=
    bitsVal_congr (fun t ht => getD_bitsSet_out (by omega))
  set S : ℤ := σ * ∑ u ∈ range (K - i), (bv (A.testBit i && C0.getD (b + u) false) * 2 ^ u : ℕ)
  set high := bitsVal Cs (r + i) (K - i)
  have hhigh : bitsVal C' (r + i) (K - i) = (((high : ℤ) + S) % 2 ^ (K - i)).toNat := by
    simp only [C']
    rw [bitsVal_bitsSet_self (by rw [hlen]; omega)]
    apply Nat.mod_eq_of_lt
    have h0 : 0 ≤ ((high : ℤ) + S) % 2 ^ (K - i) := Int.emod_nonneg _ (by positivity)
    have h1 : ((high : ℤ) + S) % 2 ^ (K - i) < 2 ^ (K - i) := Int.emod_lt_of_pos _ (by positivity)
    apply Int.ofNat_lt.mp; rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
  have hSd : S % 2 ^ (K - i) = (σ * (bv (A.testBit i) * B : ℕ)) % 2 ^ (K - i) := by
    simp only [S]
    rw [srcM_sum]
    have hBs : B = bitsVal C0 b (K - i) + 2 ^ (K - i) * bitsVal C0 (b + (K - i)) i := by
      rw [hB, ← bitsVal_split]; congr 1; omega
    rw [hBs]; push_cast
    rw [show σ * ((bv (A.testBit i) : ℤ) * ((bitsVal C0 b (K - i) : ℤ) +
        2 ^ (K - i) * (bitsVal C0 (b + (K - i)) i : ℤ))) =
        σ * (bv (A.testBit i) * (bitsVal C0 b (K - i) : ℤ)) +
        (σ * bv (A.testBit i) * (bitsVal C0 (b + (K - i)) i : ℤ)) * 2 ^ (K - i) by ring,
      Int.add_mul_emod_self_right]
  have hw := window_update (bitsVal Cs r i) high i K (σ * (bv (A.testBit i) * B : ℕ)) S hi.le
    (bitsVal_lt _ _ _) hSd
  rw [hsplit C', hlow, hhigh]
  apply Int.ofNat_inj.mp
  rw [hw, ← hsplit Cs, hval]
  unfold zadd
  have h0 : 0 ≤ ((R0 : ℤ) + σ * (A % 2 ^ i : ℕ) * B) % 2 ^ K := Int.emod_nonneg _ (by positivity)
  rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  rw [Int.emod_add_emod]
  congr 1
  rw [Nat.mod_pow_succ, ← bv_testBit]
  push_cast; ring
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
variable {x : List Bool} {w : ℕ}
def readBit (d : Reg) : Prog NR :=
  .seq (.op (.clr d)) (.ite (.catSym (some true)) (.op (.inc d)) .skip)
theorem readBit_spec (d : Reg) (s : St NR) (hw : 1 ≤ w) (hch : s.ch < s.cat.length) :
    Terminates x w (readBit d) s (fun s' => s'.reg d = bv (s.cat.getD s.ch false) ∧
      (∀ q, q ≠ d → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.ch = s.ch ∧ s'.out = s.out) 3 := by
  have h1 : (1 : ℕ) % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  unfold readBit
  cases hb : s.cat.getD s.ch false
  · refine (T_opseq (T_iteF (by simp [Op.sem]; rw [catSym_eval (by simpa using hch)]; simpa using hb)
      (T_skip ?_))).mono (fun _ h => h) (by norm_num)
    refine ⟨by simp [Op.sem, bv], fun q hq => by simp [Op.sem, kset_ne _ _ hq], rfl, rfl, rfl⟩
  · refine (T_opseq (T_iteT (by simp [Op.sem]; rw [catSym_eval (by simpa using hch)]; simpa using hb)
      (T_op ?_))).mono (fun _ h => h) (by norm_num)
    refine ⟨by simp [Op.sem, bv, h1], fun q hq => by simp [Op.sem, kset_ne _ _ hq], rfl, rfl, rfl⟩
def getSrcM (tb : ℕ) (b : Reg) : Prog NR :=
  .ite (.zero (sR tb 9)) (.op (.clr (sR tb 5)))
    (.seq (.op (.mov (sR tb 0) b)) (.seq (.op (.add (sR tb 0) (sR tb 2)))
      (.seq (seek (sR tb 1) (sR tb 0)) (readBit (sR tb 5)))))
theorem getSrcM_spec (tb : ℕ) (b : Reg) (s1 : St NR) (k : ℕ) (ab : Bool)
    (hD : tb + kScr ≤ NR) (hb : ¬ Scr tb kScr b) (hw : 1 ≤ w) (hok1 : RegOK w s1)
    (hch : s1.ch ≤ s1.cat.length) (hai : s1.reg (sR tb 9) = bv ab) (ht : s1.reg (sR tb 2) = k)
    (hbk : s1.reg b + k < s1.cat.length) (hn : s1.cat.length < 2 ^ w) :
    Terminates x w (getSrcM tb b) s1 (fun s' =>
      s'.reg (sR tb 5) = bv (ab && s1.cat.getD (s1.reg b + k) false) ∧ s'.reg (sR tb 9) = bv ab ∧
      s'.cat = s1.cat ∧ s'.out = s1.out ∧ RegOK w s' ∧ s'.ch ≤ s'.cat.length ∧
      ∀ q, ¬ GMod tb q → s'.reg q = s1.reg q) (5 * s1.cat.length + 12) := by
  have hpow1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  unfold getSrcM
  cases ab
  · refine (T_iteT (by simp [Cond.eval, hai, bv]) (T_op ?_)).mono (fun _ h => h) (by omega)
    refine ⟨by simp [Op.sem, bv], ?_, rfl, rfl, kregok_sem hok1 _, by simpa [Op.sem] using hch,
      fun q hq => ?_⟩
    · simp only [Op.sem]; rw [kset_ne _ _ (by simp (disch := decide) [sR_eq_iff hD]), hai]
    · simp only [Op.sem]; rw [kset_ne _ _ (fun h => hq (Or.inr (Or.inr (Or.inl h))))]
  · refine (T_iteF (by simp [Cond.eval, hai, bv]) (T_opseq (T_opseq ?_)) :
      Terminates x w _ s1 _ (1 + (1 + (5 * s1.cat.length + 9)) + 1)).mono (fun _ h => h) (by omega)
    set s2 := Op.sem x w (Op.add (sR tb 0) (sR tb 2)) (Op.sem x w (Op.mov (sR tb 0) b) s1) with hs2
    have hbk' : s1.reg b + k < 2 ^ w := by omega
    have h2pos : s2.reg (sR tb 0) = s1.reg b + k := by
      simp (disch := decide) [hs2, Op.sem, kset_apply, sR_eq_iff hD, ht, Nat.mod_eq_of_lt hbk']
    have h2 : ∀ q, q ≠ sR tb 0 → s2.reg q = s1.reg q := by
      intro q hq; simp [hs2, Op.sem, kset_ne _ _ hq]
    have h2cat : s2.cat = s1.cat := by simp [hs2, Op.sem]
    have h2ch : s2.ch = s1.ch := by simp [hs2, Op.sem]
    have h2out : s2.out = s1.out := by simp [hs2, Op.sem]
    refine (Terminates.seq (seek_spec (sR tb 1) (sR tb 0) (by simp (disch := decide) [sR_eq_iff hD]) s2
      (by rw [h2pos, h2cat]; omega) (by omega)) (fun s3 hs3 => ?_) :
        Terminates x w _ s2 _ (2 * s2.ch + 3 * s2.reg (sR tb 0) + 6 + 3)).mono (fun _ h => h)
      (by rw [h2pos, h2ch]; omega)
    obtain ⟨h3ch, h3cat, h3out, h3k, h3fr⟩ := hs3
    rw [h2pos] at h3ch h3k
    refine (readBit_spec (sR tb 5) s3 hw (by rw [h3ch, h3cat, h2cat]; omega)).mono ?_ le_rfl
    rintro s4 ⟨h4v, h4fr, h4cat, h4ch, h4out⟩
    have r4 : ∀ q, q ≠ sR tb 0 → q ≠ sR tb 1 → q ≠ sR tb 5 → s4.reg q = s1.reg q := by
      intro q h0 h1 h5; rw [h4fr q h5, h3fr q h1, h2 q h0]
    refine ⟨by rw [h4v, h3ch, h3cat, h2cat]; simp, ?_, by rw [h4cat, h3cat, h2cat],
      by rw [h4out, h3out, h2out], fun q => ?_, by rw [h4ch, h4cat, h3ch, h3cat, h2cat]; omega,
      fun q hq => r4 q (fun h => hq (Or.inl h)) (fun h => hq (Or.inr (Or.inl h)))
        (fun h => hq (Or.inr (Or.inr (Or.inl h))))⟩
    · rw [r4 _ (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD])
        (by simp (disch := decide) [sR_eq_iff hD]), hai]
    · by_cases h5 : q = sR tb 5
      · subst h5; rw [h4v]; exact lt_of_le_of_lt (bv_le_one _) hpow1
      by_cases h1 : q = sR tb 1
      · subst h1; rw [h4fr _ h5, h3k]; exact hbk'
      by_cases h0 : q = sR tb 0
      · subst h0; rw [h4fr _ h5, h3fr _ h1, h2pos]; exact hbk'
      rw [r4 q h0 h1 h5]; exact hok1 q
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl.KA
open CatalyticMatching.Impl Finset
variable {x : List Bool} {w : ℕ}
def outerBody (tb : ℕ) (r a b sg K : Reg) : Prog NR :=
  .seq (.op (.mov (sR tb 0) a)) (.seq (.op (.add (sR tb 0) (sR tb 8)))
  (.seq (seek (sR tb 1) (sR tb 0)) (.seq (readBit (sR tb 9))
  (.seq (.op (.mov (sR tb 6) r)) (.seq (.op (.add (sR tb 6) (sR tb 8)))
  (.seq (.op (.mov (sR tb 3) K)) (.seq (.op (.sub (sR tb 3) (sR tb 8)))
  (passProg tb sg (getSrcM tb b)))))))))
def mulAddProg (r a b sg K : Reg) (tb : ℕ) : Prog NR :=
  .seq (.op (.clr (sR tb 8))) (forUp (sR tb 8) K (outerBody tb r a b sg K))
structure OI (w tb : ℕ) (C0 : List Bool) (rV KV R0 A B : ℕ) (σ : ℤ) (s0 : St NR) (i : ℕ)
    (s : St NR) : Prop where
  len : s.cat.length = C0.length
  agree : ∀ q, ¬ (rV ≤ q ∧ q < rV + KV) → s.cat.getD q false = C0.getD q false
  val : bitsVal s.cat rV KV = zadd KV R0 (σ * (A % 2 ^ i : ℕ) * B)
  frame : ∀ q, ¬ Scr tb kScr q → s.reg q = s0.reg q
  outp : s.out = s0.out
  regok : ∀ q, q ≠ sR tb 8 → s.reg q < 2 ^ w
  ch : s.ch ≤ s.cat.length
theorem outer_spec (tb : ℕ) (r a b sg K : Reg) (s0 : St NR) (C0 : List Bool) (i : ℕ) (s : St NR)
    (hD : tb + kScr ≤ NR) (hr : ¬ Scr tb kScr r) (ha : ¬ Scr tb kScr a) (hb : ¬ Scr tb kScr b)
    (hsg : ¬ Scr tb kScr sg) (hK : ¬ Scr tb kScr K) (hw : 1 ≤ w) (hn : C0.length < 2 ^ w)
    (hC : s0.cat = C0) (hrK : s0.reg r + s0.reg K ≤ C0.length)
    (haK : s0.reg a + s0.reg K ≤ C0.length) (hbK : s0.reg b + s0.reg K ≤ C0.length)
    (hda : Disj (s0.reg r) (s0.reg a) (s0.reg K)) (hdb : Disj (s0.reg r) (s0.reg b) (s0.reg K))
    (hi : i < s0.reg K)
    (hOI : OI w tb C0 (s0.reg r) (s0.reg K) (bitsVal C0 (s0.reg r) (s0.reg K))
      (bitsVal C0 (s0.reg a) (s0.reg K)) (bitsVal C0 (s0.reg b) (s0.reg K)) (sgn (s0.reg sg)) s0 i s)
    (hit : s.reg (sR tb 8) = i) :
    Terminates x w (outerBody tb r a b sg K) s (fun s' =>
      OI w tb C0 (s0.reg r) (s0.reg K) (bitsVal C0 (s0.reg r) (s0.reg K))
        (bitsVal C0 (s0.reg a) (s0.reg K)) (bitsVal C0 (s0.reg b) (s0.reg K)) (sgn (s0.reg sg))
        s0 (i + 1) s' ∧ s'.reg (sR tb 8) = i)
      (5 * C0.length + 18 + (s0.reg K + 1) * (10 * C0.length + 29)) := by
  obtain ⟨hlen, hagree, hval, hfr, hop, hrg, hch⟩ := hOI
  set n := C0.length with hndef
  set KV := s0.reg K
  set aV := s0.reg a
  set bV := s0.reg b
  set rV := s0.reg r
  have hpow1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hok : RegOK w s := fun q => by
    by_cases hq : q = sR tb 8
    · subst hq; rw [hit]; omega
    · exact hrg q hq
  have has : s.reg a = aV := hfr a ha
  have hrs : s.reg r = rV := hfr r hr
  have hKs : s.reg K = KV := hfr K hK
  have hsgs : s.reg sg = s0.reg sg := hfr sg hsg
  have hai_eq : s.cat.getD (aV + i) false = (bitsVal C0 aV KV).testBit i := by
    rw [hagree _ (by unfold Disj at hda; omega), testBit_bitsVal _ _ _ _ hi]
  unfold outerBody
  refine (T_opseq (T_opseq ?_) : Terminates x w _ s _
    (1 + (1 + (5 * n + 16 + (KV + 1) * (10 * n + 29))))).mono (fun _ h => h) (by omega)
  set s2 := Op.sem x w (Op.add (sR tb 0) (sR tb 8)) (Op.sem x w (Op.mov (sR tb 0) a) s) with hs2
  have haik : aV + i < 2 ^ w := by omega
  have h2pos : s2.reg (sR tb 0) = aV + i := by
    simp (disch := decide) [hs2, Op.sem, kset_apply, sR_eq_iff hD, has, hit, Nat.mod_eq_of_lt haik]
  have h2 : ∀ q, q ≠ sR tb 0 → s2.reg q = s.reg q := by
    intro q hq; simp [hs2, Op.sem, kset_ne _ _ hq]
  have h2cat : s2.cat = s.cat := by simp [hs2, Op.sem]
  have h2ch : s2.ch = s.ch := by simp [hs2, Op.sem]
  have h2out : s2.out = s.out := by simp [hs2, Op.sem]
  have hKi : (KV - i + 1) * (10 * n + 29) ≤ (KV + 1) * (10 * n + 29) :=
    Nat.mul_le_mul_right _ (by omega)
  refine (Terminates.seq (seek_spec (sR tb 1) (sR tb 0) (by simp (disch := decide) [sR_eq_iff hD]) s2
    (by rw [h2pos, h2cat]; omega) (by omega)) (fun s3 hs3 => ?_) :
      Terminates x w _ s2 _ (2 * s2.ch + 3 * s2.reg (sR tb 0) + 6 +
        (3 + (1 + (1 + (1 + (1 + (2 + (KV - i + 1) * (5 * n + 12 + 5 * n + 17))))))))).mono
    (fun _ h => h) (by rw [h2pos, h2ch]; rw [hlen] at hch; ring_nf; ring_nf at hKi; omega)
  obtain ⟨h3ch, h3cat, h3out, h3k, h3fr⟩ := hs3
  rw [h2pos] at h3ch h3k
  refine Terminates.seq (readBit_spec (sR tb 9) s3 hw (by rw [h3ch, h3cat, h2cat]; omega))
    (fun s4 hs4 => ?_)
  obtain ⟨h4ai, h4fr, h4cat, h4ch, h4out⟩ := hs4
  rw [h3ch, h3cat, h2cat, hai_eq] at h4ai
  set ab := (bitsVal C0 aV KV).testBit i
  have r4 : ∀ q, q ≠ sR tb 0 → q ≠ sR tb 1 → q ≠ sR tb 9 → s4.reg q = s.reg q := by
    intro q h0 h1 h9; rw [h4fr q h9, h3fr q h1, h2 q h0]
  refine T_opseq (T_opseq (T_opseq (T_opseq ?_)))
  set s5 := Op.sem x w (Op.sub (sR tb 3) (sR tb 8)) (Op.sem x w (Op.mov (sR tb 3) K)
    (Op.sem x w (Op.add (sR tb 6) (sR tb 8)) (Op.sem x w (Op.mov (sR tb 6) r) s4))) with hs5
  have hrik : rV + i < 2 ^ w := by omega
  have h4r : s4.reg r = rV := by
    rw [r4 r (ne_sR hr hD (by decide)) (ne_sR hr hD (by decide)) (ne_sR hr hD (by decide)), hrs]
  have h4K : s4.reg K = KV := by
    rw [r4 K (ne_sR hK hD (by decide)) (ne_sR hK hD (by decide)) (ne_sR hK hD (by decide)), hKs]
  have h4i : s4.reg (sR tb 8) = i := by
    rw [r4 _ (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD])
      (by simp (disch := decide) [sR_eq_iff hD]), hit]
  have h5r : ∀ q, s5.reg q = if q = sR tb 3 then KV - i else if q = sR tb 6 then rV + i
      else s4.reg q := by
    intro q
    simp (disch := decide) [hs5, Op.sem, kset_apply, sR_eq_iff hD, nsc_eq hr hD, nsc_eq hK hD,
      h4r, h4K, h4i, Nat.mod_eq_of_lt hrik]
    split_ifs <;> rfl
  have h5cat : s5.cat = s.cat := by simp [hs5, Op.sem, h4cat, h3cat, h2cat]
  have h5ch : s5.ch = aV + i := by simp [hs5, Op.sem, h4ch, h3ch]
  have h5out : s5.out = s.out := by simp [hs5, Op.sem, h4out, h3out, h2out]
  have h5 : ∀ q, ¬ Scr tb kScr q → s5.reg q = s.reg q := by
    intro q hq
    rw [h5r, if_neg (ne_sR hq hD (by decide)), if_neg (ne_sR hq hD (by decide)),
      r4 q (ne_sR hq hD (by decide)) (ne_sR hq hD (by decide)) (ne_sR hq hD (by decide))]
  have hok5 : RegOK w s5 := by
    intro q; rw [h5r]
    split_ifs with h3 h6
    · omega
    · exact hrik
    · by_cases h9 : q = sR tb 9
      · subst h9; rw [h4ai]; exact lt_of_le_of_lt (bv_le_one _) hpow1
      by_cases h1 : q = sR tb 1
      · subst h1; rw [h4fr _ h9, h3k]; exact haik
      by_cases h0 : q = sR tb 0
      · subst h0; rw [h4fr _ h9, h3fr _ h1, h2pos]; exact haik
      rw [r4 q h0 h1 h9]; exact hok q
  have hsg5 : s5.reg sg = s0.reg sg := by rw [h5 sg hsg, hsgs]
  have key := pass_spec (x := x) tb sg (getSrcM tb b) (fun _ s' => s'.reg (sR tb 9) = bv ab)
    (fun u => ab && C0.getD (bV + u) false) (5 * n + 12) s.cat (rV + i) (KV - i) s5 hD hsg hw hok5
    h5cat (by rw [h5r]; simp (disch := decide) [sR_eq_iff hD])
    (by rw [h5r]; simp (disch := decide) [sR_eq_iff hD]) (by rw [hlen]; omega) (by rw [hlen]; omega)
    (by rw [h5ch, hlen]; omega)
    (by rw [h5r]; simp (disch := decide) [sR_eq_iff hD, h4ai])
    (fun k s1 s1' h1 h2 => by rw [h2 _ (by simp (disch := decide) [sR_eq_iff hD])
      (by simp (disch := decide) [sR_eq_iff hD]) (by simp (disch := decide) [sR_eq_iff hD])
      (by simp (disch := decide) [sR_eq_iff hD]), h1])
    (by
      intro k s1 hk hPS ht
      have hs1len : s1.cat.length = n := by rw [hPS.carry.choose_spec.2.1, hlen]
      have hb1 : s1.reg b = bV := by
        rw [hPS.frame b (fun h => by
          rcases h with h | h | h | h | h | h <;> exact ne_sR hb hD (by decide) h), h5 b hb, hfr b hb]
      have hok1 : RegOK w s1 := by
        intro q; by_cases hq : q = sR tb 2
        · subst hq; rw [ht]; omega
        · exact hPS.regok q hq
      have hget : s1.cat.getD (bV + k) false = C0.getD (bV + k) false := by
        rw [hPS.carry.choose_spec.2.2.1 _ (by unfold Disj at hdb; omega)]
        exact hagree _ (by unfold Disj at hdb; omega)
      refine (getSrcM_spec tb b s1 k ab hD hb hw hok1 hPS.ch hPS.J ht (by rw [hb1, hs1len]; omega)
        (by rw [hs1len]; exact hn)).mono ?_ (by rw [hs1len])
      rintro s' ⟨hv, hai', hcat', hout', hok', hch', hfr'⟩
      exact ⟨by rw [hv, hb1, hget], hai', hcat', hout', hok', hch', hfr'⟩)
  rw [hlen] at key
  refine key.mono ?_ (le_of_eq rfl)
  rintro s' ⟨hcat, hfr', hout', hok', hch'⟩
  rw [hsg5, sig_decide] at hcat
  have hstep := mul_outer_step (C0 := C0) (Cs := s.cat) (r := rV) (b := bV) (K := KV) (i := i)
    (R0 := bitsVal C0 rV KV) (A := bitsVal C0 aV KV) (B := bitsVal C0 bV KV) (σ := sgn (s0.reg sg))
    hlen hrK hbK hi rfl hagree hval
  simp only at hstep
  rw [← hcat] at hstep
  obtain ⟨hs1, hs2, hs3⟩ := hstep
  have hPM : ∀ q, ¬ Scr tb kScr q → ¬ PMod tb q := fun q hq h => by
    rcases h with h | h | h | h | h | h <;> exact ne_sR hq hD (by decide) h
  refine ⟨⟨hs1, hs2, hs3, fun q hq => by rw [hfr' q (hPM q hq), h5 q hq, hfr q hq],
    by rw [hout', h5out, hop], fun q _ => hok' q, hch'⟩, ?_⟩
  rw [hfr' _ (by simp (disch := decide) [PMod, sR_eq_iff hD]), h5r,
    if_neg (by simp (disch := decide) [sR_eq_iff hD]), if_neg (by simp (disch := decide) [sR_eq_iff hD]),
    h4i]
end CatalyticMatching.Impl.KA
end

section
namespace CatalyticMatching.Impl
open KA Finset
theorem KA.mulAdd_ok (x : List Bool) (w : ℕ) (r a b sg K : Reg) (tb : ℕ) (s : St NR)
    (hD : tb + kScr ≤ NR) (hreg : ∀ q ∈ [r, a, b, sg, K], ¬ Scr tb kScr q) (hok : RegOK w s)
    (hK1 : 1 ≤ s.reg K) (hch : s.ch ≤ s.cat.length)
    (hrK : s.reg r + s.reg K ≤ s.cat.length) (haK : s.reg a + s.reg K ≤ s.cat.length)
    (hbK : s.reg b + s.reg K ≤ s.cat.length) (hn : s.cat.length < 2 ^ w)
    (hda : Disj (s.reg r) (s.reg a) (s.reg K)) (hdb : Disj (s.reg r) (s.reg b) (s.reg K)) :
    Terminates x w (mulAddProg r a b sg K tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg r) (s.reg K)
          (zadd (s.reg K) (bitsVal s.cat (s.reg r) (s.reg K))
            (sgn (s.reg sg) * bitsVal s.cat (s.reg a) (s.reg K) * bitsVal s.cat (s.reg b) (s.reg K))) ∧
        (∀ q, ¬ Scr tb kScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (100 * (s.reg K + 2) ^ 2 * (s.cat.length + w + 2)) := by
  have hr : ¬ Scr tb kScr r := hreg r (by simp)
  have ha : ¬ Scr tb kScr a := hreg a (by simp)
  have hb : ¬ Scr tb kScr b := hreg b (by simp)
  have hsg : ¬ Scr tb kScr sg := hreg sg (by simp)
  have hKs : ¬ Scr tb kScr K := hreg K (by simp)
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; rw [pow_zero] at hn; omega
    · exact h
  set n := s.cat.length with hndef
  set KV := s.reg K
  set R0 := bitsVal s.cat (s.reg r) KV
  set A := bitsVal s.cat (s.reg a) KV
  set B := bitsVal s.cat (s.reg b) KV
  unfold mulAddProg
  have hF := Terminates.forUp (x := x) (w := w) (i := sR tb 8) (n := K)
    (body := outerBody tb r a b sg K)
    (OI w tb s.cat (s.reg r) KV R0 A B (sgn (s.reg sg)) s) KV
    (5 * n + 18 + (KV + 1) * (10 * n + 29)) (by omega)
    (by
      rintro k s1 v ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨h1, h2, h3, fun q hq => by rw [kset_ne _ _ (ne_sR hq hD (by decide))]; exact h4 q hq,
        h5, fun q hq => by rw [kset_ne _ _ hq]; exact h6 q hq, h7⟩)
    (by
      intro k s1 hk hOI hik hnk
      refine (outer_spec tb r a b sg K s s.cat k s1 hD hr ha hb hsg hKs hw hn rfl hrK haK hbK hda hdb
        hk hOI hik).mono ?_ le_rfl
      rintro s' ⟨hOI', hi'⟩
      exact ⟨hOI', hi', by rw [hOI'.frame K hKs]⟩)
  have hR0 : R0 < 2 ^ KV := bitsVal_lt _ _ _
  have hA : A < 2 ^ KV := bitsVal_lt _ _ _
  set s1 := Op.sem x w (Op.clr (sR tb 8)) s with hs1
  have hOI0 : OI w tb s.cat (s.reg r) KV R0 A B (sgn (s.reg sg)) s 0 s1 := by
    refine ⟨rfl, fun _ _ => rfl, ?_, fun q hq => ?_, rfl, fun q _ => ?_, hch⟩
    · simp only [hs1, Op.sem, kset_cat, pow_zero, Nat.mod_one, Nat.cast_zero, mul_zero, zero_mul,
        add_zero, zadd]
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hR0)]; simp [R0]
    · simp only [hs1, Op.sem]; rw [kset_ne _ _ (ne_sR hq hD (by decide))]
    · simp only [hs1, Op.sem]; exact kregok_set hok (by positivity) q
  refine (T_opseq (hF 0 s1 (Nat.zero_le _) hOI0 (by simp [hs1, Op.sem])
    (by simp only [hs1, Op.sem]; rw [kset_ne _ _ (ne_sR hKs hD (by decide))]))).mono ?_ ?_
  · rintro s' ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hi', _⟩
    rw [Nat.mod_eq_of_lt hA] at h3
    refine ⟨eq_bitsSet_of h1 h2 (fun t ht _ => by rw [← h3, testBit_bitsVal _ _ _ _ ht]), h4, h5,
      fun q => ?_, h7⟩
    by_cases hq : q = sR tb 8
    · subst hq; rw [hi']; omega
    · exact h6 q hq
  · simp only [Nat.sub_zero]
    nlinarith
def mkK (_L : LibOps) : KOps where
  addVal a sg mag sh K tb := KA.addValProg a sg mag sh K tb
  mulAdd r a b sg K tb := KA.mulAddProg r a b sg K tb
theorem mkK_ok (L : LibOps) (_hL : LibOK L) : KOK (mkK L) where
  addVal x w a sg mag sh K tb s hD hreg hok hK hch haK hn _ :=
    KA.addVal_ok x w a sg mag sh K tb s hD hreg hok hK hch haK hn
  mulAdd x w r a b sg K tb s hD hreg hok hK hch hrK haK hbK hn hda hdb :=
    KA.mulAdd_ok x w r a b sg K tb s hD hreg hok hK hch hrK haK hbK hn hda hdb
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def setKP (r : Reg) : ℕ → Prog NR
  | 0 => .op (.clr r)
  | k + 1 => .seq (setKP r ((k + 1) / 2))
      (if (k + 1) % 2 = 1 then .seq (.op (.shl r)) (.op (.inc r)) else .op (.shl r))
decreasing_by omega
theorem setKP_ok (r : Reg) : ∀ (k : ℕ) (s : St NR), k < 2 ^ w → RegOK w s →
    Terminates x w (setKP r k) s
      (fun s' => s'.reg r = k ∧ Frame (· = r) s s' ∧ RegOK w s') (2 * Nat.size k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hs
  rcases k with _ | k
  · rw [setKP]
    exact Terminates.op' ⟨by simp [Op.sem], Frame.sem (Frame.refl' _ s) _ (by simp [Op.inS]),
      hs.sem _⟩
  · rw [setKP]
    have hlt : (k + 1) / 2 < k + 1 := by omega
    have hsz := size_half_lt (k := k + 1) (by omega)
    refine (Terminates.seq (ih _ hlt s (by omega) hs) (B₂ := 2) ?_).mono (fun _ h => h) (by omega)
    rintro s1 ⟨h1, hf1, hr1⟩
    have hk2 : 2 * ((k + 1) / 2) < 2 ^ w := by omega
    have e1 : (Op.sem x w (.shl r) s1).reg r = 2 * ((k + 1) / 2) := by
      simp [Op.sem, h1, Nat.mod_eq_of_lt hk2]
    have f1 : Frame (· = r) s (Op.sem x w (.shl r) s1) := hf1.sem _ (by simp [Op.inS])
    split_ifs with hodd
    · refine Terminates.seq (B₁ := 1) (B₂ := 1) (Terminates.op' (Q := fun s2 =>
        s2.reg r = 2 * ((k + 1) / 2) ∧ Frame (· = r) s s2 ∧ RegOK w s2) ⟨e1, f1, hr1.sem _⟩) ?_
      rintro s2 ⟨h2, hf2, hr2⟩
      refine Terminates.op' ⟨?_, hf2.sem _ (by simp [Op.inS]), hr2.sem _⟩
      simp only [Op.sem, setReg_reg_self, h2]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine (Terminates.op' ⟨?_, f1, hr1.sem _⟩).mono (fun _ h => h) (by omega)
      rw [e1]; omega
def mulP (r a b : Reg) (tb : ℕ) : Prog NR :=
  .seq (.op (.mov (rg tb) a)) (.seq (.op (.mov (rg (tb + 1)) b)) (.seq (.op (.clr r))
    (.loop (.neg (.zero (rg (tb + 1))))
      (.seq (.ite (.odd (rg (tb + 1))) (.op (.add r (rg tb))) .skip)
        (.seq (.op (.shl (rg tb))) (.op (.shr (rg (tb + 1)))))))))
theorem mulP_ok (r a b : Reg) (tb : ℕ) (s : St NR)
    (htb : tb + libScr ≤ NR) (hr : ¬ Scr tb libScr r) (ha : ¬ Scr tb libScr a)
    (hb : ¬ Scr tb libScr b) (hs : RegOK w s) (hov : 2 * (s.reg a * s.reg b) < 2 ^ w) :
    Terminates x w (mulP r a b tb) s
      (fun s' => s'.reg r = s.reg a * s.reg b ∧
        Frame (fun q => q = r ∨ Scr tb libScr q) s s' ∧ RegOK w s')
      (20 * (w + 2)) := by
  unfold mulP
  set S : Reg → Prop := fun q => q = r ∨ Scr tb libScr q with hSdef
  set t1 := rg tb with ht1
  set t2 := rg (tb + 1) with ht2
  set A := s.reg a
  set B := s.reg b
  have st1 : Scr tb libScr t1 := by
    have := scr_rg (tb := tb) (i := 0) (k := libScr) (by norm_num) htb; simpa using this
  have st2 : Scr tb libScr t2 := scr_rg (by norm_num) htb
  have h12 : t1 ≠ t2 := by
    have := rg_ne (tb := tb) (i := 0) (j := 1) (by norm_num) (by have : tb + 8 ≤ 512 := htb; show tb + 0 < 512; omega) (by have : tb + 8 ≤ 512 := htb; show tb + 1 < 512; omega); simpa using this
  have hrt1 : t1 ≠ r := ne_of_scr st1 hr |>.symm
  have hrt2 : t2 ≠ r := ne_of_scr st2 hr |>.symm
  have hbt1 : b ≠ t1 := ne_of_scr st1 hb
  have hS1 : S t1 := Or.inr st1
  have hS2 : S t2 := Or.inr st2
  have hSr : S r := Or.inl rfl
  let I : St NR → Prop := fun s' => s'.reg r + s'.reg t1 * s'.reg t2 = A * B ∧ Frame S s s' ∧ RegOK w s'
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero t2))
    (p := .seq (.ite (.odd t2) (.op (.add r t1)) .skip) (.seq (.op (.shl t1)) (.op (.shr t2))))
    I (fun s' => Nat.size (s'.reg t2)) 4 (by
      rintro s' ⟨hI, hf, hr'⟩ hc
      have hz : s'.reg t2 ≠ 0 := by simpa [Cond.eval] using hc
      have hle : s'.reg t1 ≤ A * B := by
        rw [← hI]; exact le_add_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz))
      have hle2 : s'.reg r + s'.reg t1 ≤ A * B := by
        rw [← hI]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hz)) _
      have hd := Nat.div_add_mod (s'.reg t2) 2
      refine Terminates.seq (B₁ := 2) (B₂ := 2) (M := fun s2 =>
        s2.reg r + 2 * s2.reg t1 * (s2.reg t2 / 2) = A * B ∧ s2.reg t1 = s'.reg t1 ∧
        s2.reg t2 = s'.reg t2 ∧ Frame S s s2 ∧ RegOK w s2) ?_ ?_
      · refine Terminates.ite (B := 1) ?_ ?_
        · intro ho
          have ho' : s'.reg t2 % 2 = 1 := by simpa [Cond.eval] using ho
          refine Terminates.op' ⟨?_, ?_, ?_, hf.sem _ hSr, hr'.sem _⟩
          · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hrt1, setReg_reg_ne _ _ hrt2]
            rw [Nat.mod_eq_of_lt (by omega), ← hI]
            rw [ho'] at hd
            conv_rhs => rw [← hd]
            ring
          · simp [Op.sem, setReg_reg_ne _ _ hrt1]
          · simp [Op.sem, setReg_reg_ne _ _ hrt2]
        · intro ho
          have ho' : s'.reg t2 % 2 = 0 := by
            have := Nat.mod_two_eq_zero_or_one (s'.reg t2)
            simp [Cond.eval] at ho; omega
          refine Terminates.skip ⟨?_, rfl, rfl, hf, hr'⟩
          rw [← hI]; rw [ho'] at hd
          conv_rhs => rw [← hd]
          ring
      · rintro s2 ⟨h2, h2a, h2b, hf2, hr2⟩
        refine Terminates.seq (B₁ := 1) (B₂ := 1) (Terminates.op' (Q := fun s3 =>
          s3.reg r + s3.reg t1 * (s3.reg t2 / 2) = A * B ∧ s3.reg t2 = s'.reg t2 ∧
          Frame S s s3 ∧ RegOK w s3) ⟨?_, ?_, hf2.sem _ hS1, hr2.sem _⟩) ?_
        · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hrt1.symm,
            setReg_reg_ne _ _ h12.symm]
          rw [Nat.mod_eq_of_lt (by omega), ← h2]; try ring
        · simp [Op.sem, setReg_reg_ne _ _ h12.symm, h2b]
        · rintro s3 ⟨h3, h3b, hf3, hr3⟩
          refine Terminates.op' ⟨⟨?_, hf3.sem _ hS2, hr3.sem _⟩, ?_⟩
          · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hrt2.symm, setReg_reg_ne _ _ h12]
            exact h3
          · simp only [Op.sem, setReg_reg_self, h3b]
            exact size_half_lt (Nat.pos_of_ne_zero hz))
  have hsB : Nat.size B ≤ w := Nat.size_le.2 (hs b)
  refine (Terminates.seq (B₁ := 1) (B₂ := 1 + (1 + (w + 1) * 5)) (Terminates.op' (Q := fun s1 =>
      s1.reg t1 = A ∧ s1.reg b = B ∧ Frame S s s1 ∧ RegOK w s1)
      ⟨by simp [Op.sem, A], by simp [Op.sem, setReg_reg_ne _ _ hbt1, B],
        (Frame.refl' _ _).sem (.mov t1 a) hS1, hs.sem _⟩) ?_).mono (fun _ h => h) (by nlinarith)
  rintro s1 ⟨h1a, h1b, hf1, hr1⟩
  refine Terminates.seq (B₁ := 1) (B₂ := 1 + (w + 1) * 5) (Terminates.op' (Q := fun s2 =>
    s2.reg t1 = A ∧ s2.reg t2 = B ∧ Frame S s s2 ∧ RegOK w s2)
    ⟨by simp [Op.sem, setReg_reg_ne _ _ h12, h1a], by simp [Op.sem, h1b],
      hf1.sem (.mov t2 b) hS2, hr1.sem _⟩) ?_
  rintro s2 ⟨h2a, h2b, hf2, hr2⟩
  refine Terminates.seq (B₁ := 1) (B₂ := (w + 1) * 5) (Terminates.op' (Q := fun s3 =>
    s3.reg r = 0 ∧ s3.reg t1 = A ∧ s3.reg t2 = B ∧ Frame S s s3 ∧ RegOK w s3)
    ⟨by simp [Op.sem], by simp [Op.sem, setReg_reg_ne _ _ hrt1, h2a],
      by simp [Op.sem, setReg_reg_ne _ _ hrt2, h2b], hf2.sem (.clr r) hSr, hr2.sem _⟩) ?_
  rintro s3 ⟨h3r, h3a, h3b, hf3, hr3⟩
  refine (hloop s3 ⟨by rw [h3r, h3a, h3b]; ring, hf3, hr3⟩).mono ?_ ?_
  · rintro s4 ⟨⟨hI, hf4, hr4⟩, hc⟩
    have hz : s4.reg t2 = 0 := by simpa [Cond.eval] using hc
    refine ⟨?_, hf4, hr4⟩
    rw [← hI, hz]; simp
  · rw [h3b]; nlinarith
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def divmodP (q m a b : Reg) (tb : ℕ) : Prog NR :=
  .seq (.op (.mov (rg tb) b)) (.seq (.op (.mov (rg (tb + 1)) a)) (.seq (.op (.clr q))
    (.seq (.loop (.neg (.lt (rg (tb + 1)) (rg tb)))
      (.seq (.op (.sub (rg (tb + 1)) (rg tb))) (.op (.inc q))))
      (.op (.mov m (rg (tb + 1)))))))
theorem divmodP_ok (q m a b : Reg) (tb : ℕ) (s : St NR)
    (htb : tb + libScr ≤ NR) (hq : ¬ Scr tb libScr q) (hm : ¬ Scr tb libScr m)
    (ha : ¬ Scr tb libScr a) (hb : ¬ Scr tb libScr b) (hqm : q ≠ m) (hb0 : 0 < s.reg b)
    (hs : RegOK w s) :
    Terminates x w (divmodP q m a b tb) s
      (fun s' => s'.reg q = s.reg a / s.reg b ∧ s'.reg m = s.reg a % s.reg b ∧
        Frame (fun q' => q' = q ∨ q' = m ∨ Scr tb libScr q') s s' ∧ RegOK w s')
      (20 * (s.reg a / s.reg b + 2)) := by
  unfold divmodP
  set S : Reg → Prop := fun q' => q' = q ∨ q' = m ∨ Scr tb libScr q' with hSdef
  set t1 := rg tb with ht1
  set t2 := rg (tb + 1) with ht2
  set A := s.reg a
  set B := s.reg b
  have htb' : tb + 8 ≤ 512 := htb
  have st1 : Scr tb libScr t1 := by
    have := scr_rg (tb := tb) (i := 0) (k := libScr) (by norm_num) htb; simpa using this
  have st2 : Scr tb libScr t2 := scr_rg (by norm_num) htb
  have h12 : t1 ≠ t2 := by
    have := rg_ne (tb := tb) (i := 0) (j := 1) (by norm_num) (by show tb + 0 < 512; omega)
      (by show tb + 1 < 512; omega)
    simpa using this
  have hqt1 : t1 ≠ q := ne_of_scr st1 hq |>.symm
  have hqt2 : t2 ≠ q := ne_of_scr st2 hq |>.symm
  have hmt1 : t1 ≠ m := ne_of_scr st1 hm |>.symm
  have hmt2 : t2 ≠ m := ne_of_scr st2 hm |>.symm
  have hat1 : a ≠ t1 := ne_of_scr st1 ha
  have hS1 : S t1 := Or.inr (Or.inr st1)
  have hS2 : S t2 := Or.inr (Or.inr st2)
  have hSq : S q := Or.inl rfl
  have hSm : S m := Or.inr (Or.inl rfl)
  let I : St NR → Prop := fun s' => s'.reg q * B + s'.reg t2 = A ∧ s'.reg t1 = B ∧
    Frame S s s' ∧ RegOK w s'
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.lt t2 t1))
    (p := .seq (.op (.sub t2 t1)) (.op (.inc q)))
    I (fun s' => s'.reg t2 / B) 2 (by
      rintro s' ⟨hI, hB, hf, hr'⟩ hc
      have hge : B ≤ s'.reg t2 := by simpa [Cond.eval, hB] using hc
      have hA : A < 2 ^ w := hs a
      have hq1 : s'.reg q + 1 ≤ A := by
        have : (s'.reg q + 1) * B ≤ A := by nlinarith
        nlinarith
      refine Terminates.seq (B₁ := 1) (B₂ := 1) (Terminates.op' (Q := fun s2 =>
        s2.reg q * B + s2.reg t2 + B = A ∧ s2.reg t1 = B ∧ s2.reg q = s'.reg q ∧
        s2.reg t2 + B = s'.reg t2 ∧ Frame S s s2 ∧ RegOK w s2) ⟨?_, ?_, ?_, ?_, hf.sem _ hS2, hr'.sem _⟩) ?_
      · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hqt2.symm, hB]; omega
      · simp only [Op.sem, setReg_reg_ne _ _ h12, hB]
      · simp only [Op.sem, setReg_reg_ne _ _ hqt2.symm]
      · simp only [Op.sem, setReg_reg_self, hB]; omega
      · rintro s2 ⟨h2, h2b, h2q, h2t, hf2, hr2⟩
        refine Terminates.op' ⟨⟨?_, ?_, hf2.sem _ hSq, hr2.sem _⟩, ?_⟩
        · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hqt2]
          rw [Nat.mod_eq_of_lt (by omega)]; rw [← h2]; ring
        · simp only [Op.sem, setReg_reg_ne _ _ hqt1, h2b]
        · simp only [Op.sem, setReg_reg_ne _ _ hqt2]
          rw [← h2t, Nat.add_div_right _ hb0]; omega)
  refine (Terminates.seq (B₁ := 1) (B₂ := 1 + (1 + ((A / B + 1) * 3 + 1)))
    (Terminates.op' (o := .mov t1 b) (Q := fun s1 =>
      s1.reg t1 = B ∧ s1.reg a = A ∧ Frame S s s1 ∧ RegOK w s1)
      ⟨by simp [Op.sem, B], by simp [Op.sem, setReg_reg_ne _ _ hat1, A],
        (Frame.refl' _ _).sem (.mov t1 b) hS1, hs.sem _⟩) ?_).mono (fun _ h => h) (by generalize A / B = n; omega)
  rintro s1 ⟨h1b, h1a, hf1, hr1⟩
  refine Terminates.seq (B₁ := 1) (B₂ := 1 + ((A / B + 1) * 3 + 1))
    (Terminates.op' (o := .mov t2 a) (Q := fun s2 =>
      s2.reg t1 = B ∧ s2.reg t2 = A ∧ Frame S s s2 ∧ RegOK w s2)
      ⟨by simp [Op.sem, setReg_reg_ne _ _ h12, h1b], by simp [Op.sem, h1a],
        hf1.sem (.mov t2 a) hS2, hr1.sem _⟩) ?_
  rintro s2 ⟨h2b, h2a, hf2, hr2⟩
  refine Terminates.seq (B₁ := 1) (B₂ := (A / B + 1) * 3 + 1)
    (Terminates.op' (o := .clr q) (Q := fun s3 => I s3 ∧ s3.reg t2 = A)
      ⟨⟨by simp [Op.sem, setReg_reg_ne _ _ hqt2, h2a], by simp [Op.sem, setReg_reg_ne _ _ hqt1, h2b],
        hf2.sem (.clr q) hSq, hr2.sem _⟩, by simp [Op.sem, setReg_reg_ne _ _ hqt2, h2a]⟩) ?_
  rintro s3 ⟨h3, h3t⟩
  refine Terminates.seq (B₁ := (A / B + 1) * 3) (B₂ := 1)
    ((hloop s3 h3).mono (fun _ h => h) (by rw [h3t])) ?_
  rintro s4 ⟨⟨h4, h4b, hf4, hr4⟩, hc⟩
  have hlt : s4.reg t2 < B := by simpa [Cond.eval, h4b] using hc
  have hdiv : A / B = s4.reg q := by
    rw [← h4, Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt hlt]; simp
  have hmod : A % B = s4.reg t2 := by
    rw [← h4, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine Terminates.op' ⟨?_, ?_, hf4.sem _ hSm, hr4.sem _⟩
  · simp only [Op.sem, setReg_reg_ne _ _ hqm]; exact hdiv.symm
  · simp only [Op.sem, setReg_reg_self]; exact hmod.symm
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def readInP (d p : Reg) (tb : ℕ) : Prog NR :=
  .seq inHome (.seq (.op (.mov (rg tb) p)) (.seq (inFwd (rg tb))
    (.ite (.inSym (some true)) (.seq (.op (.clr d)) (.op (.inc d))) (.op (.clr d)))))
theorem readInP_ok (d p : Reg) (tb : ℕ) (s : St NR)
    (htb : tb + libScr ≤ NR) (hd : ¬ Scr tb libScr d) (hp : ¬ Scr tb libScr p) (hs : RegOK w s)
    (hw : 1 ≤ w) (hih : s.ih ≤ x.length + 1) (hpx : s.reg p ≤ x.length + 1) :
    Terminates x w (readInP d p tb) s
      (fun s' => s'.reg d = (if inBit x (s.reg p) then 1 else 0) ∧
        Frame (fun q => q = d ∨ Scr tb libScr q) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1)
      (10 * (s.ih + s.reg p + 2)) := by
  unfold readInP
  set S : Reg → Prop := fun q => q = d ∨ Scr tb libScr q with hSdef
  set t1 := rg tb with ht1
  set P := s.reg p
  have st1 : Scr tb libScr t1 := by
    have := scr_rg (tb := tb) (i := 0) (k := libScr) (by norm_num) htb; simpa using this
  have hdt1 : t1 ≠ d := ne_of_scr st1 hd |>.symm
  have hS1 : S t1 := Or.inr st1
  have hSd : S d := Or.inl rfl
  have hpos : 0 < 2 ^ w := by positivity
  suffices h : Terminates x w _ s _ (2 * s.ih + 1 + (1 + ((3 * P + 1) + (2 + 1)))) from
    h.mono (fun _ h => h) (by omega)
  refine Terminates.seq (Terminates.ofExec (exec_inHome s.ih s rfl) (Q := fun s1 =>
    s1.ih = 0 ∧ s1.reg p = P ∧ Frame S s s1 ∧ RegOK w s1)
    ⟨rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, fun q => hs q⟩) ?_
  rintro s1 ⟨h1i, h1p, hf1, hr1⟩
  refine Terminates.seq (Terminates.op' (o := .mov t1 p) (Q := fun s2 =>
    s2.ih = 0 ∧ s2.reg t1 = P ∧ Frame S s s2 ∧ RegOK w s2)
    ⟨by simp [Op.sem, h1i], by simp [Op.sem, h1p], hf1.sem (.mov t1 p) hS1, hr1.sem _⟩) ?_
  rintro s2 ⟨h2i, h2t, hf2, hr2⟩
  refine Terminates.seq (Terminates.ofExec (exec_inFwd t1 P s2 h2t (by omega)) (Q := fun s3 =>
    s3.ih = P ∧ Frame S s s3 ∧ RegOK w s3)
    ⟨by simp [h2i], ⟨(hf2.setReg' hS1 0).1, hf2.2.1, hf2.2.2⟩,
      fun q => (hr2.setReg (r := t1) hpos) q⟩) ?_
  rintro s3 ⟨h3i, hf3, hr3⟩
  have hkey : Cond.eval x (.inSym (some true)) s3 = inBit x P := by
    simp only [Cond.eval, inSymAt, inBit, h3i]
    by_cases hP : P = 0
    · simp [hP]
    · simp only [hP, if_false, List.getD_eq_getElem?_getD]
      cases x[P - 1]? with
      | none => rfl
      | some b => cases b <;> rfl
  refine Terminates.ite ?_ ?_
  · intro hc
    rw [hkey] at hc
    refine Terminates.seq (B₁ := 1) (B₂ := 1) (Terminates.op' (o := .clr d) (Q := fun s4 =>
      s4.reg d = 0 ∧ s4.ih = P ∧ Frame S s s4 ∧ RegOK w s4)
      ⟨by simp [Op.sem], by simp [Op.sem, h3i], hf3.sem (.clr d) hSd, hr3.sem _⟩) ?_
    rintro s4 ⟨h4d, h4i, hf4, hr4⟩
    refine Terminates.op' ⟨?_, hf4.sem _ hSd, hr4.sem _, by simp [Op.sem, h4i]; omega⟩
    simp only [Op.sem, setReg_reg_self, h4d, hc, if_true]
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  · intro hc
    rw [hkey] at hc
    refine (Terminates.op' ⟨?_, hf3.sem _ hSd, hr3.sem _, by simp [Op.sem, h3i]; omega⟩).mono
      (fun _ h => h) (by omega)
    simp [Op.sem, hc]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def readBitsP (d a len : Reg) (tb : ℕ) : Prog NR :=
  .seq catHome (.seq (.op (.mov (rg tb) a)) (.seq (catFwd (rg tb)) (.seq (.op (.mov (rg tb) len))
    (.seq (catFwd (rg tb)) (.seq (.op (.mov (rg (tb + 1)) len)) (.seq (.op (.clr d))
      (.loop (.neg (.zero (rg (tb + 1))))
        (.seq (.op .catL) (.seq (.op (.shl d))
          (.seq (.ite (.catSym (some true)) (.op (.inc d)) .skip) (.op (.dec (rg (tb + 1))))))))))))))
theorem readBitsP_ok (d a len : Reg) (tb : ℕ) (s : St NR)
    (htb : tb + libScr ≤ NR) (hd : ¬ Scr tb libScr d) (ha : ¬ Scr tb libScr a)
    (hlen : ¬ Scr tb libScr len) (hs : RegOK w s) (hlw : s.reg len < w) (hch : s.ch ≤ s.cat.length)
    (hal : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (readBitsP d a len tb) s
      (fun s' => s'.reg d = bitsVal s.cat (s.reg a) (s.reg len) ∧
        Frame (fun q => q = d ∨ Scr tb libScr q) s s' ∧ RegOK w s' ∧ s'.ch ≤ s'.cat.length)
      (10 * (s.ch + s.reg a + s.reg len + 2)) := by
  unfold readBitsP
  set S : Reg → Prop := fun q => q = d ∨ Scr tb libScr q with hSdef
  set t1 := rg tb with ht1
  set t2 := rg (tb + 1) with ht2
  set A := s.reg a
  set L := s.reg len
  set C := s.cat
  have htb' : tb + 8 ≤ 512 := htb
  have st1 : Scr tb libScr t1 := by
    have := scr_rg (tb := tb) (i := 0) (k := libScr) (by norm_num) htb; simpa using this
  have st2 : Scr tb libScr t2 := scr_rg (by norm_num) htb
  have h12 : t1 ≠ t2 := by
    have := rg_ne (tb := tb) (i := 0) (j := 1) (by norm_num) (by show tb + 0 < 512; omega)
      (by show tb + 1 < 512; omega)
    simpa using this
  have hdt1 : t1 ≠ d := ne_of_scr st1 hd |>.symm
  have hdt2 : t2 ≠ d := ne_of_scr st2 hd |>.symm
  have hlt1 : len ≠ t1 := ne_of_scr st1 hlen
  have hS1 : S t1 := Or.inr st1
  have hS2 : S t2 := Or.inr st2
  have hSd : S d := Or.inl rfl
  have hpos : 0 < 2 ^ w := by positivity
  have hLw : 2 ^ L < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hlw
  let I : St NR → Prop := fun s' => s'.ch = A + s'.reg t2 ∧
    s'.reg d = bitsVal C (A + s'.reg t2) (L - s'.reg t2) ∧ s'.reg t2 ≤ L ∧ s'.cat = C ∧
    Frame S s s' ∧ RegOK w s'
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero t2))
    (p := .seq (.op .catL) (.seq (.op (.shl d))
          (.seq (.ite (.catSym (some true)) (.op (.inc d)) .skip) (.op (.dec t2)))))
    I (fun s' => s'.reg t2) (1 + (1 + (1 + 1 + 1))) (by
      rintro s' ⟨hc', hd', hT, hC, hf, hr⟩ hc
      have hz : s'.reg t2 ≠ 0 := by simpa [Cond.eval] using hc
      set T := s'.reg t2 with hTdef
      set D := s'.reg d with hDdef
      have hDlt : D < 2 ^ (L - T) := by rw [hd']; exact bitsVal_lt _ _ _
      have hpw : 2 ^ (L - T) * 2 ≤ 2 ^ w := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hbit : (Cond.eval x (.catSym (some true)) (Op.sem x w (.shl d) (Op.sem x w .catL s'))
          = true) ↔ C.getD (A + (T - 1)) false = true := by
        rw [getD_eq_true_iff]
        simp [Cond.eval, Op.sem, setReg, hc', hC]
        rw [show A + T - 1 = A + (T - 1) by omega]
      refine Terminates.seq (Terminates.op' (o := .catL) (Q := fun s1 => s1 = Op.sem x w .catL s')
        rfl) ?_
      rintro s1 rfl
      refine Terminates.seq (Terminates.op' (o := .shl d) (Q := fun s2 =>
        s2 = Op.sem x w (.shl d) (Op.sem x w .catL s')) rfl) ?_
      rintro s2 rfl
      set s2 := Op.sem x w (.shl d) (Op.sem x w .catL s') with hs2
      have e2d : s2.reg d = 2 * D := by
        simp only [hs2, Op.sem, setReg_reg_self]; exact Nat.mod_eq_of_lt (by omega)
      have e2t : s2.reg t2 = T := by simp only [hs2, Op.sem, setReg_reg_ne _ _ hdt2]; rfl
      have e2c : s2.ch = A + T - 1 := by simp [hs2, Op.sem, setReg, hc']
      have e2C : s2.cat = C := by simp [hs2, Op.sem, setReg, hC]
      have hf2 : Frame S s s2 := (hf.sem .catL trivial).sem (.shl d) hSd
      have hr2 : RegOK w s2 := (hr.sem _).sem _
      have hfin : ∀ s3 : St NR, s3.reg d = (if C.getD (A + (T - 1)) false then 1 else 0) + 2 * D →
          s3.reg t2 = T → s3.ch = A + T - 1 → s3.cat = C → Frame S s s3 → RegOK w s3 →
          Terminates x w (.op (.dec t2)) s3 (fun s' => I s' ∧ s'.reg t2 < T) 1 := by
        intro s3 h3d h3t h3c h3C hf3 hr3
        refine Terminates.op' ⟨⟨?_, ?_, ?_, ?_, hf3.sem _ hS2, hr3.sem _⟩, ?_⟩
        · simp [Op.sem, setReg, h3t, h3c]; omega
        · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ hdt2.symm, h3t, h3d]
          rw [show L - (T - 1) = (L - T) + 1 by omega, bitsVal_succ,
            show A + (T - 1) + 1 = A + T by omega, ← hd']
        · simp only [Op.sem, setReg_reg_self, h3t]; omega
        · simp [Op.sem, setReg, h3C]
        · simp only [Op.sem, setReg_reg_self, h3t]; omega
      refine Terminates.seq (B₁ := 1 + 1) (M := fun s3 =>
        s3.reg d = (if C.getD (A + (T - 1)) false then 1 else 0) + 2 * D ∧
        s3.reg t2 = T ∧ s3.ch = A + T - 1 ∧ s3.cat = C ∧ Frame S s s3 ∧ RegOK w s3)
        (Terminates.ite ?_ ?_) (fun s3 h3 => hfin s3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1
          h3.2.2.2.2.1 h3.2.2.2.2.2)
      · intro hb
        have hb' := hbit.1 hb
        refine Terminates.op' ⟨?_, ?_, ?_, ?_, hf2.sem _ hSd, hr2.sem _⟩
        · simp only [Op.sem, setReg_reg_self, e2d, hb', if_true]
          rw [Nat.mod_eq_of_lt (by omega)]; ring
        · simp only [Op.sem, setReg_reg_ne _ _ hdt2]; exact e2t
        · simpa [Op.sem, setReg] using e2c
        · simpa [Op.sem, setReg] using e2C
      · intro hb
        have hb' : C.getD (A + (T - 1)) false = false := by
          cases h : C.getD (A + (T - 1)) false
          · rfl
          · exact absurd (hbit.2 h) (by simp [hb])
        refine Terminates.skip ⟨?_, e2t, e2c, e2C, hf2, hr2⟩
        rw [e2d, hb']; simp)
  have hA0 : s.ch + 0 = s.ch := rfl
  suffices h : Terminates x w _ s _ (2 * s.ch + 1 + (1 + ((3 * A + 1) + (1 + ((3 * L + 1) +
      (1 + (1 + (L + 1) * (1 + (1 + (1 + 1 + 1)) + 1)))))))) from
    h.mono (fun _ h => h) (by nlinarith)
  refine Terminates.seq (Terminates.ofExec (exec_catHome s.ch s rfl) (Q := fun s1 =>
    s1.ch = 0 ∧ s1.reg a = A ∧ s1.reg len = L ∧ s1.cat = C ∧ Frame S s s1 ∧ RegOK w s1)
    ⟨rfl, rfl, rfl, rfl, ⟨fun _ _ => rfl, rfl, rfl⟩, fun q => hs q⟩) ?_
  rintro s1 ⟨h1c, h1a, h1l, h1C, hf1, hr1⟩
  refine Terminates.seq (Terminates.op' (o := .mov t1 a) (Q := fun s2 =>
    s2.ch = 0 ∧ s2.reg t1 = A ∧ s2.reg len = L ∧ s2.cat = C ∧ Frame S s s2 ∧ RegOK w s2)
    ⟨by simp [Op.sem, h1c], by simp [Op.sem, h1a], by simp [Op.sem, setReg_reg_ne _ _ hlt1, h1l],
      by simp [Op.sem, h1C], hf1.sem (.mov t1 a) hS1, hr1.sem _⟩) ?_
  rintro s2 ⟨h2c, h2t, h2l, h2C, hf2, hr2⟩
  refine Terminates.seq (Terminates.ofExec (exec_catFwd t1 A s2 h2t (by rw [h2c, h2C]; omega)) (Q := fun s3 =>
    s3.ch = A ∧ s3.reg len = L ∧ s3.cat = C ∧ Frame S s s3 ∧ RegOK w s3)
    ⟨by simp [h2c], by simp [setReg_reg_ne _ _ hlt1, h2l], by simp [setReg, h2C],
      ⟨(hf2.setReg' hS1 0).1, hf2.2.1, hf2.2.2⟩, fun q => (hr2.setReg (r := t1) hpos) q⟩) ?_
  rintro s3 ⟨h3c, h3l, h3C, hf3, hr3⟩
  refine Terminates.seq (Terminates.op' (o := .mov t1 len) (Q := fun s4 =>
    s4.ch = A ∧ s4.reg t1 = L ∧ s4.reg len = L ∧ s4.cat = C ∧ Frame S s s4 ∧ RegOK w s4)
    ⟨by simp [Op.sem, h3c], by simp [Op.sem, h3l], by simp [Op.sem, setReg_reg_ne _ _ hlt1, h3l],
      by simp [Op.sem, h3C], hf3.sem (.mov t1 len) hS1, hr3.sem _⟩) ?_
  rintro s4 ⟨h4c, h4t, h4l, h4C, hf4, hr4⟩
  refine Terminates.seq (Terminates.ofExec (exec_catFwd t1 L s4 h4t (by rw [h4c, h4C]; omega))
    (Q := fun s5 =>
    s5.ch = A + L ∧ s5.reg len = L ∧ s5.cat = C ∧ Frame S s s5 ∧ RegOK w s5)
    ⟨by simp [h4c], by simp [setReg_reg_ne _ _ hlt1, h4l], by simp [setReg, h4C],
      ⟨(hf4.setReg' hS1 0).1, hf4.2.1, hf4.2.2⟩, fun q => (hr4.setReg (r := t1) hpos) q⟩) ?_
  rintro s5 ⟨h5c, h5l, h5C, hf5, hr5⟩
  refine Terminates.seq (Terminates.op' (o := .mov t2 len) (Q := fun s6 =>
    s6.ch = A + L ∧ s6.reg t2 = L ∧ s6.cat = C ∧ Frame S s s6 ∧ RegOK w s6)
    ⟨by simp [Op.sem, h5c], by simp [Op.sem, h5l],
      by simp [Op.sem, h5C], hf5.sem (.mov t2 len) hS2, hr5.sem _⟩) ?_
  rintro s6 ⟨h6c, h6t, h6C, hf6, hr6⟩
  refine Terminates.seq (Terminates.op' (o := .clr d) (Q := fun s7 => I s7 ∧ s7.reg t2 = L)
    ⟨⟨by simp [Op.sem, setReg_reg_ne _ _ hdt2, h6c, h6t], ?_,
      by simp [Op.sem, setReg_reg_ne _ _ hdt2, h6t],
      by simp [Op.sem, h6C], hf6.sem (.clr d) hSd, hr6.sem _⟩,
      by simp [Op.sem, setReg_reg_ne _ _ hdt2, h6t]⟩) ?_
  · simp [Op.sem, setReg_reg_ne _ _ hdt2, h6t, bitsVal_zero]
  rintro s7 ⟨h7, h7t⟩
  refine (hloop s7 h7).mono ?_ (by rw [h7t])
  rintro s8 ⟨⟨h8c, h8d, h8T, h8C, hf8, hr8⟩, hc⟩
  have hz : s8.reg t2 = 0 := by simpa [Cond.eval] using hc
  refine ⟨?_, hf8, hr8, ?_⟩
  · rw [h8d, hz]; simp
  · rw [h8c, h8C, hz]; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def writeBitsP (a len v : Reg) (tb : ℕ) : Prog NR :=
  .seq catHome (.seq (.op (.mov (rg tb) a)) (.seq (catFwd (rg tb))
    (.seq (.op (.mov (rg (tb + 1)) v)) (.seq (.op (.mov (rg (tb + 2)) len))
      (.loop (.neg (.zero (rg (tb + 2))))
        (.seq (.ite (.odd (rg (tb + 1))) (.op (.catW true)) (.op (.catW false)))
          (.seq (.op (.shr (rg (tb + 1)))) (.seq (.op .catR) (.op (.dec (rg (tb + 2))))))))))))
def RF (tb : ℕ) (s₀ s : St NR) : Prop :=
  (∀ q, ¬ Scr tb libScr q → s.reg q = s₀.reg q) ∧ s.out = s₀.out
theorem RF.sem {tb : ℕ} {s₀ s : St NR} (h : RF tb s₀ s) (o : Op NR) (ho : o.inS (Scr tb libScr)) :
    RF tb s₀ (o.sem x w s) := by
  have := (Frame.refl' (Scr tb libScr) s).sem (x := x) (w := w) o ho
  exact ⟨fun q hq => (this.1 q hq).trans (h.1 q hq), this.2.2.trans h.2⟩
theorem writeBitsP_ok (a len v : Reg) (tb : ℕ) (s : St NR)
    (htb : tb + libScr ≤ NR) (ha : ¬ Scr tb libScr a) (hlen : ¬ Scr tb libScr len)
    (hv : ¬ Scr tb libScr v) (hs : RegOK w s) (hlw : s.reg len < w) (hch : s.ch ≤ s.cat.length)
    (hal : s.reg a + s.reg len ≤ s.cat.length) :
    Terminates x w (writeBitsP a len v tb) s
      (fun s' => s'.cat = bitsSet s.cat (s.reg a) (s.reg len) (s.reg v) ∧
        (∀ q, ¬ Scr tb libScr q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ RegOK w s' ∧
        s'.ch ≤ s'.cat.length)
      (10 * (s.ch + s.reg a + s.reg len + 2)) := by
  unfold writeBitsP
  set t1 := rg tb with ht1
  set t2 := rg (tb + 1) with ht2
  set t3 := rg (tb + 2) with ht3
  set A := s.reg a
  set L := s.reg len
  set V := s.reg v
  set C := s.cat
  have htb' : tb + 8 ≤ 512 := htb
  have st1 : Scr tb libScr t1 := by
    have := scr_rg (tb := tb) (i := 0) (k := libScr) (by norm_num) htb; simpa using this
  have st2 : Scr tb libScr t2 := scr_rg (by norm_num) htb
  have st3 : Scr tb libScr t3 := scr_rg (by norm_num) htb
  have h12 : t1 ≠ t2 := by
    have := rg_ne (tb := tb) (i := 0) (j := 1) (by norm_num) (by show tb + 0 < 512; omega)
      (by show tb + 1 < 512; omega)
    simpa using this
  have h13 : t1 ≠ t3 := by
    have := rg_ne (tb := tb) (i := 0) (j := 2) (by norm_num) (by show tb + 0 < 512; omega)
      (by show tb + 2 < 512; omega)
    simpa using this
  have h23 : t2 ≠ t3 := rg_ne (by norm_num) (by show tb + 1 < 512; omega)
      (by show tb + 2 < 512; omega)
  have hvt1 : v ≠ t1 := ne_of_scr st1 hv
  have hlt1 : len ≠ t1 := ne_of_scr st1 hlen
  have hlt2 : len ≠ t2 := ne_of_scr st2 hlen
  have hpos : 0 < 2 ^ w := by positivity
  have hCl : ∀ i, (bitsSet C A i V).length = C.length := fun i => bitsSet_length _ _ _ _
  let I : St NR → Prop := fun s' => s'.ch = A + (L - s'.reg t3) ∧
    s'.reg t2 = V / 2 ^ (L - s'.reg t3) ∧ s'.reg t3 ≤ L ∧ s'.cat = bitsSet C A (L - s'.reg t3) V ∧
    RF tb s s' ∧ RegOK w s'
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero t3))
    (p := .seq (.ite (.odd t2) (.op (.catW true)) (.op (.catW false)))
          (.seq (.op (.shr t2)) (.seq (.op .catR) (.op (.dec t3)))))
    I (fun s' => s'.reg t3) ((1 + 1) + (1 + (1 + 1))) (by
      rintro s' ⟨hc', h2', hT, hC, hf, hr⟩ hc
      have hz : s'.reg t3 ≠ 0 := by simpa [Cond.eval] using hc
      set T := s'.reg t3 with hTdef
      set i := L - T with hidef
      have hodd : Cond.eval x (.odd t2) s' = V.testBit i := by
        rw [testBit_eq_odd]; simp only [Cond.eval, h2']
        by_cases h : V / 2 ^ i % 2 = 1 <;> simp [h]
      refine Terminates.seq (B₁ := 1 + 1) (M := fun s1 =>
        s1.cat = bitsSet C A (i + 1) V ∧ s1.ch = s'.ch ∧ s1.reg = s'.reg ∧ s1.out = s'.out)
        (Terminates.ite ?_ ?_) ?_
      · intro hb
        rw [hodd] at hb
        refine Terminates.op' ⟨?_, rfl, rfl, rfl⟩
        simp only [Op.sem, hC, hc']
        rw [← hb, bitsSet_succ]
      · intro hb
        rw [hodd] at hb
        refine Terminates.op' ⟨?_, rfl, rfl, rfl⟩
        simp only [Op.sem, hC, hc']
        rw [← hb, bitsSet_succ]
      · rintro s1 ⟨h1C, h1c, h1r, h1o⟩
        have hf1 : RF tb s s1 := ⟨fun q hq => by rw [h1r]; exact hf.1 q hq, h1o.trans hf.2⟩
        have hr1 : RegOK w s1 := fun q => by rw [h1r]; exact hr q
        refine Terminates.seq (B₁ := 1) (Terminates.op' (o := .shr t2) (Q := fun s2 =>
          s2.cat = bitsSet C A (i + 1) V ∧ s2.ch = A + i ∧ s2.reg t2 = V / 2 ^ (i + 1) ∧
          s2.reg t3 = T ∧ RF tb s s2 ∧ RegOK w s2)
          ⟨by simp [Op.sem, setReg, h1C], by simp [Op.sem, setReg, h1c, hc'],
            ?_, by simp [Op.sem, setReg_reg_ne _ _ h23.symm, h1r, hTdef], hf1.sem _ st2, hr1.sem _⟩) ?_
        · simp only [Op.sem, setReg_reg_self, h1r, h2', pow_succ, Nat.div_div_eq_div_mul]
        rintro s2 ⟨h2C, h2c, h2t, h2T, hf2, hr2⟩
        refine Terminates.seq (B₁ := 1) (Terminates.op' (o := .catR) (Q := fun s3 =>
          s3.cat = bitsSet C A (i + 1) V ∧ s3.ch = A + i + 1 ∧ s3.reg t2 = V / 2 ^ (i + 1) ∧
          s3.reg t3 = T ∧ RF tb s s3 ∧ RegOK w s3)
          ⟨by simp [Op.sem, h2C], ?_, by simp [Op.sem, h2t], by simp [Op.sem, h2T],
            hf2.sem _ trivial, hr2.sem _⟩) ?_
        · simp only [Op.sem, h2C, hCl, h2c]; rw [if_pos (by omega)]
        rintro s3 ⟨h3C, h3c, h3t, h3T, hf3, hr3⟩
        refine Terminates.op' ⟨⟨?_, ?_, ?_, ?_, hf3.sem _ st3, hr3.sem _⟩, ?_⟩
        · simp only [Op.sem, setReg_reg_self, setReg_ch, h3c, h3T]; omega
        · simp only [Op.sem, setReg_reg_self, setReg_reg_ne _ _ h23, h3t, h3T]
          rw [show L - (T - 1) = i + 1 by omega]
        · simp only [Op.sem, setReg_reg_self, h3T]; omega
        · simp only [Op.sem, setReg_reg_self, setReg_cat, h3C, h3T]
          rw [show L - (T - 1) = i + 1 by omega]
        · simp only [Op.sem, setReg_reg_self, h3T]; omega)
  suffices h : Terminates x w _ s _ (2 * s.ch + 1 + (1 + ((3 * A + 1) + (1 + (1 +
      (L + 1) * ((1 + 1) + (1 + (1 + 1)) + 1)))))) from
    h.mono (fun _ h => h) (by nlinarith)
  refine Terminates.seq (Terminates.ofExec (exec_catHome s.ch s rfl) (Q := fun s1 =>
    s1.ch = 0 ∧ s1.cat = C ∧ RF tb s s1 ∧ RegOK w s1)
    ⟨rfl, rfl, ⟨fun _ _ => rfl, rfl⟩, fun q => hs q⟩) ?_
  rintro s1 ⟨h1c, h1C, hf1, hr1⟩
  refine Terminates.seq (Terminates.op' (o := .mov t1 a) (Q := fun s2 =>
    s2.ch = 0 ∧ s2.reg t1 = A ∧ s2.cat = C ∧ RF tb s s2 ∧ RegOK w s2)
    ⟨by simp [Op.sem, h1c], by simp [Op.sem, hf1.1 a ha, A],
      by simp [Op.sem, h1C], hf1.sem (.mov t1 a) st1, hr1.sem _⟩) ?_
  rintro s2 ⟨h2c, h2t, h2C, hf2, hr2⟩
  refine Terminates.seq (Terminates.ofExec (exec_catFwd t1 A s2 h2t (by rw [h2c, h2C]; omega))
    (Q := fun s3 => s3.ch = A ∧ s3.cat = C ∧ RF tb s s3 ∧ RegOK w s3)
    ⟨by simp [h2c], by simp [setReg, h2C],
      ⟨fun q hq => by
        show (setReg s2 t1 0).reg q = _
        rw [setReg_reg_ne _ _ (fun (e : q = t1) => hq (e ▸ st1))]; exact hf2.1 q hq, hf2.2⟩,
      fun q => (hr2.setReg (r := t1) hpos) q⟩) ?_
  rintro s3 ⟨h3c, h3C, hf3, hr3⟩
  refine Terminates.seq (Terminates.op' (o := .mov t2 v) (Q := fun s4 =>
    s4.ch = A ∧ s4.reg t2 = V ∧ s4.cat = C ∧ RF tb s s4 ∧ RegOK w s4)
    ⟨by simp [Op.sem, h3c], by simp [Op.sem, hf3.1 v hv, V],
      by simp [Op.sem, h3C], hf3.sem (.mov t2 v) st2, hr3.sem _⟩) ?_
  rintro s4 ⟨h4c, h4t, h4C, hf4, hr4⟩
  refine Terminates.seq (Terminates.op' (o := .mov t3 len) (Q := fun s5 => I s5 ∧ s5.reg t3 = L)
    ⟨⟨?_, ?_, by simp [Op.sem, hf4.1 len hlen, L, V], ?_, hf4.sem (.mov t3 len) st3, hr4.sem _⟩,
      by simp [Op.sem, hf4.1 len hlen, L, V]⟩) ?_
  · simp [Op.sem, hf4.1 len hlen, L, V, h4c]
  · simp [Op.sem, hf4.1 len hlen, L, V, setReg_reg_ne _ _ h23, h4t]
  · simp [Op.sem, hf4.1 len hlen, L, V, h4C, bitsSet_zero]
  rintro s5 ⟨h5, h5t⟩
  refine (hloop s5 h5).mono ?_ (by rw [h5t])
  rintro s6 ⟨⟨h6c, h6t, h6T, h6C, hf6, hr6⟩, hc⟩
  have hz : s6.reg t3 = 0 := by simpa [Cond.eval] using hc
  refine ⟨?_, hf6.1, hf6.2, hr6, ?_⟩
  · rw [h6C, hz]; simp
  · rw [h6c, h6C, hz, hCl]; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
def libOps : LibOps where
  setK r k _ := setKP r k
  mul := mulP
  divmod := divmodP
  readIn := readInP
  readBits := readBitsP
  writeBits := writeBitsP
theorem libOK : LibOK libOps where
  setK x w r k tb s _ _ hs hk :=
    (setKP_ok (x := x) r k s hk hs).mono
      (fun _ h => ⟨h.1, h.2.1.mono' (fun _ hq => Or.inl hq), h.2.2⟩)
      (by have := size_le_log k; omega)
  mul x w r a b tb s htb hr ha hb hs hov := mulP_ok r a b tb s htb hr ha hb hs hov
  divmod x w q m a b tb s htb hq hm ha hb hqm hb0 hs :=
    divmodP_ok q m a b tb s htb hq hm ha hb hqm hb0 hs
  readIn x w d p tb s htb hd hp hs hw hih hpx := readInP_ok d p tb s htb hd hp hs hw hih hpx
  readBits x w d a len tb s htb hd ha hlen hs hlw hch hal :=
    readBitsP_ok d a len tb s htb hd ha hlen hs hlw hch hal
  writeBits x w a len v tb s htb ha hlen hv hs hlw hch hal :=
    writeBitsP_ok a len v tb s htb ha hlen hv hs hlw hch hal
end CatalyticMatching.Impl
end


