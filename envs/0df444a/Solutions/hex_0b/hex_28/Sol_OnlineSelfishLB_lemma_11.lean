-- Prove2me | solution 1 for OnlineSelfishLB.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:33:12.439162+00:00
-- url     : https://prove2.me/submissions/75e2133f-ce05-401b-8164-23b8c5f68d34

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg

open OnlineSelfishLB Finset
noncomputable section

variable {m n : ℕ} {s : Fin m → ℝ} {p : Fin n → ℝ}

private lemma rnd_pos (x : ℝ) : 0 < roundSpeed x := by
  unfold roundSpeed
  positivity

private lemma fastest (hm : 0 < m) (s : Fin m → ℝ) :
    ∃ i, ∀ k, i ∈ feasibleSet s k ∧ roundSpeed (s i) = groupSpeed s 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := s)
  refine ⟨i, fun k => ?_⟩
  simp only [feasibleSet, mem_filter, mem_univ, true_and, groupSpeed, topSpeed, ← hi,
    Nat.sub_self, pow_zero, div_one, and_true]
  exact div_le_self (rnd_pos _).le (one_le_pow₀ (by norm_num))

private def unitVec (w : ℝ → ℝ) (s : Fin m → ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  propShare w s (feasibleSet s k) i / roundSpeed (s i)

private lemma top_pos (s : Fin m → ℝ) : 0 < topSpeed s := rnd_pos _

private def indexK (K : ℕ) (G x : ℝ) : ℕ :=
  max 1 (Nat.findGreatest (fun k => x * 2^(k-1) ≤ G) K)

private lemma normalize_level (s : Fin m → ℝ) (G x : ℝ) :
    jobLevel s (G / topSpeed s) x = indexK (numGroups m) G x := by
  have h (k) : (x ≤ groupSpeed s k * (G / topSpeed s)) ↔ x * 2^(k-1) ≤ G := by
    unfold groupSpeed
    have := top_pos s
    field_simp
  unfold jobLevel indexK
  congr 1
  exact le_antisymm (Nat.findGreatest_mono_left (fun k => (h k).mp) _)
    (Nat.findGreatest_mono_left (fun k => (h k).mpr) _)

private lemma idx_bounds {K : ℕ} (hK : 1 ≤ K) (G x : ℝ) :
    1 ≤ indexK K G x ∧ indexK K G x ≤ K :=
  ⟨le_max_left _ _, max_le hK (Nat.findGreatest_le _)⟩

private lemma idx_big {K : ℕ} {G x : ℝ} (hG : 0 < G) (h : G < x) : indexK K G x = 1 := by
  unfold indexK
  apply max_eq_left
  have no (k : ℕ) : ¬ x * 2^(k-1) ≤ G :=
    not_le.mpr (h.trans_le (le_mul_of_one_le_right (hG.trans h).le (one_le_pow₀ (by norm_num))))
  rw [Nat.findGreatest_eq_zero_iff.mpr (fun k _ _ => no k)]
  decide

private lemma idx_shift {K : ℕ} {G x : ℝ} (hK : 1 ≤ K) (hG : 0 < G) (hx : x ≤ G) :
    indexK K (2*G) x = min K (indexK K G x + 1) := by
  let P := fun k : ℕ => x * 2^(k-1) ≤ G
  let Q := fun k : ℕ => x * 2^(k-1) ≤ 2*G
  let a := Nat.findGreatest P K
  let b := Nat.findGreatest Q K
  have ha : 1 ≤ a := Nat.le_findGreatest hK (by simpa [P] using hx : P 1)
  have ha' : a ≤ K := Nat.findGreatest_le _
  have hb' : b ≤ K := Nat.findGreatest_le _
  have step (k : ℕ) (hk : 1 ≤ k) : Q (k+1) ↔ P k := by
    unfold P Q
    rw [Nat.add_sub_cancel]
    have e : (2:ℝ)^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [e]; constructor <;> intro h <;> linarith
  have hb : b ≤ a+1 := by
    by_contra! h
    have qb : Q b := Nat.findGreatest_of_ne_zero rfl (by omega : b ≠ 0)
    have pb := (step (b-1) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)])
    have : b-1 ≤ a := Nat.le_findGreatest (by omega) pb
    omega
  change max 1 b = min K (max 1 a + 1)
  by_cases h : a < K
  · have pa : P a := Nat.findGreatest_of_ne_zero rfl (by omega : a ≠ 0)
    have : a+1 ≤ b := Nat.le_findGreatest h ((step a ha).mpr pa)
    omega
  · by_cases e : K = 1
    · omega
    have pa : P a := Nat.findGreatest_of_ne_zero rfl (by omega : a ≠ 0)
    have qa : Q a := le_trans pa (show G ≤ 2*G by linarith)
    have : a ≤ b := Nat.le_findGreatest ha' qa
    omega

private lemma exists_scale {G : ℝ} (hG : 0 < G) (x : ℝ) : ∃ z : ℕ, x ≤ G * 2^z := by
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (x/G) (by norm_num : (1:ℝ) < 2)
  exact ⟨z, by rw [mul_comm]; exact ((div_lt_iff₀ hG).mp hz).le⟩

private lemma du_scaled {G r : ℝ} (hG : 0 < G) (hr : 0 < r) (x : ℝ) :
    doubleUntil (G/r) (x/r) = doubleUntil G x / r := by
  classical
  have h1 := exists_scale (div_pos hG hr) (x/r)
  have h2 := exists_scale hG x
  have he : Nat.find h1 = Nat.find h2 := by
    apply Nat.find_congr'
    intro k
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
  unfold doubleUntil
  rw [dif_pos h1, dif_pos h2, he, div_mul_eq_mul_div]

private lemma du_double {G x : ℝ} (hG : 0 < G) (h : G < x) :
    doubleUntil G x = doubleUntil (2*G) x := by
  classical
  have h1 := exists_scale hG x
  have h2 := exists_scale (show 0 < 2*G by positivity) x
  have he (k : ℕ) : G * 2^(k+1) = 2*G * 2^k := by rw [pow_succ]; ring
  have h3 : ∃ k : ℕ, x ≤ G * 2^(k+1) := by simpa only [he] using h2
  have ee : Nat.find h3 = Nat.find h2 := Nat.find_congr' (by intro k; rw [he])
  unfold doubleUntil
  rw [dif_pos h1, dif_pos h2, Nat.find_comp_succ h1 h3 (by simpa using not_le.mpr h), ee, he]

private lemma du_same {G x : ℝ} (h : x ≤ G) : doubleUntil G x = G := by
  classical
  have hh : ∃ z : ℕ, x ≤ G * 2^z := ⟨0, by simpa using h⟩
  unfold doubleUntil
  rw [dif_pos hh, (Nat.find_eq_zero hh).mpr (by simpa using h), pow_zero, mul_one]

private structure Phase where
  G : ℝ
  a : ℕ → ℝ

private def Good (z : Phase) := 0 < z.G ∧ ∀ k, 0 ≤ z.a k
private def fresh (G : ℝ) : Phase := ⟨G, fun _ => 0⟩
private def bump (z : Phase) (k : ℕ) (x : ℝ) : Phase :=
  ⟨z.G, fun r => z.a r + if r = k then x else 0⟩
private def tick (K : ℕ) (c : ℕ → ℝ) (z : Phase) (x : ℝ) : Phase :=
  let k := indexK K z.G x
  if k < K then
    if z.G < x then fresh (doubleUntil z.G x)
    else if z.G*c k < (bump z k x).a k then fresh (2*z.G) else bump z k x
  else bump z k x

private lemma good_tick {z : Phase} (hz : Good z) (K) (c) {x} (hx : 0 < x) :
    Good (tick K c z x) := by
  have h (k) : Good (bump z k x) :=
    ⟨hz.1, fun r => add_nonneg (hz.2 _) (by split <;> [exact hx.le; exact le_rfl])⟩
  have hd : 0 < doubleUntil z.G x := by
    have := hz.1; unfold doubleUntil; split <;> positivity
  unfold tick
  dsimp only
  split_ifs <;> first | exact h _ | exact ⟨hd, fun _ => le_rfl⟩ |
    exact ⟨mul_pos (by norm_num) hz.1, fun _ => le_rfl⟩

private def Close (K : ℕ) (a b : Phase) :=
  (a.G = b.G ∧ ∀ r, 1 ≤ r → r < K → b.a r ≤ a.a r) ∨
  (a.G = 2*b.G ∧ ∀ r, 1 ≤ r → r+1 < K → a.a (r+1) ≤ b.a r)

private def Scales (c d : ℕ → ℝ) := (∀ k, c k ≤ d k) ∧ (∀ k, 1 ≤ k → d k ≤ 2*c (k+1))

private lemma close_tick {K : ℕ} (hK : 1 ≤ K) {c d : ℕ → ℝ}
    (hs : Scales c d) {a b : Phase} (ha : Good a) (hb : Good b) (h : Close K a b)
    {x : ℝ} (hx : 0 < x) : Close K (tick K c a x) (tick K d b x) := by
  by_cases hk : K = 1
  · subst K
    simp [tick, indexK, Close, bump] at h ⊢
    rcases h with ⟨e,_⟩ | e
    · exact Or.inl ⟨e, fun r hr h0 => by omega⟩
    · exact Or.inr e
  have hK' : 1 < K := by omega
  rcases h with ⟨he,hw⟩ | ⟨he,hw⟩
  · let k := indexK K b.G x
    obtain ⟨hk1,hk2⟩ := idx_bounds hK b.G x
    have eq : indexK K a.G x = k := by rw [he]
    have both : Close K (bump a k x) (bump b k x) :=
      Or.inl ⟨he, fun r hr hr' => add_le_add (hw r hr hr') le_rfl⟩
    unfold tick
    dsimp only
    rw [eq]
    by_cases hlow : k < K
    · rw [if_pos hlow, if_pos hlow]
      by_cases hbig : b.G < x
      · rw [if_pos (show a.G < x by rwa [he]), if_pos hbig]
        exact Or.inl ⟨by simp [fresh,he], fun _ _ _ => le_rfl⟩
      rw [if_neg (show ¬a.G < x by rwa [he]), if_neg hbig]
      by_cases hov : a.G*c k < (bump a k x).a k
      · rw [if_pos hov]
        split
        · exact Or.inl ⟨by simp [fresh,he], fun _ _ _ => le_rfl⟩
        · exact Or.inr ⟨by simp [fresh,bump,he], fun r _ _ =>
            add_nonneg (hb.2 _) (by split <;> [exact hx.le; exact le_rfl])⟩
      · have hle : (bump b k x).a k ≤ b.G*d k := by
          apply le_trans (add_le_add (hw k hk1 hlow) (le_refl (if k = k then x else 0)))
          refine (not_lt.mp hov).trans ?_
          rw [he]
          exact mul_le_mul_of_nonneg_left (hs.1 k) hb.1.le
        rw [if_neg hov, if_neg (not_lt.mpr hle)]
        exact both
    · rw [if_neg hlow, if_neg hlow]
      exact both
  · by_cases big : a.G < x
    · have big' : b.G < x := by linarith [hb.1]
      simp only [tick, idx_big ha.1 big, idx_big hb.1 big', hK', big, big', ↓reduceIte]
      exact Or.inl ⟨by simp only [fresh,he,du_double hb.1 big'], fun _ _ _ => le_rfl⟩
    by_cases middle : b.G < x
    · have hdu : doubleUntil b.G x = a.G := by
        rw [du_double hb.1 middle, ← he, du_same (not_lt.mp big)]
      unfold tick
      dsimp only
      rw [idx_big hb.1 middle, if_pos hK', if_pos middle, hdu]
      have left : ∀ k, Close K (bump a k x) (fresh a.G) := fun k =>
        Or.inl ⟨rfl, fun r _ _ => add_nonneg (ha.2 r) (by split <;> [exact hx.le; exact le_rfl])⟩
      split
      · split
        · exact Or.inr ⟨rfl, fun _ _ _ => le_rfl⟩
        · exact left _
      · exact left _
    let k := indexK K b.G x
    let l := indexK K a.G x
    have el : l = min K (k+1) := by
      unfold l; rw [he]; exact idx_shift hK hb.1 (not_lt.mp middle)
    have hk1 : 1 ≤ k := (idx_bounds hK b.G x).1
    have both : Close K (bump a l x) (bump b k x) := by
      refine Or.inr ⟨he, fun r hr hr' => add_le_add (hw r hr hr') ?_⟩
      simp only [show r+1 = l ↔ r = k by omega, le_refl]
    have alone : Close K (bump a l x) (fresh (2*b.G)) :=
      Or.inl ⟨he, fun r _ _ => add_nonneg (ha.2 r) (by split <;> [exact hx.le; exact le_rfl])⟩
    simp only [tick, if_neg big, if_neg middle]
    by_cases hl : l < K
    · have hk' : k < K := by omega
      rw [if_pos hl, if_pos hk']
      split
      · rename_i ov
        have eq : k+1 = l := by omega
        have hle : (bump a l x).a l ≤ (bump b k x).a k := by
          simpa [bump,eq] using add_le_add (hw k hk1 (by omega)) (le_refl x)
        have hc : b.G*d k ≤ a.G*c l := by
          rw [he, ← eq]
          linarith only [mul_le_mul_of_nonneg_left (hs.2 k hk1) hb.1.le]
        have hsat : b.G*d k < (bump b k x).a k := hc.trans_lt (lt_of_lt_of_le ov hle)
        rw [if_pos hsat]
        exact Or.inr ⟨by simp [fresh, he], fun _ _ _ => le_rfl⟩
      · split <;> [exact alone; exact both]
    · rw [if_neg hl]
      split
      · split <;> [exact alone; exact both]
      · exact both

private def pack (w : ℝ → ℝ) (s : Fin m → ℝ) (z : Phase) : LevelState m :=
  ⟨z.G / topSpeed s, fun k i => z.a k * unitVec w s k i⟩

variable {w : ℝ → ℝ} {N : Finset (Fin m) → (Fin m → ℝ) → ℝ}
  {C : (Fin m → ℝ) → ℕ → ℝ}

private structure Model (w : ℝ → ℝ) (N : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (C : (Fin m → ℝ) → ℕ → ℝ) : Prop where
  pos : ∀ s k, 0 < C s k
  test : ∀ s k a, 0 ≤ a → N (feasibleSet s k) (fun i => a * unitVec w s k i) = a / C s k
  mono : ∀ s t k l (d : ℝ), 0 < d → feasibleSet s k ⊆ feasibleSet t l →
    (∀ i, roundSpeed (s i) ≤ d * roundSpeed (t i)) → C s k ≤ d * C t l

private def normalized (C : (Fin m → ℝ) → ℕ → ℝ) (s : Fin m → ℝ) (k : ℕ) := C s k / topSpeed s

private lemma simulate (h : Model w N C) (s : Fin m → ℝ) (z : Phase) (hz : Good z) {x : ℝ} (hx : 0 < x) :
    levelStep w N s (pack w s z) x = pack w s (tick (numGroups m) (normalized C s) z x) := by
  let k := indexK (numGroups m) z.G x
  have update : (fun r i => if r = k ∧ i ∈ feasibleSet s k then
      (pack w s z).C r i + propShare w s (feasibleSet s k) i * x / roundSpeed (s i)
      else (pack w s z).C r i) = (fun r i => (bump z k x).a r * unitVec w s r i) := by
    funext r i
    by_cases hr : r = k
    · subst r
      by_cases hi : i ∈ feasibleSet s k
      · simp only [pack,bump,hi,and_self,↓reduceIte,unitVec]; ring
      · simp [hi,pack,bump,unitVec,propShare]
    · simp [hr,pack,bump]
  have hkey : (k ≤ numGroups m - 1) ↔ k < numGroups m := by unfold numGroups; omega
  have hg : groupSpeed s 1 = topSpeed s := by simp [groupSpeed]
  have htop := top_pos s
  unfold levelStep tick
  dsimp only
  simp only [show (pack w s z).lam = z.G / topSpeed s from rfl, normalize_level]
  by_cases hk : k < numGroups m
  · rw [if_pos (hkey.mpr hk), if_pos hk]
    by_cases hbig : z.G < x
    · rw [if_pos hbig, if_pos (show z.G / topSpeed s < x / groupSpeed s 1 by
        rwa [hg, div_lt_div_iff_of_pos_right htop])]
      simp [hg, du_scaled hz.1 htop, pack, fresh]
    · rw [if_neg hbig, if_neg (show ¬ z.G / topSpeed s < x / groupSpeed s 1 by
        rwa [hg, div_lt_div_iff_of_pos_right htop])]
      have hn : 0 ≤ (bump z k x).a k := by simp [bump]; exact add_nonneg (hz.2 _) hx.le
      have nr := (congrArg (N (feasibleSet s k)) (congrFun update k)).trans (h.test s k _ hn)
      simp only [eq_self] at nr
      have hiff : (z.G * normalized C s k < (bump z k x).a k) ↔
          z.G / topSpeed s < (bump z k x).a k / C s k := by
        rw [lt_div_iff₀ (h.pos s k)]
        unfold normalized
        ring_nf
      split
      · rename_i hov
        rw [if_pos (hiff.mpr (lt_of_lt_of_eq hov nr))]
        simp [pack, fresh, mul_div_assoc]
      · rename_i hno
        rw [if_neg (show ¬ z.G * normalized C s k < (bump z k x).a k from
          fun ho => hno ((hiff.mp ho).trans_eq nr.symm)), update]
        rfl
  · rw [if_neg (mt hkey.mp hk), if_neg hk, update]
    rfl

private lemma coupled (h : Model w N C) (s t : Fin m → ℝ)
    (hr : Scales (normalized C s) (normalized C t)) (p : ℕ → ℝ) (j : ℕ)
    (hp : ∀ i, i ≤ j → 0 < p i) :
    ∃ a b, levelStateBefore w N s p (j+1) = pack w s a ∧
      levelStateBefore w N t p (j+1) = pack w t b ∧ Good a ∧ Good b ∧ Close (numGroups m) a b := by
  induction j with
  | zero =>
    have hg : Good (fresh (p 0)) := ⟨hp 0 le_rfl, fun _ => le_rfl⟩
    refine ⟨fresh (p 0), fresh (p 0), ?_, ?_, hg,hg,Or.inl ⟨rfl,fun _ _ _ => le_rfl⟩⟩ <;>
      simp [levelStateBefore, pack, fresh, groupSpeed]
  | succ j ih =>
    obtain ⟨a,b,ea,eb,ha,hb,hc⟩ := ih (fun i hi => hp i (by omega))
    have hx := hp (j+1) le_rfl
    refine ⟨_,_,?_,?_,good_tick ha (numGroups m) (normalized C s) hx,
      good_tick hb (numGroups m) (normalized C t) hx,
      close_tick (by unfold numGroups; omega) hr ha hb hc hx⟩
    · rw [levelStateBefore, ea]; exact simulate h s a ha hx
    · rw [levelStateBefore, eb]; exact simulate h t b hb hx

private lemma order_coupled (h : Model w N C) (s t : Fin m → ℝ)
    (hr : Scales (normalized C s) (normalized C t)) (p : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (j : Fin n) (hj : 1 ≤ j.val) :
    let a := levelLam w N s (extendSeq p) j.val * topSpeed s
    let b := levelLam w N t (extendSeq p) j.val * topSpeed t
    b ≤ a ∧ a ≤ 2*b := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show j.val ≠ 0 by omega)
  obtain ⟨a,b,ea,eb,ha,hb,hc⟩ := coupled h s t hr (extendSeq p) u (by
    intro i hi
    have hin : i < n := by omega
    rw [show extendSeq p i = p ⟨i,hin⟩ from dif_pos hin]
    exact hp _)
  simp only [levelLam,hu,ea,eb,pack,div_mul_cancel₀ _ (top_pos s).ne',div_mul_cancel₀ _ (top_pos t).ne']
  rcases hc with ⟨e,_⟩ | ⟨e,_⟩ <;> constructor <;> linarith [hb.1]

private lemma rnd_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : roundSpeed x ≤ roundSpeed y :=
  zpow_le_zpow_right₀ (by norm_num) (Int.log_mono_right hx h)

private lemma rnd_double {x : ℝ} (hx : 0 < x) : roundSpeed (2*x) = 2*roundSpeed x := by
  have he : Int.log 2 (2*x) = Int.log 2 x + 1 := by
    have hx' : 0 < 2*x := by positivity
    apply le_antisymm
    · apply Int.lt_add_one_iff.mp
      apply (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hx').mp
      push_cast
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm (2:ℝ)]
      exact mul_lt_mul_of_pos_right (by simpa using Int.lt_zpow_succ_log_self (by decide : 1 < 2) x)
        (by norm_num)
    · apply (Int.zpow_le_iff_le_log (by decide : 1 < 2) hx').mp
      push_cast
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_right (by simpa using Int.zpow_log_le_self (by decide : 1 < 2) hx)
        (by norm_num)
  unfold roundSpeed
  rw [he,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]

private lemma stability (h : Model w N C) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (i : Fin m) (j : Fin n) (hj : 1 ≤ j.val) :
    levelLam w N (speedUp s i) (extendSeq p) j.val ≤ levelLam w N s (extendSeq p) j.val ∧
    levelLam w N s (extendSeq p) j.val / 2 ≤ levelLam w N (speedUp s i) (extendSeq p) j.val := by
  let t := speedUp s i
  have : Nonempty (Fin m) := ⟨i⟩
  have hle (r) : roundSpeed (s r) ≤ roundSpeed (t r) := by
    by_cases e : r = i
    · subst r; simp [t,speedUp,rnd_double (hs i)]; linarith [rnd_pos (s i)]
    · simp [t,speedUp,e]
  have hge (r) : roundSpeed (t r) ≤ 2*roundSpeed (s r) := by
    by_cases e : r = i
    · subst r; simp [t,speedUp,rnd_double (hs i)]
    · simp [t,speedUp,e]; linarith [rnd_pos (s r)]
  have topcase : topSpeed t = topSpeed s ∨ topSpeed t = 2*topSpeed s := by
    obtain ⟨a,ha⟩ := exists_eq_ciSup_of_finite (f := s)
    obtain ⟨b,hb⟩ := exists_eq_ciSup_of_finite (f := t)
    have h1 : roundSpeed (s a) ≤ roundSpeed (t b) := (hle a).trans
      (rnd_mono (by by_cases e : a = i <;> simp [t,speedUp,e,hs])
        ((le_ciSup (Set.finite_range t).bddAbove a).trans_eq hb.symm))
    have h2 : roundSpeed (t b) ≤ 2*roundSpeed (s a) := (hge b).trans
      (mul_le_mul_of_nonneg_left (rnd_mono (hs b)
        ((le_ciSup (Set.finite_range s).bddAbove b).trans_eq ha.symm)) (by norm_num))
    have h3 : Int.log 2 (s a) ≤ Int.log 2 (t b) :=
      (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp h1
    have h4 : Int.log 2 (t b) ≤ Int.log 2 (s a)+1 := by
      apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)]
      exact h2
    unfold topSpeed roundSpeed
    rw [← ha, ← hb]
    rcases show Int.log 2 (t b) = Int.log 2 (s a) ∨ Int.log 2 (t b) = Int.log 2 (s a)+1 by omega with e|e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm])
  have ts := top_pos s
  rcases topcase with e|e
  · have scale : Scales (normalized C s) (normalized C t) := by
      constructor
      · intro k
        have sub : feasibleSet s k ⊆ feasibleSet t k := by
          intro r hr
          exact mem_filter.mpr ⟨mem_univ _, (show groupSpeed t k = groupSpeed s k by
            simp [groupSpeed,e]).le.trans (((mem_filter.mp hr).2).trans (hle r))⟩
        unfold normalized
        rw [e]
        have he := h.mono s t k k 1 (by norm_num) sub (fun r => by simpa using hle r)
        exact div_le_div_of_nonneg_right (by simpa using he) ts.le
      · intro k hk
        have sub : feasibleSet t k ⊆ feasibleSet s (k+1) := by
          intro r hr
          have eg : groupSpeed t k = 2*groupSpeed s (k+1) := by
            unfold groupSpeed
            rw [e,Nat.add_sub_cancel, show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ, Nat.sub_add_cancel hk]]
            ring
          exact mem_filter.mpr ⟨mem_univ _, by linarith only [eg,(mem_filter.mp hr).2,hge r]⟩
        unfold normalized
        rw [e,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.mono t s k (k+1) 2 (by norm_num) sub hge) ts.le
    obtain ⟨h1,h2⟩ := order_coupled h s t scale p hp j hj
    rw [e] at h1 h2
    exact ⟨le_of_mul_le_mul_right h1 ts, by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply le_of_mul_le_mul_right _ ts; linarith only [h2]⟩
  · have scale : Scales (normalized C t) (normalized C s) := by
      constructor
      · intro k
        have sub : feasibleSet t k ⊆ feasibleSet s k := by
          intro r hr
          have eg : groupSpeed t k = 2*groupSpeed s k := by simp [groupSpeed,e,mul_div_assoc]
          exact mem_filter.mpr ⟨mem_univ _, by linarith only [eg,(mem_filter.mp hr).2,hge r]⟩
        unfold normalized
        rw [e,div_le_div_iff₀ (by positivity) ts]
        linarith only [mul_le_mul_of_nonneg_right (h.mono t s k k 2 (by norm_num) sub hge) ts.le]
      · intro k hk
        have sub : feasibleSet s k ⊆ feasibleSet t (k+1) := by
          intro r hr
          have eg : groupSpeed t (k+1) = groupSpeed s k := by
            unfold groupSpeed
            rw [e,Nat.add_sub_cancel, show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ, Nat.sub_add_cancel hk]]
            field_simp
          exact mem_filter.mpr ⟨mem_univ _, eg.le.trans (((mem_filter.mp hr).2).trans (hle r))⟩
        have he := h.mono s t k (k+1) 1 (by norm_num) sub (fun r => by simpa using hle r)
        unfold normalized
        rw [e,← mul_div_assoc, div_le_div_iff₀ ts (by positivity)]
        linarith only [mul_le_mul_of_nonneg_right he ts.le]
    obtain ⟨h1,h2⟩ := order_coupled h t s scale p hp j hj
    rw [e] at h1 h2
    change levelLam w N t _ _ ≤ _ ∧ _ ≤ levelLam w N t _ _
    constructor
    · apply le_of_mul_le_mul_right _ ts; linarith only [h2]
    · apply le_of_mul_le_mul_right _ ts; linarith only [h1]

private def qCap (q : ℝ) (s : Fin m → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ feasibleSet s k, alg3Weight q (roundSpeed (s i))) ^ (1 / (q / (q-1)))

private lemma root_pow {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : (x ^ q) ^ (1/q) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hq.ne', Real.rpow_one]

private lemma q_model (hm : 0 < m) (q : ℝ) (hq : 1 < q) :
    Model (alg3Weight q) (alg3Norm q) (qCap (m := m) q) := by
  let d := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hd : 0 < d := div_pos hq0 (by linarith)
  have conj : Real.HolderConjugate q d := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  constructor
  · intro s k
    obtain ⟨i₀,hi⟩ := fastest hm s
    exact Real.rpow_pos_of_pos (sum_pos (fun i _ => Real.rpow_pos_of_pos (rnd_pos _) _)
      ⟨i₀,(hi k).1⟩) _
  · intro s k a ha
    obtain ⟨i₀,hi⟩ := fastest hm s
    let v := fun i => roundSpeed (s i)
    have hv (i) : 0 < v i := rnd_pos _
    let S := feasibleSet s k
    let U := ∑ i ∈ S, v i ^ d
    have hU : 0 < U := sum_pos (fun i _ => Real.rpow_pos_of_pos (hv i) _) ⟨i₀, (hi k).1⟩
    have hdq : (d-1)*q = d := by
      unfold d; have : q - 1 ≠ 0 := by linarith
      field_simp; ring
    have eq : ∑ i ∈ S, |a * unitVec (alg3Weight q) s k i| ^ q = (a/U)^q * U := by
      conv_rhs => arg 2; unfold U
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hvec : a * unitVec (alg3Weight q) s k i = a/U * v i ^ (d-1) := by
        simp only [unitVec, propShare, show i ∈ feasibleSet s k from hi, ↓reduceIte]
        change a * (v i ^ d / U / v i) = _
        rw [Real.rpow_sub_one (hv i).ne']
        ring
      rw [hvec, abs_of_nonneg (mul_nonneg (div_nonneg ha hU.le)
        (Real.rpow_nonneg (hv i).le _)), Real.mul_rpow (div_nonneg ha hU.le)
        (Real.rpow_nonneg (hv i).le _), ← Real.rpow_mul (hv i).le, hdq]
    have hinv : 1/q + 1/d = 1 := by
      simpa [one_div] using (Real.holderConjugate_iff.mp conj).2
    change (∑ i ∈ S, |a * unitVec (alg3Weight q) s k i| ^ q) ^ (1/q) = a / U ^ (1/d)
    rw [eq, Real.mul_rpow (Real.rpow_nonneg (div_nonneg ha hU.le) _) hU.le,
      root_pow (div_nonneg ha hU.le) hq0, eq_div_iff (by positivity : U ^ (1/d) ≠ 0),
      mul_assoc, ← Real.rpow_add hU, hinv, Real.rpow_one, div_mul_cancel₀ a hU.ne']
  · intro s t k l u hu sub he
    let V := ∑ i ∈ feasibleSet t l, roundSpeed (t i) ^ d
    have hn : 0 ≤ V := sum_nonneg (fun i _ => Real.rpow_nonneg (rnd_pos _).le _)
    have hh : (∑ i ∈ feasibleSet s k, roundSpeed (s i) ^ d) ≤ u ^ d * V := by
      unfold V
      rw [mul_sum]
      refine le_trans (sum_le_sum (s := feasibleSet s k) (g := fun i => u ^ d * roundSpeed (t i) ^ d)
        (fun i _ => ?_)) (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
          mul_nonneg (Real.rpow_nonneg hu.le _) (Real.rpow_nonneg (rnd_pos _).le _)))
      rw [← Real.mul_rpow hu.le (rnd_pos _).le]
      exact Real.rpow_le_rpow (rnd_pos _).le (he i) hd.le
    exact (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (rnd_pos _).le _)
      hh (by positivity : 0 ≤ 1/d)).trans_eq (by
        rw [Real.mul_rpow (Real.rpow_nonneg hu.le _) hn, root_pow hu.le hd]; rfl)

private lemma rs_le {x : ℝ} (hx : 0 < x) : roundSpeed x ≤ x := by
  simpa [roundSpeed] using Int.zpow_log_le_self (by decide : 1 < 2) hx

private lemma max_round (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (i : Fin m) :
    roundSpeed (s i) ≤ topSpeed s := rnd_mono (hs i) (le_ciSup (Set.finite_range s).bddAbove i)

private def chosen (w : ℝ → ℝ) (N : Finset (Fin m) → (Fin m → ℝ) → ℝ)
    (s : Fin m → ℝ) (p : Fin n → ℝ) (j : Fin n) : ℕ :=
  jobLevel s (levelLam w N s (extendSeq p) j.val) (p j)

private lemma shares (hw : ∀ x, 0 < x → 0 < w x) (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j)
    (j : Fin n) (i : Fin m) : levelFrac w N s (extendSeq p) j.val i =
      propShare w s (feasibleSet s (chosen w N s p j)) i := by
  unfold levelFrac chosen
  by_cases hj : j.val = 0
  · have hk : jobLevel s 0 (p j) = 1 := by
      unfold jobLevel
      rw [Nat.findGreatest_eq_zero_iff.mpr (by intro k _ _; simpa using (hp j).not_ge)]
      rfl
    simp only [hj, ↓reduceIte, levelLam, levelStateBefore, hk]
    unfold propShare
    split
    · rename_i hi
      let S := feasibleSet s 1
      have he (r) (hr : r ∈ S) : roundSpeed (s r) = topSpeed s :=
        le_antisymm (max_round s hs r) (by simpa [groupSpeed] using (mem_filter.mp hr).2)
      have es : (∑ r ∈ S, w (roundSpeed (s r))) = S.card * w (topSpeed s) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun r hr => congrArg w (he r hr)
      rw [he i hi, es]
      have hw' := hw _ (top_pos s)
      have hc : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
      change 1 / (S.card : ℝ) = _
      field_simp
    · rfl
  · rw [if_neg hj, show extendSeq p j.val = p j from dif_pos j.isLt]

private lemma weight_pos (hw : ∀ x, 0 < x → 0 < w x) (s : Fin m → ℝ) (S : Finset (Fin m))
    (hS : S.Nonempty) : 0 < ∑ i ∈ S, w (roundSpeed (s i)) :=
  sum_pos (fun _ _ => hw _ (rnd_pos _)) hS

private lemma share_mass (hw : ∀ x, 0 < x → 0 < w x) (hm : 0 < m) (s : Fin m → ℝ) (k) :
    ∑ i, propShare w s (feasibleSet s k) i = 1 := by
  obtain ⟨r,hr⟩ := fastest hm s
  simp only [propShare, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  exact div_self (weight_pos hw _ _ ⟨r,(hr k).1⟩).ne'

private lemma share_nonneg (hw : ∀ x, 0 < x → 0 < w x) (s : Fin m → ℝ) (S : Finset (Fin m))
    (i : Fin m) : 0 ≤ propShare w s S i := by
  unfold propShare
  split
  · rename_i hi; exact div_nonneg (hw _ (rnd_pos _)).le (weight_pos hw _ _ ⟨i,hi⟩).le
  · exact le_rfl

private lemma history_eq {a b : ℕ → ℝ} {j : ℕ} (he : ∀ k, k < j → a k = b k) :
    levelStateBefore w N s a j = levelStateBefore w N s b j := by
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [levelStateBefore, he 0 (by decide)]
  | more j _ ih => rw [levelStateBefore, levelStateBefore, ih (fun k hk => he k (by omega)),
      he (j+1) (by omega)]

private lemma job_side (hw : ∀ x, 0 < x → 0 < w x) : JobMonotone (levelAlg w N) := by
  intro b hb j pre hpre past x y hx hxy
  by_cases hm : 0 < m
  · let reports := fun x => Fin.snoc (α := fun _ : Fin (j+1) => ℝ) pre x
    have pos (x : ℝ) (hx : 0 < x) (k) : 0 < reports x k := by
      unfold reports
      refine Fin.lastCases ?_ (fun r => ?_) k
      · simpa using hx
      · simpa using hpre r
    have old (x : ℝ) (k) (hk : k < j) : extendSeq (reports x) k = pre ⟨k,hk⟩ := by
      unfold extendSeq reports
      rw [dif_pos (by omega : k < j+1)]
      exact Fin.snoc_castSucc (α := fun _ : Fin (j+1) => ℝ) x pre ⟨k,hk⟩
    have he : levelLam w N b (extendSeq (reports x)) j =
        levelLam w N b (extendSeq (reports y)) j := by
      unfold levelLam
      rw [history_eq (w := w) (N := N) (s := b) (a := extendSeq (reports x))
        (b := extendSeq (reports y)) (j := j) (by intro k hk; rw [old x k hk, old y k hk])]
    let l := levelLam w N b (extendSeq (reports y)) j
    let S := feasibleSet b (jobLevel b l x)
    let U := feasibleSet b (jobLevel b l y)
    have hlev : jobLevel b l y ≤ jobLevel b l x :=
      max_le_max le_rfl (Nat.findGreatest_mono_left (fun _ h => hxy.trans h) _)
    have hsub : U ⊆ S := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ (mem_filter.mp hi).2⟩
      exact div_le_div_of_nonneg_left (top_pos b).le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hlev 1))
    have hex (v : ℝ) (hpv : 0 < v) (hv : levelLam w N b (extendSeq (reports v)) j = l) :
        unitTime (levelAlg w N) b j pre past v =
          ∑ i, propShare w b (feasibleSet b (jobLevel b l v)) i / b i := by
      refine sum_congr rfl fun i _ => ?_
      have hi := shares (N := N) hw hb (pos v hpv) (Fin.last j) i
      simp only [chosen,Fin.val_last,hv,show reports v (Fin.last j) = v by simp [reports]] at hi
      exact congrArg (fun a => a / b i) hi
    rw [hex y (hx.trans_le hxy) rfl, hex x hx he]
    let z := 1 / groupSpeed b (jobLevel b l y)
    have hgp : 0 < groupSpeed b (jobLevel b l y) := div_pos (top_pos _) (by positivity)
    have step (i) : propShare w b U i * (1/b i-z) ≤ propShare w b S i * (1/b i-z) := by
      by_cases hi : i ∈ U
      · have hz : 1/b i ≤ z := one_div_le_one_div_of_le hgp
          (((mem_filter.mp hi).2).trans (rs_le (hb i)))
        apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr hz)
        simp only [propShare, hi, hsub hi, ↓reduceIte]
        exact div_le_div_of_nonneg_left (hw _ (rnd_pos _)).le (weight_pos hw _ _ ⟨i,hi⟩)
          (sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => (hw _ (rnd_pos _)).le))
      · have hz : z ≤ 1/b i := by
          apply one_div_le_one_div_of_le (hb i)
          by_contra! bad
          have htop : roundSpeed (b i) < groupSpeed b (jobLevel b l y) := by
            simpa [U, feasibleSet] using hi
          unfold groupSpeed topSpeed roundSpeed at htop bad
          rw [← zpow_natCast (2:ℝ), ← zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)] at htop bad
          have hlog := (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).lt_iff_lt.mp htop
          have hu := Int.lt_zpow_succ_log_self (by decide : 1 < 2) (b i)
          push_cast at hu
          exact (not_lt.mpr (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            (by omega : Int.log 2 (b i)+1 ≤ Int.log 2 (⨆ i, b i) - ↑(jobLevel b l y - 1))))
              (bad.trans hu)
        have hzero : propShare w b U i = 0 := if_neg hi
        rw [hzero, zero_mul]
        exact mul_nonneg (share_nonneg hw _ _ _) (sub_nonneg.mpr hz)
    have hsum := sum_le_sum (s := univ) (fun i _ => step i)
    simp only [mul_sub, mul_one_div, sum_sub_distrib, ← sum_mul, U, S, share_mass hw hm] at hsum
    exact (sub_le_sub_iff_right _).mp hsum
  · have : IsEmpty (Fin m) := ⟨fun i => hm (Nat.zero_lt_of_lt i.isLt)⟩
    simp [unitTime]

private lemma threshold_case (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (i : Fin m) :
    topSpeed (speedUp s i) = topSpeed s ∨ topSpeed (speedUp s i) = 2*topSpeed s := by
  let t := speedUp s i
  have : Nonempty (Fin m) := ⟨i⟩
  have hle (r) : roundSpeed (s r) ≤ roundSpeed (t r) := by
    by_cases e : r = i
    · subst r; simp [t,speedUp,rnd_double (hs i)]; linarith [rnd_pos (s i)]
    · simp [t,speedUp,e]
  have hge (r) : roundSpeed (t r) ≤ 2*roundSpeed (s r) := by
    by_cases e : r = i
    · subst r; simp [t,speedUp,rnd_double (hs i)]
    · simp [t,speedUp,e]; linarith [rnd_pos (s r)]
  have topcase : topSpeed t = topSpeed s ∨ topSpeed t = 2*topSpeed s := by
    obtain ⟨a,ha⟩ := exists_eq_ciSup_of_finite (f := s)
    obtain ⟨b,hb⟩ := exists_eq_ciSup_of_finite (f := t)
    have h1 : roundSpeed (s a) ≤ roundSpeed (t b) := (hle a).trans
      (rnd_mono (by by_cases e : a = i <;> simp [t,speedUp,e,hs])
        ((le_ciSup (Set.finite_range t).bddAbove a).trans_eq hb.symm))
    have h2 : roundSpeed (t b) ≤ 2*roundSpeed (s a) := (hge b).trans
      (mul_le_mul_of_nonneg_left (rnd_mono (hs b)
        ((le_ciSup (Set.finite_range s).bddAbove b).trans_eq ha.symm)) (by norm_num))
    have h3 : Int.log 2 (s a) ≤ Int.log 2 (t b) :=
      (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp h1
    have h4 : Int.log 2 (t b) ≤ Int.log 2 (s a)+1 := by
      apply (zpow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).le_iff_le.mp
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)]
      exact h2
    unfold topSpeed roundSpeed
    rw [← ha, ← hb]
    rcases show Int.log 2 (t b) = Int.log 2 (s a) ∨ Int.log 2 (t b) = Int.log 2 (s a)+1 by omega with e|e
    · exact Or.inl (by rw [e])
    · exact Or.inr (by rw [e,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm])
  exact topcase

private lemma idx_mono (K : ℕ) {G H x : ℝ} (hle : G ≤ H) : indexK K G x ≤ indexK K H x :=
  max_le_max le_rfl (Nat.findGreatest_mono_left (fun _ h => h.trans hle) _)

private lemma idx_near (K : ℕ) {G H x : ℝ} (hle : H ≤ 2*G) :
    indexK K H x ≤ indexK K G x + 1 := by
  let P := fun k : ℕ => x * 2^(k-1) ≤ G
  let Q := fun k : ℕ => x * 2^(k-1) ≤ H
  let a := Nat.findGreatest P K
  let b := Nat.findGreatest Q K
  have hb' : b ≤ K := Nat.findGreatest_le _
  change max 1 b ≤ max 1 a + 1
  by_contra! bad
  have qb : Q b := Nat.findGreatest_of_ne_zero rfl (by omega : b ≠ 0)
  have pb : P (b-1) := by
    unfold Q at qb
    rw [show b-1 = (b-1-1)+1 by omega,pow_succ] at qb
    unfold P
    linarith
  have : b-1 ≤ a := Nat.le_findGreatest (by omega) pb
  omega

private lemma thresh_near (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) (i : Fin m)
    {l u : ℝ} (hle : u ≤ l) (hge : l/2 ≤ u) (x : ℝ) :
    let t := speedUp s i
    let r := groupSpeed s (jobLevel s l x)
    let v := groupSpeed t (jobLevel t u x)
    r ≤ v ∧ v ≤ 2*r := by
  let t := speedUp s i
  let k := jobLevel s l x
  let j := jobLevel t u x
  have hs' : k = indexK (numGroups m) (l * topSpeed s) x := by
    rw [← normalize_level, mul_div_cancel_right₀ _ (top_pos s).ne']
  have ht' : j = indexK (numGroups m) (u * topSpeed t) x := by
    rw [← normalize_level, mul_div_cancel_right₀ _ (top_pos t).ne']
  have ts := top_pos s
  have hk : 1 ≤ k := le_max_left _ _
  have hj : 1 ≤ j := le_max_left _ _
  have hpow (r : ℕ) (hr : 1 ≤ r) : (2:ℝ)^(r+1-1) = 2^(r-1)*2 := by
    rw [Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel hr]
  change groupSpeed s k ≤ groupSpeed t j ∧ groupSpeed t j ≤ 2 * groupSpeed s k
  rcases threshold_case s hs i with e|e
  · change topSpeed t = _ at e
    rw [e] at ht'
    have hjk : j ≤ k := by rw [hs',ht']; exact idx_mono _ (mul_le_mul_of_nonneg_right hle ts.le)
    have hkj : k ≤ j+1 := by
      rw [hs',ht']; apply idx_near; linarith only [mul_le_mul_of_nonneg_right hge ts.le]
    unfold groupSpeed
    rw [e]
    rcases show k = j ∨ k = j+1 by omega with he|he
    · rw [he]; constructor <;> first | exact le_rfl | exact le_mul_of_one_le_left (by positivity) (by norm_num)
    · rw [he,hpow j hj]; constructor <;> field_simp <;> linarith
  · change topSpeed t = _ at e
    rw [e] at ht'
    have hjk : k ≤ j := by
      rw [hs',ht']; apply idx_mono; linarith only [mul_le_mul_of_nonneg_right hge ts.le]
    have hkj : j ≤ k+1 := by
      rw [hs',ht']; apply idx_near; linarith only [mul_le_mul_of_nonneg_right hle ts.le]
    unfold groupSpeed
    rw [e]
    rcases show j = k ∨ j = k+1 by omega with he|he
    · rw [he]; constructor <;> field_simp <;> linarith
    · rw [he,hpow k hk]; constructor <;> field_simp <;> linarith

private lemma gain (h : Model w N C) (hw : ∀ x, 0 < x → 0 < w x)
    (hw' : ∀ x, 0 < x → w x ≤ w (2*x)) (hs : ∀ i, 0 < s i) (i : Fin m)
    (hp : ∀ j, 0 < p j) (j : Fin n) :
    levelFrac w N s (extendSeq p) j.val i ≤ levelFrac w N (speedUp s i) (extendSeq p) j.val i := by
  let t := speedUp s i
  have ht (r) : 0 < t r := by by_cases e : r = i <;> simp [t,speedUp,e,hs]
  rw [shares hw hs hp,shares hw ht hp]
  let S := feasibleSet s (chosen w N s p j)
  let U := feasibleSet t (chosen w N t p j)
  let l := levelLam w N s (extendSeq p) j.val
  let u := levelLam w N t (extendSeq p) j.val
  have limits : u ≤ l ∧ l/2 ≤ u := by
    by_cases e : j.val = 0
    · simp [l,u,e,levelLam,levelStateBefore]
    · exact stability h s hs p hp i j (by omega)
  obtain ⟨hlo,hhi⟩ := thresh_near s hs i limits.1 limits.2 (p j)
  change propShare w s S i ≤ propShare w t U i
  by_cases hi : i ∈ S
  · have ei : roundSpeed (t i) = 2*roundSpeed (s i) := by simp [t,speedUp,rnd_double (hs i)]
    have hu : i ∈ U := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [ei]
      exact hhi.trans (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (by norm_num))
    let f := fun r => w (roundSpeed (s r))
    let g := fun r => w (roundSpeed (t r))
    have coef : f i ≤ g i := by unfold f g; rw [ei]; exact hw' _ (rnd_pos _)
    have sub : U.erase i ⊆ S.erase i := by
      intro r hr
      obtain ⟨he,hr⟩ := mem_erase.mp hr
      have er : t r = s r := by simp [t,speedUp,he]
      exact mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,hlo.trans (by rw [← er]; exact (mem_filter.mp hr).2)⟩⟩
    have rest : (∑ r ∈ U.erase i, g r) ≤ ∑ r ∈ S.erase i, f r := by
      refine le_trans (sum_le_sum (g := f) (fun r hr => ?_))
        (sum_le_sum_of_subset_of_nonneg sub (fun r _ _ => (hw _ (rnd_pos _)).le))
      simp [g,f,t,speedUp,(mem_erase.mp hr).1]
    simp only [propShare,hi,hu,↓reduceIte]
    rw [div_le_div_iff₀ (weight_pos hw _ _ ⟨i,hi⟩) (weight_pos hw _ _ ⟨i,hu⟩)]
    change f i * ∑ r ∈ U, g r ≤ g i * ∑ r ∈ S, f r
    rw [← sum_erase_add _ g hu, ← sum_erase_add _ f hi]
    have hm := mul_le_mul coef rest (sum_nonneg fun r _ => (hw _ (rnd_pos _)).le)
      (show 0 ≤ g i from (hw _ (rnd_pos _)).le)
    linarith only [hm]
  · rw [show propShare w s S i = 0 from if_neg hi]
    exact share_nonneg hw _ _ _

private lemma rounded_eq {t : Fin m → ℝ} (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (he : ∀ i, roundSpeed (s i) = roundSpeed (t i)) (i : Fin m) (p : ℕ → ℝ) (j : ℕ) :
    levelFrac w N s p j i = levelFrac w N t p j i := by
  have : Nonempty (Fin m) := ⟨i⟩
  have hh : topSpeed s = topSpeed t := by
    obtain ⟨a,ha⟩ := exists_eq_ciSup_of_finite (f := s)
    obtain ⟨b,hb⟩ := exists_eq_ciSup_of_finite (f := t)
    apply le_antisymm
    · exact (show topSpeed s = roundSpeed (t a) by rw [← he,ha]; rfl).le.trans (max_round t ht _)
    · exact (show topSpeed t = roundSpeed (s b) by rw [he,hb]; rfl).le.trans (max_round s hs _)
  have groups (k) : groupSpeed s k = groupSpeed t k := by simp [groupSpeed, hh]
  have sets (k) : feasibleSet s k = feasibleSet t k := by
    ext r
    simp [feasibleSet,groups,he]
  have levels (l x) : jobLevel s l x = jobLevel t l x := by
    unfold jobLevel
    congr 1
    apply le_antisymm <;> apply Nat.findGreatest_mono_left <;> intro k hk <;> simpa [groups] using hk
  have props (S) (r) : propShare w s S r = propShare w t S r := by simp only [propShare,he]
  have step (z : LevelState m) (x) : levelStep w N s z x = levelStep w N t z x := by
    simp only [levelStep, levels, sets, groups, props, he]
  have states (r) : levelStateBefore w N s p r = levelStateBefore w N t p r := by
    induction r using Nat.twoStepInduction with
    | zero => rfl
    | one => simp [levelStateBefore,groupSpeed,hh]
    | more r _ ih => rw [levelStateBefore, levelStateBefore, ih, step]
  simp only [levelFrac, levelLam, states, levels, sets, props]

private lemma gain_any (h : Model w N C) (hw : ∀ x, 0 < x → 0 < w x)
    (hw' : ∀ x, 0 < x → w x ≤ w (2*x)) (hs : ∀ i, 0 < s i) (i : Fin m)
    (hp : ∀ j, 0 < p j) (j : Fin n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    levelFrac w N (Function.update s i a) (extendSeq p) j.val i ≤
    levelFrac w N (Function.update s i b) (extendSeq p) j.val i := by
  have pos (x : ℝ) (hx : 0 < x) (r) : 0 < Function.update s i x r := by
    by_cases e : r = i <;> simp [e,hx,hs]
  have many (k : ℕ) : levelFrac w N (Function.update s i a) (extendSeq p) j.val i ≤
      levelFrac w N (Function.update s i (2^k*a)) (extendSeq p) j.val i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : Function.update s i (2^(k+1)*a) = speedUp (Function.update s i (2^k*a)) i := by
        simp [speedUp, pow_succ', mul_assoc]
      rw [he]
      exact ih.trans (gain h hw hw' (pos _ (by positivity)) i hp j)
  let k := (Int.log 2 b - Int.log 2 a).toNat
  have hk : roundSpeed (2^k*a) = roundSpeed b := by
    have pow (r : ℕ) : roundSpeed (2^r*a) = 2^r * roundSpeed a := by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', mul_assoc, rnd_double (by positivity), ih, mul_assoc]
    have diff := Int.log_mono_right (b := 2) ha hab
    rw [pow, ← zpow_natCast, roundSpeed, roundSpeed, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show (k : ℤ) + Int.log 2 a = Int.log 2 b by unfold k; omega]
  refine (many k).trans_eq (rounded_eq (pos _ (by positivity)) (pos _ (ha.trans_le hab)) ?_ _ _ _)
  intro r
  by_cases e : r = i <;> simp [e,hk]

private lemma marginal (f : Fin n → Fin m → ℝ) (hf : ∀ j, ∑ r, f j r = 1)
    (p : Fin n → ℝ) (i : Fin m) :
    (∑ ω : Fin n → Fin m, (∏ j, f j (ω j)) * load p ω i) = ∑ j, f j i * p j := by
  unfold load
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let g := fun (k : Fin n) (r : Fin m) => f k r * (if k = j then if r = i then p j else 0 else 1)
  have prod (ω : Fin n → Fin m) : (∏ k, f k (ω k)) * (if ω j = i then p j else 0) = ∏ k, g k (ω k) := by
    unfold g
    rw [prod_mul_distrib, Fintype.prod_ite_eq']
  simp_rw [prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Fin m) g, prod_eq_single_of_mem j (mem_univ j)]
  · simp [g, mul_ite]
  · intro k _ he; simp [g,he,hf]

private lemma load_formula (hw : ∀ x, 0 < x → 0 < w x) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) (i : Fin m) :
    expLoad (levelAlg w N) s p i =
      ∑ j : Fin n, levelFrac w N s (extendSeq (prefixOf p j)) j.val i * p j := by
  refine marginal (fun j r => levelFrac w N s (extendSeq (prefixOf p j)) j.val r) ?_ p i
  intro j
  have pos (k) : 0 < prefixOf p j k := hp _
  have he (r) := shares (N := N) hw hs pos (Fin.last j.val) r
  simp only [Fin.val_last] at he
  simp_rw [he]
  exact share_mass hw hm _ _

private lemma monotone (h : ∀ _ : 0 < m, Model w N C) (hw : ∀ x, 0 < x → 0 < w x)
    (hw' : ∀ x, 0 < x → w x ≤ w (2*x)) :
    MachineMonotone (levelAlg w N) ∧ JobMonotone (levelAlg w N) := by
  refine ⟨?_,job_side hw⟩
  intro n p hp s hs i a b ha hab
  have hm := Nat.zero_lt_of_lt i.isLt
  have pos (x : ℝ) (hx : 0 < x) (r) : 0 < Function.update s i x r := by
    by_cases e : r = i <;> simp [e,hx,hs]
  rw [load_formula hw hm (pos a ha) hp, load_formula hw hm (pos b (ha.trans_le hab)) hp]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hp j).le
  exact gain_any (h hm) hw hw' hs i (p := prefixOf p j) (fun k => hp _) (Fin.last j.val) ha hab

theorem solution (q : ℝ) (hq : 1 < q) {m : ℕ} :
    MachineMonotone (alg3 (m := m) q) ∧ JobMonotone (alg3 (m := m) q) := by
  exact monotone (C := qCap q) (fun hm => q_model hm q hq)
    (fun _ hx => Real.rpow_pos_of_pos hx _) (fun x hx =>
      Real.rpow_le_rpow hx.le (show x ≤ 2*x by linarith) (div_nonneg (by linarith) (by linarith)))
