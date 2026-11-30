-- Prove2me | Definitions.hex_07.hex_84.Def_SubsetSumPartialMatch_SubsetSum_PRELib_D
-- name    : SubsetSumPartialMatch_SubsetSum_PRELib_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:05:16.56888+00:00
-- url     : https://prove2.me/theorems/0784d308-3bb8-4cd7-9d7d-139d6c25f765
-- title:
--   PRE library D: the full preprocessing program, its correctness and its cost bound (Theorem 2.2)
-- statement:
--   Supporting library for the deterministic preprocessing step of Theorem 2.2 (pp. 10-11). It assembles the program: the final table lookup and output phase, the full body (prefix-sum list, exact threshold test, many-sums output or few-sums meet-in-the-middle), its specification, and the cost analysis. The main result `main_PRE` states that for rational $0<\xi\le 1/4$, $\varepsilon>0$ and $N_0$ there is a deterministic RAM program that either decides the instance exactly or certifies $n\ge N_0$ and more than $2^{(1-2\xi/3)n'/3}$ distinct prefix sums, within cost $2^{(1/2-\xi/9+\varepsilon)n}$ for large $n$ on instances of subexponential bit length.
-- source:
--   Subset Sum via Partial Match, proof of Theorem 2.2, pp. 10-11 (few-sums case: [AKKN16, Lemma 3.2])

import Mathlib
import Definitions.hex_ed.hex_d1.Def_SubsetSumPartialMatch_SubsetSum_PRELib_C

/-!
# PRE part H: lookup, output, and the whole body
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-! ## The few-sums branch, part 3: lookup and output -/

def lkInit : List Instr := [.const 40 0, .add 40 40 24, .const 41 0, .const 46 0]

def LKO : Block :=
  (Block.straight lkInit).seq (lookLoop.seq (Block.ite 46 SOL (Block.straight NOSOL)))

def OutF (n : ℕ) (zz : ℕ → ℤ) (τ : ℤ) (out : List ℤ) : Prop :=
  (out = [0] ∧ ∀ S ⊆ Finset.range (3 * (2 * ((n + 5) / 6))), ∑ j ∈ S, zz j ≠ τ) ∨
  (∃ S ⊆ Finset.range (3 * (2 * ((n + 5) / 6))), ∑ j ∈ S, zz j = τ ∧ out = solOut n S)

def OutP (P : List ℤ → Prop) (m : Mem) : Prop :=
  ∃ out, P out ∧ m 8 = out.length ∧ ∀ u < out.length, m (ad 10 u) = out.getD u 0

def Tlook (n t : ℕ) : ℕ := 4 + ((2 ^ (3 * (2 * ((n + 5) / 6)) - t) * (20 + 3) + 1) + (Tsol n + 1))

theorem lko_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q t : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) (ht : t ≤ 3 * (2 * ((n + 5) / 6))) {m : Mem}
    (h : S7 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X t m) :
    RQ W LKO m (OutP (OutF n zz τ)) (Tlook n t) := by
  obtain ⟨hBase, ⟨LL, hGL, hTL⟩, ⟨LR, hGR, h24, hLR⟩⟩ := h
  set mm := 2 * ((n + 5) / 6) with hmm
  set D := |τ| + ∑ j ∈ Finset.range n, |zz j| with hD
  have hnG := hB.n_le
  have hb1 := hB.b1
  have hD0 := hB.D0
  have hτ := abs_nonneg τ
  have hZD : ∑ j ∈ Finset.range n, |zz j| ≤ D := by rw [hD]; linarith
  have hlen : LR.length ≤ 2 ^ (3 * mm - t) := by rw [good_length hGR]; exact SS_card_le zz t (3 * mm)
  have hP3 : 2 ^ (3 * mm + 2) ≤ Γ := hB.pow_le (by omega)
  have hP3' : (2 : ℤ) ^ (3 * mm + 2) ≤ Γ := by exact_mod_cast hP3
  have hpow : (2 : ℤ) ^ (3 * mm + 2) = 4 * 2 ^ (3 * mm) := by rw [pow_add]; ring
  have htm : (2 : ℤ) ^ t ≤ 2 ^ (3 * mm) := pow_le_pow_right₀ (by norm_num) ht
  have ok1 : OKs W lkInit m := by
    simp (disch := omega) only [lkInit, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h24]
    have : LR.length ≤ Γ := hlen.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hP3)
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
      by simpa using wl_nat (v := LR.length) hΓ this⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      by norm_num, wl_nat (v := 0) hΓ (by omega)⟩
  refine RQ.seq (RQ.str ok1 (Q := fun m' => m' = mexecs lkInit m) rfl (by simp [lkInit])) ?_
  intro mL hmL
  have fL : Fr [40, 41, 46] [] m mL := hmL ▸ fr_regs _ _ _ (by simp [lkInit, regDst])
  have ev : mL 40 = LR.length ∧ mL 41 = 0 ∧ mL 46 = 0 := by
    rw [hmL]
    simp (disch := omega) only [lkInit, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h24]
    refine ⟨?_, ?_, ?_⟩ <;> first | trivial | ring
  have hA : ∀ a, 64 ≤ a → mL a = m a := fun a ha => fr_nil_reg fL (by simp; omega)
  have hBaseL := hBase.fr fL (by simp) (by simp)
  have hLRL : LRep 4 5 LR mL := hLR.congr fun k _ => ⟨hA _ (ad_ge _ _), hA _ (ad_ge _ _)⟩
  have hTLL : TRep 3 X (X + D) LL mL := hTL.congr fun k => hA _ (ad_ge _ _)
  have entR := good_entOK hGR
  have entL := good_entOK hGL
  have h16 : mL 16 = τ := hBaseL.2.2.1
  have h18 : mL 18 = (X : ℤ) + D := hBaseL.2.2.2.2.1
  have h9 : mL 9 = 1 := hBaseL.1
  have sBR : ∀ eR ∈ LR, (X : ℤ) ≤ τ - eR.1 + (X + D) ∧ 16 * (τ - eR.1 + (X + D)) + 100 ≤ Γ ∧
      |τ - eR.1| ≤ Γ ∧ 0 ≤ eR.2 := by
    intro eR heR
    have h1 := (entR eR heR).sum_le (abs_sum_le_Zb hzz0)
    have h2 := (entR eR heR).mask_nonneg
    rw [abs_le] at h1
    have a1 := neg_abs_le τ
    have a2 := le_abs_self τ
    refine ⟨by linarith, by linarith, ?_, h2⟩
    rw [abs_le]; constructor <;> linarith
  have sBL : ∀ eL ∈ LL, (X : ℤ) ≤ eL.1 + (X + D) ∧ 0 ≤ eL.2 := by
    intro eL heL
    have h1 := (entL eL heL).sum_le (abs_sum_le_Zb hzz0)
    rw [abs_le] at h1
    exact ⟨by linarith, (entL eL heL).mask_nonneg⟩
  have sBLR : ∀ eL ∈ LL, ∀ eR ∈ LR, eL.2 + 1 + eR.2 ≤ Γ := by
    intro eL heL eR heR
    have h1 := (entL eL heL).mask_lt
    have h2 := (entR eR heR).mask_lt
    linarith
  have slen : 16 * LR.length + 100 ≤ Γ := by
    have h1 : (16 * LR.length + 100 : ℕ) ≤ 16 * 2 ^ (3 * mm) + 100 := by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 3 * mm - t ≤ 3 * mm by omega); omega
    have h10 : 2 ^ (3 * mm + 10) ≤ Γ := hB.pow_le (by omega)
    have : 2 ^ (3 * mm + 10) = 1024 * 2 ^ (3 * mm) := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ (3 * mm) := Nat.one_le_two_pow
    omega
  have hlook := look_loop hW8 hΓ (X := X) (τ := τ) (Dp := (X : ℤ) + D) (LL := LL) (LR := LR) (mL := mL)
    hLRL hTLL h16 h18 h9 ev.1 ev.2.1 ev.2.2 sBR sBL sBLR slen
  refine RQ.seq (hlook.mono (fun _ h => h) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hlen) 1)) ?_
  intro mK ⟨⟨k41, kz, knz, kF⟩, _, k9⟩
  have k15 : mK 15 = n := by rw [fr_nil_reg kF (by simp [lookRegs]), hBaseL.2.1]
  refine RQ.ite (by norm_num) (fun hpos => ?_) (fun hneg => ?_)
  · obtain ⟨eL, heL, eR, heR, hsum, h46⟩ := knz (by omega)
    obtain ⟨SL, hSL, e1L, e2L⟩ := entL eL heL
    obtain ⟨SR, hSR, e1R, e2R⟩ := entR eR heR
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_left]; intro a ha hb
      have h1 := hSL ha; have h2 := hSR hb; simp only [Finset.mem_Ico] at h1 h2; omega
    set S := SL ∪ SR with hS
    have hshS : shS S 0 = eL.2 + eR.2 := by
      rw [shS_zero, hS, Finset.sum_union hdisj, e2L, e2R]
    have hSsub : S ⊆ Finset.range (3 * mm) := by
      intro a ha; rw [hS, Finset.mem_union] at ha
      rcases ha with ha | ha
      · have := hSL ha; simp at this ⊢; omega
      · have := hSR ha; simp at this ⊢; omega
    have hsumS : ∑ j ∈ S, zz j = τ := by rw [hS, Finset.sum_union hdisj, ← e1L, ← e1R, hsum]
    have hm1 := (entL eL heL).mask_lt
    have hm2 := (entR eR heR).mask_lt
    refine (sol_spec hW8 hΓ S (by omega) (by rw [hshS]; linarith) (by rw [h46, hshS]) k15 k9).mono
      (fun m' ⟨g8, gout⟩ => ⟨solOut n S, Or.inr ⟨S, hSsub, hsumS, rfl⟩, by simpa [solOut] using g8,
        fun u hu => gout u (by simpa [solOut] using hu)⟩) le_rfl
  · have h46 : mK 46 = 0 := by
      by_contra hne
      obtain ⟨eL, heL, eR, heR, _, h46⟩ := knz hne
      have := (entL eL heL).mask_nonneg; have := (entR eR heR).mask_nonneg
      omega
    have hno := kz h46
    obtain ⟨okN, e8, e0⟩ := nosol_spec hW8 hΓ (by omega) mK
    refine RQ.str okN ⟨[0], Or.inl ⟨rfl, fun S hS hsum => ?_⟩, by simpa using e8,
      fun u hu => by simp at hu; subst hu; simpa using e0⟩ (by simp [NOSOL, Tsol, outSeg, wr, solB]; omega)
    -- coverage
    have hL := hGL.2.2 (S.filter (· < t)) (fun a ha => by
      simp only [Finset.mem_filter] at ha; have := hS ha.1; simp at this ⊢; omega)
    have hR := hGR.2.2 (S.filter (fun a => ¬ a < t)) (fun a ha => by
      simp only [Finset.mem_filter] at ha; have := hS ha.1; simp at this ⊢; omega)
    obtain ⟨eR, heR, he⟩ := List.mem_map.1 hR
    obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem heR
    refine hno jx hjx hjx ?_
    rw [he, ← hsum, ← Finset.sum_filter_add_sum_filter_not S (· < t)]
    simpa using hL


/-! ## The whole body -/

def FEW : Block := FEW1.seq ((Block.straight rinit).seq ((extBlock 4 5 6).seq LKO))

def Body (c1 c2 N₀ : ℕ) : Block :=
  P1.seq ((extBlock 1 2 3).seq ((TEST c1 c2 N₀).seq (Block.ite 12 (Block.ite 10 MANY FEW) FEW)))

def Tfew (n : ℕ) (zz : ℕ → ℤ) : ℕ :=
  Tfew1 n zz + (rinit.length + (T7 n (tOf n zz) + Tlook n (tOf n zz)))

/-- The many-sums condition as computed by the program. -/
abbrev ManyC (n : ℕ) (zz : ℕ → ℤ) (c1 c2 : ℕ) : Prop :=
  2 ^ (c1 * (2 * ((n + 5) / 6))) < (SS zz 0 (2 * ((n + 5) / 6))).card ^ c2

def TB (n : ℕ) (zz : ℕ → ℤ) (Dn c1 c2 N₀ : ℕ) : ℕ :=
  T1 n + (T2 n + (T3 n c1 c2 + ((if N₀ ≤ n ∧ ManyC n zz c1 c2 then
    Tmany (2 * (SS zz 0 (2 * ((n + 5) / 6))).card * (Dn + 1)) else Tfew n zz) + 1 + 1)))

def OKb (n : ℕ) (zz : ℕ → ℤ) (τ : ℤ) (Dn c1 c2 N₀ : ℕ) (out : List ℤ) : Prop :=
  (¬ (N₀ ≤ n ∧ ManyC n zz c1 c2) ∧ OutF n zz τ out) ∨
  (N₀ ≤ n ∧ ManyC n zz c1 c2 ∧ out = manyOut (SS zz 0 (2 * ((n + 5) / 6))).card Dn (2 * ((n + 5) / 6)))

theorem tOf_le (n : ℕ) (zz : ℕ → ℤ) : 2 * ((n + 5) / 6) ≤ tOf n zz ∧ tOf n zz ≤ 3 * (2 * ((n + 5) / 6)) := by
  have hNle := card_SS_le_pow zz (2 * ((n + 5) / 6))
  have := log4_le (N := (SS zz 0 (2 * ((n + 5) / 6))).card) (mm := (n + 5) / 6) (by
    rw [show 2 * ((n + 5) / 6) = 2 * ((n + 5) / 6) from rfl]; exact hNle)
  unfold tOf hOf; omega

theorem few_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q c1 c2 N₀ : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) {m : Mem}
    (h : S3 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X c1 c2 N₀ m) :
    RQ W FEW m (OutP (OutF n zz τ)) (Tfew n zz) := by
  have ht := tOf_le n zz
  refine RQ.seq (few1_spec hW8 hΓ hzz0 hB h) fun m1 h1 => ?_
  refine RQ.seq (rinit_spec hW8 hΓ hB ht.2 h1) fun m2 h2 => ?_
  refine RQ.seq (ext3_spec hW8 hΓ hzz0 hB ht.2 h2) fun m3 h3 => ?_
  exact lko_spec hW8 hΓ hzz0 hB ht.2 h3

theorem body_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q c1 c2 N₀ : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) (hc1 : c1 ≤ 3 * q) (hc2 : c2 ≤ 3 * q)
    (hN0 : N₀ ≤ Γ) {m : Mem} (h0 : m (ad 0 0) = n) (h1 : m (ad 0 1) = τ)
    (hzz : ∀ i < n, m (ad 0 (i + 2)) = zz i)
    (hfresh : ∀ a, X + 63 ≤ a → m a = 0) (h1X : m 1 = X) (h9 : m 9 = 1) :
    RQ W (Body c1 c2 N₀) m
      (OutP (OKb n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|).toNat c1 c2 N₀))
      (TB n zz (|τ| + ∑ j ∈ Finset.range n, |zz j|).toNat c1 c2 N₀) := by
  set D := |τ| + ∑ j ∈ Finset.range n, |zz j| with hD
  have hb1 := hB.b1
  have hD0 := hB.D0
  have hτ0 := abs_nonneg τ
  have hZ0 : 0 ≤ ∑ j ∈ Finset.range n, |zz j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD0
  refine RQ.seq (p1_spec hW8 hΓ (by have := hB.n_le; omega) (by linarith) (by linarith) (by linarith)
    m h0 h1 hzz hfresh h1X h9) fun m1 hm1 => ?_
  refine RQ.seq (ext1_spec hW8 hΓ hzz0 hB hm1) fun m2 hm2 => ?_
  refine RQ.seq (test_spec hW8 hΓ hB hc1 hc2 hN0 hm2) fun m3 hm3 => ?_
  have h12 := hm3.2.2.2
  have h10 := hm3.2.2.1
  set N := (SS zz 0 (2 * ((n + 5) / 6))).card with hN
  have hNle : N ≤ 2 ^ (2 * ((n + 5) / 6)) := card_SS_le_pow zz _
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Finset.card_pos.2 ⟨0, Finset.mem_image.2 ⟨∅, by simp, by simp⟩⟩
  have hfew : ¬ (N₀ ≤ n ∧ ManyC n zz c1 c2) →
      RQ W FEW m3 (OutP (OKb n zz τ D.toNat c1 c2 N₀))
        ((if N₀ ≤ n ∧ ManyC n zz c1 c2 then Tmany (2 * N * (D.toNat + 1)) else Tfew n zz)) := by
    intro hc
    rw [if_neg hc]
    exact (few_spec hW8 hΓ hzz0 hB hm3).mono (fun m' ⟨out, ho, h8, hc'⟩ => ⟨out, Or.inl ⟨hc, ho⟩, h8, hc'⟩)
      le_rfl
  refine RQ.ite (by norm_num) (fun hp => ?_) (fun hn => (hfew (fun hc => by
    rw [h12] at hn; omega)).mono (fun _ h => h) (Nat.le_succ _))
  have hNn : N₀ ≤ n := by rw [h12] at hp; omega
  refine RQ.ite (by norm_num) (fun hp' => ?_) (fun hn' => hfew (fun hc => by
    rw [h10] at hn'; have := hc.2; unfold ManyC at this; rw [← hN] at this
    have : ((2 ^ (c1 * (2 * ((n + 5) / 6))) : ℕ) : ℤ) < ((N ^ c2 : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith))
  have hc : N₀ ≤ n ∧ ManyC n zz c1 c2 := by
    refine ⟨hNn, ?_⟩
    rw [h10] at hp'
    unfold ManyC; rw [← hN]
    have : ((2 ^ (c1 * (2 * ((n + 5) / 6))) : ℕ) : ℤ) < ((N ^ c2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  rw [if_pos hc]
  have hB' : Big Γ n q X ((D.toNat : ℕ) : ℤ) := by rw [hDn]; exact hB
  obtain ⟨hBase, -⟩ := hm3.1
  exact (many_spec hW8 hΓ hB' hN1 hNle hm3.2.1 (by rw [hDn]; exact hBase.2.2.2.1) hBase.2.2.2.2.2.1 hBase.1).mono
    (fun m' ⟨g8, gout⟩ => ⟨_, Or.inr ⟨hc.1, hc.2, rfl⟩, by rw [g8]; rfl, fun u hu => gout u (by simpa [manyOut] using hu)⟩)
    le_rfl


/-! ## No coin tosses -/

theorem noRand_Body (c1 c2 N₀ : ℕ) : (Body c1 c2 N₀).NoRand := by
  have st : ∀ l : List Instr, (∀ d, Instr.rand d ∉ l) → (Block.straight l).NoRand :=
    fun l hl => Block.noRand_straight hl
  have hP1 : P1.NoRand := by
    unfold P1 absTau
    exact (st _ (by simp [parseSeg, rd])).seq (noRand_abs.seq
      (((st _ (by simp)).ite (st _ (by simp))).seq (st _ (by simp [setupSeg, setup1, setup4, setup5, wr]))))
  have hT : (TEST c1 c2 N₀).NoRand := by
    unfold TEST
    exact (st _ (by simp [testA])).seq ((noRand_pow 2 3 4).seq ((st _ (by simp [testB])).seq
      ((noRand_pow 5 6 7).seq (st _ (by simp [testC])))))
  have hM : MANY.NoRand := by
    unfold MANY
    exact (st _ (by simp [manyA])).seq (noRand_log.seq (st _ (by simp [manyB, manyPre, outSeg, wr])))
  have hF : FEW.NoRand := by
    unfold FEW FEW1 LKO SOL
    exact ((st _ (by simp [few1Seg])).seq (noRand_h.seq ((st _ (by simp [few2Seg])).seq
      (noRand_extBlock 1 2 3)))).seq ((st _ (by simp [rinit, wrcSeg, rinitB, rinitC, wr])).seq
      ((noRand_extBlock 4 5 6).seq ((st _ (by simp [lkInit])).seq (noRand_lookLoop.seq
      (((st _ (by simp [solA])).seq (noRand_dec.seq (st _ (by simp [solB, outSeg, wr])))).ite
      (st _ (by simp [NOSOL, outSeg, wr])))))))
  unfold Body
  exact hP1.seq ((noRand_extBlock 1 2 3).seq (hT.seq ((hM.ite hF).ite hF)))

end SubsetSumPartialMatch.SubsetSum.PRE


/-!
# PRE part I: parameters, sizes, and the final theorem
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-! ## The many-sums test is exact -/

theorem padLen_div3 (n : ℕ) : padLen n / 3 = 2 * ((n + 5) / 6) := by unfold padLen; omega

theorem xi_eq {ξ : ℚ} (hξ : 0 < ξ) : (ξ : ℝ) = (ξ.num.toNat : ℝ) / (ξ.den : ℝ) := by
  have h1 : ((ξ.num.toNat : ℤ)) = ξ.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hξ.le)
  have h2 : (ξ : ℝ) = (ξ.num : ℝ) / (ξ.den : ℝ) := by
    rw [← Rat.cast_def]
  have h3 : ((ξ.num : ℤ) : ℝ) = ((ξ.num.toNat : ℕ) : ℝ) := by exact_mod_cast h1.symm
  rw [h2, h3]

theorem xi_le {ξ : ℚ} (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) : 4 * ξ.num.toNat ≤ ξ.den := by
  have hq : (0 : ℝ) < ξ.den := by exact_mod_cast ξ.den_pos
  have h := xi_eq hξ
  have h4 : (ξ : ℝ) ≤ 1 / 4 := by
    have : ((ξ : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hξ4
    push_cast at this; exact this
  rw [h, div_le_iff₀ hq] at h4
  have : (4 * ξ.num.toNat : ℝ) ≤ ξ.den := by linarith
  exact_mod_cast this

theorem manyC_iff {ξ : ℚ} (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) {n : ℕ} (z : Fin n → ℤ) :
    ManyC n (zext z) (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) ↔ ManySums (ξ : ℝ) z := by
  set p := ξ.num.toNat
  set q := ξ.den
  set mm := 2 * ((n + 5) / 6) with hmm
  set N := (SS (zext z) 0 mm).card with hN
  have hpq := xi_le hξ hξ4
  have hq : (0 : ℝ) < q := by exact_mod_cast ξ.den_pos
  have hq1 : 1 ≤ q := ξ.den_pos
  unfold ManySums ManyC
  rw [Nsum_padZ, padLen_div3, ← hmm, ← hN]
  have hexp : (1 - 2 * (ξ : ℝ) / 3) * (padLen n : ℝ) / 3 * (3 * q) = ((3 * q - 2 * p) * mm : ℕ) := by
    rw [xi_eq hξ]
    have : (padLen n : ℝ) = 3 * mm := by rw [hmm]; unfold padLen; push_cast; ring
    rw [this]; push_cast [show 2 * p ≤ 3 * q by omega]; field_simp; ring
  set x := (1 - 2 * (ξ : ℝ) / 3) * (padLen n : ℝ) / 3 with hx
  have key : ((2 : ℝ) ^ x) ^ (3 * q) = ((2 ^ ((3 * q - 2 * p) * mm) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e : x * ((3 * q : ℕ) : ℝ) = (((3 * q - 2 * p) * mm : ℕ) : ℝ) := by
      rw [← hexp]; push_cast; ring
    rw [e, Real.rpow_natCast]; norm_cast
  have hq0 : 3 * q ≠ 0 := by omega
  constructor
  · intro h
    have h' : ((2 ^ ((3 * q - 2 * p) * mm) : ℕ) : ℝ) < ((N ^ (3 * q) : ℕ) : ℝ) := by exact_mod_cast h
    rw [← key] at h'; push_cast at h'
    exact lt_of_pow_lt_pow_left₀ (3 * q) (by positivity) h'
  · intro h
    have h' := pow_lt_pow_left₀ h (by positivity) hq0
    rw [key] at h'
    exact_mod_cast h'

/-! ## Exponents -/

theorem few_hh {n : ℕ} {zz : ℕ → ℤ} {c1 q : ℕ} (h : ¬ ManyC n zz c1 (3 * q)) :
    6 * q * hOf n zz ≤ c1 * (2 * ((n + 5) / 6)) := by
  set N := (SS zz 0 (2 * ((n + 5) / 6))).card with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Finset.card_pos.2 ⟨0, Finset.mem_image.2 ⟨∅, by simp, by simp⟩⟩
  have h4 : 4 ^ hOf n zz ≤ N := Nat.pow_log_le_self 4 (by omega)
  unfold ManyC at h; rw [← hN] at h; push_neg at h
  have : 2 ^ (6 * q * hOf n zz) ≤ 2 ^ (c1 * (2 * ((n + 5) / 6))) := by
    calc 2 ^ (6 * q * hOf n zz) = (4 ^ hOf n zz) ^ (3 * q) := by
          rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
      _ ≤ N ^ (3 * q) := Nat.pow_le_pow_left h4 _
      _ ≤ _ := h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

theorem exp_many {ξ : ℚ} (hξ4 : ξ ≤ 1 / 4) (n : ℕ) :
    ((2 * ((n + 5) / 6) : ℕ) : ℝ) ≤ (1 / 2 - (ξ : ℝ) / 9) * (n + 5) := by
  have h4 : (ξ : ℝ) ≤ 1 / 4 := by
    have : ((ξ : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hξ4
    push_cast at this; exact this
  have h1 : ((2 * ((n + 5) / 6) : ℕ) : ℝ) * 3 ≤ n + 5 := by
    have : 2 * ((n + 5) / 6) * 3 ≤ n + 5 := by omega
    exact_mod_cast this
  nlinarith

theorem exp_few {ξ : ℚ} (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) {n : ℕ} {zz : ℕ → ℤ}
    (h : ¬ ManyC n zz (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den)) :
    ((2 * ((n + 5) / 6) + hOf n zz : ℕ) : ℝ) ≤ (1 / 2 - (ξ : ℝ) / 9) * (n + 5) := by
  set p := ξ.num.toNat
  set q := ξ.den
  set mm := 2 * ((n + 5) / 6) with hmm
  have hpq := xi_le hξ hξ4
  have hq : (0 : ℝ) < q := by exact_mod_cast ξ.den_pos
  have hh := few_hh h
  have hhR : (6 * q * hOf n zz : ℝ) ≤ (3 * q - 2 * p) * mm := by
    have : ((6 * q * hOf n zz : ℕ) : ℝ) ≤ (((3 * q - 2 * p) * mm : ℕ) : ℝ) := by exact_mod_cast hh
    push_cast [show 2 * p ≤ 3 * q by omega] at this; exact this
  have h1 : (mm : ℝ) * 3 ≤ n + 5 := by
    have : mm * 3 ≤ n + 5 := by omega
    exact_mod_cast this
  have h4 : (ξ : ℝ) ≤ 1 / 4 := by
    have : ((ξ : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hξ4
    push_cast at this; exact this
  rw [xi_eq hξ] at h4 ⊢
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have key : ((mm + hOf n zz : ℕ) : ℝ) ≤ (1 / 2 - (p : ℝ) / q / 9) * (3 * mm) := by
    rw [show (1 / 2 - (p : ℝ) / q / 9) * (3 * mm) = (9 * q - 2 * p) * mm / (6 * q) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    push_cast; nlinarith
  have hc : 0 ≤ 1 / 2 - (p : ℝ) / q / 9 := by
    rw [div_le_iff₀ hq] at h4
    have : (p : ℝ) / q ≤ 1 / 4 := by rw [div_le_iff₀ hq]; linarith
    linarith
  calc _ ≤ _ := key
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left (by linarith) hc

/-! ## Sizes -/

theorem wordLen_two_pow (G : ℕ) : wordLen ((2 ^ G : ℕ) : ℤ) = G + 2 := by
  unfold wordLen; rw [Int.natAbs_natCast, Nat.size_pow]

theorem natAbs_succ_le (w : ℤ) : w.natAbs + 1 ≤ 2 ^ wordLen w := by
  unfold wordLen
  have := Nat.lt_size_self w.natAbs
  rw [pow_succ]; omega

theorem sum_natAbs_le : ∀ ws : List ℤ, (ws.map Int.natAbs).sum + 1 ≤ 2 ^ wordsLen ws
  | [] => by simp [wordsLen]
  | w :: ws => by
    have h1 := natAbs_succ_le w
    have h2 := sum_natAbs_le ws
    simp only [List.map_cons, List.sum_cons]
    have : wordsLen (w :: ws) = wordLen w + wordsLen ws := by simp [wordsLen]
    rw [this, pow_add]
    calc w.natAbs + (ws.map Int.natAbs).sum + 1 ≤ (w.natAbs + 1) * ((ws.map Int.natAbs).sum + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      _ ≤ _ := Nat.mul_le_mul h1 h2

theorem mem_natAbs_le {ws : List ℤ} {w : ℤ} (h : w ∈ ws) : w.natAbs + 1 ≤ 2 ^ wordsLen ws := by
  refine le_trans ?_ (sum_natAbs_le ws)
  have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := Int.natAbs) h)
  omega

theorem D_le_bits {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    |τ| + ∑ j ∈ Finset.range n, |zext z j| + 1 ≤ (2 : ℤ) ^ instanceBits z τ := by
  have h := sum_natAbs_le (instanceWords z τ)
  have e1 : ∑ j ∈ Finset.range n, |zext z j| = ∑ i : Fin n, |z i| := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => |zext z j|)]; simp [zext]
  have e2 : ((instanceWords z τ).map Int.natAbs).sum = n + τ.natAbs + ∑ i : Fin n, (z i).natAbs := by
    simp [instanceWords, List.sum_ofFn]; ring
  rw [e2] at h
  have h' : ((n + τ.natAbs + ∑ i : Fin n, (z i).natAbs + 1 : ℕ) : ℤ) ≤ ((2 ^ instanceBits z τ : ℕ) : ℤ) := by
    exact_mod_cast h
  push_cast at h'
  rw [e1]
  have : ∀ i : Fin n, ((z i).natAbs : ℤ) = |z i| := fun i => Int.natCast_natAbs _
  try simp only [this, Int.natCast_natAbs] at h'
  have hn : (0 : ℤ) ≤ n := by positivity
  linarith

theorem len_pow_le (L : ℕ) : L ^ 8 ≤ 2 ^ (8 * L) := by
  rw [pow_mul']; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 8

def Gof (q N₀ n Bits : ℕ) : ℕ :=
  3 * q * (2 * ((n + 5) / 6)) + 3 * (2 * ((n + 5) / 6)) + 8 * (n + 2) + Bits + N₀ + 3 * q + 40

theorem big_of (q N₀ : ℕ) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    Big (2 ^ Gof q N₀ n (instanceBits z τ)) n q ((n + 2) ^ 8) (|τ| + ∑ j ∈ Finset.range n, |zext z j|) ∧
    N₀ ≤ 2 ^ Gof q N₀ n (instanceBits z τ) ∧
    (∀ w ∈ instanceWords z τ, w.natAbs ≤ 2 ^ Gof q N₀ n (instanceBits z τ)) ∧
    (n + 2) ^ 8 + 2 * (n + 2) + 64 ≤ 2 ^ Gof q N₀ n (instanceBits z τ) ∧
    64 * (n + 4) + 4096 ≤ 2 ^ Gof q N₀ n (instanceBits z τ) := by
  set Bits := instanceBits z τ
  set G := Gof q N₀ n Bits with hG
  set mm := 2 * ((n + 5) / 6) with hmm
  set D := |τ| + ∑ j ∈ Finset.range n, |zext z j| with hD
  have hD1 := D_le_bits z τ
  have hD0 : 0 ≤ D := by positivity
  set A := 2 ^ (8 * (n + 2)) with hA
  set Bp := 2 ^ Bits with hBp
  have hA1 : 1 ≤ A := Nat.one_le_two_pow
  have hBp1 : 1 ≤ Bp := Nat.one_le_two_pow
  have hX : (n + 2) ^ 8 ≤ A := len_pow_le _
  have hnA : n + 4 ≤ A := by
    have := Nat.lt_two_pow_self (n := n + 4)
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show n + 4 ≤ 8 * (n + 2) by omega)
    omega
  have hABG : A * Bp * 4096 ≤ 2 ^ G := by
    rw [hA, hBp, ← pow_add, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [hG, Gof]; omega)
  have hAB1 : A ≤ A * Bp := Nat.le_mul_of_pos_right _ hBp1
  have hAB2 : Bp ≤ A * Bp := Nat.le_mul_of_pos_left _ hA1
  have hGle : ∀ k, k ≤ G → k ≤ 2 ^ G := fun k hk => hk.trans (Nat.lt_two_pow_self).le
  have hDn : D + 1 ≤ (Bp : ℤ) := by rw [hBp]; push_cast; exact hD1
  refine ⟨⟨hD0, ?_, ?_, ?_, ?_⟩, hGle _ (by rw [hG, Gof]; omega), ?_, by omega, by omega⟩
  · have hXz : (((n + 2) ^ 8 : ℕ) : ℤ) ≤ A := by exact_mod_cast hX
    have hnz : ((n : ℕ) : ℤ) + 4 ≤ A := by exact_mod_cast hnA
    have h1 : ((A * Bp * 4096 : ℕ) : ℤ) ≤ ((2 ^ G : ℕ) : ℤ) := by exact_mod_cast hABG
    have h2 : ((A : ℕ) : ℤ) ≤ ((A * Bp : ℕ) : ℤ) := by exact_mod_cast hAB1
    have h3 : ((Bp : ℕ) : ℤ) ≤ ((A * Bp : ℕ) : ℤ) := by exact_mod_cast hAB2
    push_cast at h1 h2 h3 hXz ⊢
    nlinarith
  · exact Nat.pow_le_pow_right (by norm_num) (by rw [hG, Gof]; omega)
  · have h1 : ((2 : ℤ) ^ (mm + 2)) * Bp ≤ 2 ^ G := by
      rw [hBp]; push_cast; rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by rw [hG, Gof]; omega)
    have h0 : (0 : ℤ) ≤ 2 ^ (mm + 2) := by positivity
    push_cast
    nlinarith
  · exact hGle _ (by rw [hG, Gof]; omega)
  · intro w hw
    have hw' := mem_natAbs_le hw
    have e : wordsLen (instanceWords z τ) = Bits := rfl
    rw [e, ← hBp] at hw'
    have : Bp * 1 ≤ A * Bp * 4096 := by nlinarith
    omega

/-! ## One run of the program -/

theorem zext_zero {n : ℕ} (z : Fin n → ℤ) : ∀ j, n ≤ j → zext z j = 0 := fun j hj => by
  unfold zext; rw [dif_neg (by omega)]

theorem OKb_len {n : ℕ} {zz : ℕ → ℤ} {τ : ℤ} {Dn c1 c2 N₀ : ℕ} {out : List ℤ}
    (h : OKb n zz τ Dn c1 c2 N₀ out) : out.length ≤ n + 4 := by
  rcases h with ⟨_, ⟨rfl, _⟩ | ⟨S, _, _, rfl⟩⟩ | ⟨_, _, rfl⟩
  · simp
  · simp [solOut]
  · simp [manyOut]

def Cost (q c1 c2 N₀ : ℕ) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) : ℕ :=
  (200 + (((n + 2) * (11 + 3) + 1) + (TB n (zext z) (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat
    c1 c2 N₀ + epiCost (n + 4)))) * κ (Gof q N₀ n (instanceBits z τ) + 2)

theorem run_spec (q c1 c2 N₀ : ℕ) (hc1 : c1 ≤ 3 * q) (hc2 : c2 ≤ 3 * q) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ) :
    (∃ out, OKb n (zext z) τ (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat c1 c2 N₀ out ∧
      Outputs (harness (Body c1 c2 N₀)).toProgram blankTape (instanceWords z τ) out) ∧
    CostWithin (harness (Body c1 c2 N₀)).toProgram blankTape (instanceWords z τ)
      (Cost q c1 c2 N₀ z τ : ℕ) := by
  obtain ⟨hB, hN0, hinp, hbig, hbigO⟩ := big_of q N₀ z τ
  set G := Gof q N₀ n (instanceBits z τ)
  have hlen : (instanceWords z τ).length = n + 2 := by simp [instanceWords]
  have hW : wordLen ((2 ^ G : ℕ) : ℤ) ≤ G + 2 := (wordLen_two_pow G).le
  have hG8 : 8 ≤ G + 2 := by show 8 ≤ Gof q N₀ n (instanceBits z τ) + 2; unfold Gof; omega
  have := harness_spec2 (W := G + 2) (Γ := 2 ^ G) hG8 hW (Body c1 c2 N₀)
    (TB n (zext z) (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat c1 c2 N₀) (instanceWords z τ)
    (OKb n (zext z) τ (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat c1 c2 N₀) (n + 4)
    (fun out h => OKb_len h) (by rw [hlen]; omega) (by rw [hlen]; simp [instanceWords]) hinp
    (by rw [hlen]; exact hbig) hbigO ?_
  · rw [hlen] at this; exact this
  intro m₀ hm hfr h1 h9
  rw [hlen] at hm hfr h1
  refine body_spec hG8 hW (zext_zero z) hB hc1 hc2 hN0 ?_ ?_ ?_ hfr h1 h9
  · rw [hm 0 (by omega)]; simp [instanceWords]
  · rw [hm 1 (by omega)]; simp [instanceWords]
  · intro i hi
    rw [hm (i + 2) (by omega)]
    simp [instanceWords, zext, hi]

/-! ## Reading the output -/

theorem sum_S_eq {n : ℕ} (z : Fin n → ℤ) (S : Finset ℕ) :
    ∑ j ∈ S, zext z j = ∑ i : Fin n, (if i.val ∈ S then z i else 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not S (· < n)]
  rw [Finset.sum_eq_zero (s := S.filter (fun j => ¬ j < n)) (fun j hj => by
    simp only [Finset.mem_filter] at hj; exact zext_zero z j (by omega)), add_zero]
  rw [← Finset.sum_filter]
  have hmap : (Finset.univ.filter (fun i : Fin n => i.val ∈ S)).map ⟨Fin.val, Fin.val_injective⟩ =
      S.filter (· < n) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
    · rintro ⟨hj, hjn⟩; exact ⟨⟨j, hjn⟩, hj, rfl⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zext]

theorem solOut_eq {n : ℕ} (S : Finset ℕ) :
    solOut n S = solutionWords (fun i : Fin n => decide (i.val ∈ S)) := by
  unfold solOut solutionWords
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem okb_cases {ξ : ℚ} (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (N₀ : ℕ) {n : ℕ} (z : Fin n → ℤ) (τ : ℤ)
    {out : List ℤ}
    (h : OKb n (zext z) τ (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat
      (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) N₀ out) :
    (out = noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨ (∃ c, IsSolution z τ c ∧ out = solutionWords c) ∨
      (out = contWords z τ ∧ N₀ ≤ n ∧ ManySums (ξ : ℝ) z) := by
  have hn3 : n ≤ 3 * (2 * ((n + 5) / 6)) := by omega
  rcases h with ⟨_, ⟨rfl, hno⟩ | ⟨S, hS, hsum, rfl⟩⟩ | ⟨hN, hM, rfl⟩
  · refine Or.inl ⟨rfl, fun c hc => ?_⟩
    set S := (Finset.univ.filter (fun i : Fin n => c i = true)).map ⟨Fin.val, Fin.val_injective⟩
    have hSsub : S ⊆ Finset.range (3 * (2 * ((n + 5) / 6))) := by
      intro j hj
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at hj
      obtain ⟨i, _, rfl⟩ := hj
      simp; omega
    refine hno S hSsub ?_
    rw [sum_S_eq]
    unfold IsSolution at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : i.val ∈ S ↔ c i = true := by
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨i', hi', he⟩; rw [Fin.ext he] at hi'; exact hi'
      · intro hi; exact ⟨i, hi, rfl⟩
    by_cases hci : c i = true
    · rw [if_pos (this.2 hci), if_pos hci]
    · rw [if_neg (fun h => hci (this.1 h)), if_neg hci]
  · refine Or.inr (Or.inl ⟨fun i : Fin n => decide (i.val ∈ S), ?_, solOut_eq S⟩)
    unfold IsSolution
    rw [← hsum, sum_S_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ S <;> simp [hi]
  · refine Or.inr (Or.inr ⟨?_, hN, (manyC_iff hξ hξ4 z).1 hM⟩)
    unfold manyOut contWords hashBits
    have hD : (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat = τ.natAbs + ∑ i, (padZ z i).natAbs := by
      rw [sum_padZ_natAbs]
      have e1 : ∑ j ∈ Finset.range n, |zext z j| = ∑ i : Fin n, |z i| := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => |zext z j|)]; simp [zext]
      rw [e1]
      have : (|τ| + ∑ i : Fin n, |z i|) = ((τ.natAbs + ∑ i, (z i).natAbs : ℕ) : ℤ) := by
        push_cast; simp [Int.natCast_natAbs]
      rw [this, Int.toNat_natCast]
    rw [hD, Nsum_padZ, padLen_div3]
    have h1 : padLen n / 6 + 1 = 2 * ((n + 5) / 6) / 2 + 1 := by unfold padLen; omega
    have h2 : padLen n ^ 2 = 9 * (2 * ((n + 5) / 6)) ^ 2 := by unfold padLen; ring_nf
    rw [h1, h2]

/-! ## The instruction budget -/

theorem hOf_le (n : ℕ) (zz : ℕ → ℤ) : hOf n zz ≤ 2 * ((n + 5) / 6) := by
  have hNle := card_SS_le_pow zz (2 * ((n + 5) / 6))
  have := log4_le (N := (SS zz 0 (2 * ((n + 5) / 6))).card) (mm := (n + 5) / 6) hNle
  unfold hOf; omega

theorem TB_le {q c1 c2 N₀ n G Dn : ℕ} {zz : ℕ → ℤ} (hc1 : c1 ≤ 3 * q) (hc2 : c2 ≤ 3 * q)
    (hG : 3 * q * (2 * ((n + 5) / 6)) + 3 * q ≤ G)
    (hlog : Nat.log 2 (2 * (SS zz 0 (2 * ((n + 5) / 6))).card * (Dn + 1)) ≤ G) (hn : N₀ ≤ n) :
    TB n zz Dn c1 c2 N₀ ≤ 2000 * ((n + G + 10) * 2 ^ (if ManyC n zz c1 c2 then 2 * ((n + 5) / 6)
      else 2 * ((n + 5) / 6) + hOf n zz)) := by
  have hh := hOf_le n zz
  have hT1 : T1 n = 15 * n + 52 := by simp [T1, parseSeg, setupSeg, setup1, setup4, setup5, rd, wr]; ring
  have h3 : 3 * (2 * ((n + 5) / 6)) - tOf n zz = 2 * ((n + 5) / 6) + hOf n zz := by unfold tOf; omega
  have hc1m : c1 * (2 * ((n + 5) / 6)) ≤ G :=
    le_trans (Nat.mul_le_mul_right _ hc1) (by omega)
  unfold TB
  rw [hT1]
  unfold T2 T3
  have hmA : 2 * ((n + 5) / 6) ≤ n + G + 10 := by omega
  set A := n + G + 10 with hA
  by_cases hM : ManyC n zz c1 c2
  · have hc : N₀ ≤ n ∧ ManyC n zz c1 c2 := ⟨hn, hM⟩
    rw [if_pos hc, if_pos hM]
    unfold Tmany
    have hm : manyB.length = 33 := by decide
    rw [hm]
    generalize 2 * ((n + 5) / 6) = mm at *
    have p1 : mm * 2 ^ mm ≤ A * 2 ^ mm := Nat.mul_le_mul_right _ hmA
    have p2 : A ≤ A * 2 ^ mm := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    have p3 : 2 ^ mm ≤ A * 2 ^ mm := Nat.le_mul_of_pos_left _ (by omega)
    generalize A * 2 ^ mm = P at *
    generalize Nat.log 2 (2 * (SS zz 0 mm).card * (Dn + 1)) = lg at *
    ring_nf; ring_nf at p1 hc1m
    omega
  · have hc : ¬ (N₀ ≤ n ∧ ManyC n zz c1 c2) := fun h => hM h.2
    rw [if_neg hc, if_neg hM]
    unfold Tfew Tfew1 T7 Tlook Tsol
    rw [h3]
    have hm : rinit.length = 23 := by decide
    have hs : solB.length = 9 := by decide
    rw [hm, hs]
    generalize hOf n zz = hh' at *
    generalize 2 * ((n + 5) / 6) = mm at *
    have hY : 2 ^ mm ≤ 2 ^ (mm + hh') := Nat.pow_le_pow_right (by norm_num) (by omega)
    have p1 : mm * 2 ^ mm ≤ A * 2 ^ (mm + hh') := Nat.mul_le_mul hmA hY
    have p2 : A ≤ A * 2 ^ (mm + hh') := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    have p3 : 2 ^ (mm + hh') ≤ A * 2 ^ (mm + hh') := Nat.le_mul_of_pos_left _ (by omega)
    have p4 : (mm - hh') * 2 ^ (mm + hh') ≤ A * 2 ^ (mm + hh') := Nat.mul_le_mul_right _ (by omega)
    have p5 : (mm + hh') * 2 ^ (mm + hh') ≤ 2 * (A * 2 ^ (mm + hh')) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have p6 : 2 ^ mm ≤ A * 2 ^ (mm + hh') := hY.trans p3
    generalize 2 ^ (mm + hh') = Y at *
    generalize A * Y = P at *
    ring_nf; ring_nf at p1 p4 p5 hc1m
    omega

/-! ## Subexponential factors -/

/-- `f` grows slower than every exponential. -/
def SubE (f : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (2 : ℝ) ^ (δ * n)

theorem SubE.mono {f g : ℕ → ℝ} (hg : SubE g) (h : ∀ n, f n ≤ g n) : SubE f := by
  intro δ hδ
  obtain ⟨N, hN⟩ := hg δ hδ
  exact ⟨N, fun n hn => (h n).trans (hN n hn)⟩

theorem SubE.mul {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) : SubE (fun n => f n * g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e]
  exact mul_le_mul (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn)) (hg0 n)
    (by positivity)

theorem SubE.add {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) : SubE (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ : ∃ N3 : ℕ, 2 / δ ≤ N3 := exists_nat_ge _
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn3 : (2 / δ : ℝ) ≤ n := h3.trans (by exact_mod_cast le_of_max_le_right hn)
  have hδn : 1 ≤ δ / 2 * n := by
    rw [div_le_iff₀ hδ] at hn3; nlinarith
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2le : (2 : ℝ) ≤ 2 ^ (δ / 2 * n) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ (δ / 2 * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδn
  have := h1 n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have := h2 n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  rw [e]; nlinarith

theorem SubE.const (K : ℝ) : SubE (fun _ => K) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨N, fun n hn => ?_⟩
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← this]; exact hN n hn

theorem SubE.linear : SubE (fun n => (n : ℝ)) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hpos : (0 : ℝ) < (2 ^ δ) ^ n := by positivity
  rw [pow_one, div_lt_one hpos] at h
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  linarith

theorem SubE.env {B : ℕ → ℕ} (hB : IsSubexpEnvelope B) : SubE (fun n => (B n : ℝ)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hB.2.eventually (Iio_mem_nhds hδ))
  refine ⟨N + 1, fun n hn => ?_⟩
  have h := hN n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB1 : (1 : ℝ) ≤ B n := by exact_mod_cast hB.1 n
  have h' : Real.logb 2 (B n) / n < δ := h
  rw [div_lt_iff₀ hnpos] at h'
  have : (B n : ℝ) = 2 ^ (Real.logb 2 (B n)) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  show (B n : ℝ) ≤ _
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h'.le



/-! ## The final cost bound -/

theorem A_le (q N₀ n Bits : ℕ) :
    n + Gof q N₀ n Bits + 10 ≤ (18 * q + N₀ + 100) * (n + Bits + 1) := by
  have hmm5 : 2 * ((n + 5) / 6) ≤ n + 5 := by omega
  have h1 : q * (2 * ((n + 5) / 6)) ≤ q * (n + 5) := Nat.mul_le_mul_left _ hmm5
  unfold Gof
  generalize 2 * ((n + 5) / 6) = M at *
  have e2 : (18 * q + N₀ + 100) * (n + Bits + 1) = 18 * (q * n) + 18 * (q * Bits) + 18 * q +
    N₀ * n + N₀ * Bits + N₀ + 100 * n + 100 * Bits + 100 := by ring
  have e3 : 3 * q * M = 3 * (q * M) := by ring
  have e4 : q * (n + 5) = q * n + 5 * q := by ring
  rw [e2, e3]; rw [e4] at h1
  omega

theorem fin_arith {c a kb y Y : ℝ} (hc : c ≤ 3500 * (a ^ 3 * y)) (ha0 : 0 ≤ a) (hak : a ≤ kb)
    (hy0 : 0 ≤ y) (hy : y ≤ Y) (hk : 0 ≤ kb) : c ≤ 3500 * kb ^ 3 * Y := by
  have h3 : a ^ 3 ≤ kb ^ 3 := pow_le_pow_left₀ ha0 hak 3
  have : a ^ 3 * y ≤ kb ^ 3 * Y := mul_le_mul h3 hy hy0 (pow_nonneg hk 3)
  nlinarith

theorem cost_le {ξ : ℚ} (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (N₀ : ℕ) {n : ℕ} (hn : N₀ ≤ n)
    (z : Fin n → ℤ) (τ : ℤ) :
    ((Cost ξ.den (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) N₀ z τ : ℕ) : ℝ) ≤
      3500 * ((18 * ξ.den + N₀ + 100 : ℕ) * ((n : ℝ) + instanceBits z τ + 1)) ^ 3 *
        (8 * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9) * n)) := by
  set q := ξ.den
  set p := ξ.num.toNat
  set c1 := 3 * q - 2 * p
  set c2 := 3 * q
  set Bits := instanceBits z τ
  set G := Gof q N₀ n Bits with hGdef
  set mm := 2 * ((n + 5) / 6) with hmm
  set Dn := (|τ| + ∑ j ∈ Finset.range n, |zext z j|).toNat with hDn
  set N := (SS (zext z) 0 mm).card with hN
  obtain ⟨hB, -, -, -, -⟩ := big_of q N₀ z τ
  have hD0 := hB.D0
  have hDz : ((Dn : ℕ) : ℤ) = |τ| + ∑ j ∈ Finset.range n, |zext z j| := Int.toNat_of_nonneg hD0
  have hNle : N ≤ 2 ^ mm := card_SS_le_pow _ _
  have hV : 2 * N * (Dn + 1) ≤ 2 ^ G := by
    have b3 := hB.b3
    rw [← hDz] at b3
    have h1 : ((2 * N * (Dn + 1) : ℕ) : ℤ) ≤ ((2 ^ (mm + 2) * (Dn + 1) : ℕ) : ℤ) := by
      have : 2 * N * (Dn + 1) ≤ 2 ^ (mm + 2) * (Dn + 1) := Nat.mul_le_mul_right _ (by
        rw [pow_add]; omega)
      exact_mod_cast this
    have : ((2 * N * (Dn + 1) : ℕ) : ℤ) ≤ ((2 ^ G : ℕ) : ℤ) := by push_cast at h1 b3 ⊢; linarith
    exact_mod_cast this
  have hlog : Nat.log 2 (2 * N * (Dn + 1)) ≤ G :=
    (Nat.log_mono_right hV).trans (by rw [Nat.log_pow (by norm_num)])
  have hTB := TB_le (q := q) (c1 := c1) (c2 := c2) (zz := zext z) (by omega) le_rfl
    (by rw [hGdef, Gof]; omega) hlog hn
  set e := if ManyC n (zext z) c1 c2 then mm else mm + hOf n (zext z) with he
  set A := n + G + 10 with hA
  have hepi : epiCost (n + 4) ≤ 1200 + 11 * n := by unfold epiCost; omega
  have hκ : κ (G + 2) ≤ A ^ 2 := by unfold κ; exact Nat.pow_le_pow_left (by omega) 2
  have hY1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hAY : A ≤ A * 2 ^ e := Nat.le_mul_of_pos_right _ hY1
  have hCostN : Cost q c1 c2 N₀ z τ ≤ 3500 * (A ^ 3 * 2 ^ e) := by
    unfold Cost
    have h1 : 200 + ((n + 2) * (11 + 3) + 1 + (TB n (zext z) Dn c1 c2 N₀ + epiCost (n + 4))) ≤
        3500 * (A * 2 ^ e) := by omega
    calc _ ≤ (3500 * (A * 2 ^ e)) * A ^ 2 := Nat.mul_le_mul h1 hκ
      _ = _ := by ring
  have hAK : A ≤ (18 * q + N₀ + 100) * (n + Bits + 1) := A_le q N₀ n Bits
  -- reals
  have hYR : ((2 ^ e : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9) * n) := by
    have he' : (e : ℝ) ≤ (1 / 2 - (ξ : ℝ) / 9) * (n + 5) := by
      rw [he]; split_ifs with hM
      · exact exp_many hξ4 n
      · exact exp_few hξ hξ4 hM
    have hξR : (0 : ℝ) < ξ := by exact_mod_cast hξ
    push_cast
    rw [← Real.rpow_natCast]
    calc (2 : ℝ) ^ (e : ℝ) ≤ 2 ^ ((1 / 2 - (ξ : ℝ) / 9) * (n + 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) he'
      _ = 2 ^ ((1 / 2 - (ξ : ℝ) / 9) * n) * 2 ^ ((1 / 2 - (ξ : ℝ) / 9) * 5) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ 2 ^ ((1 / 2 - (ξ : ℝ) / 9) * n) * 8 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9) * 5) ≤ 2 ^ (3 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 8 := by norm_num
      _ = _ := by ring
  have hAR : (A : ℝ) ≤ ((18 * q + N₀ + 100 : ℕ) : ℝ) * ((n : ℝ) + Bits + 1) := by
    exact_mod_cast hAK
  have hcR : ((Cost q c1 c2 N₀ z τ : ℕ) : ℝ) ≤ 3500 * ((A : ℝ) ^ 3 * ((2 ^ e : ℕ) : ℝ)) := by
    exact_mod_cast hCostN
  have hk : (0 : ℝ) ≤ ((18 * q + N₀ + 100 : ℕ) : ℝ) * ((n : ℝ) + Bits + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (by
      have := Nat.cast_nonneg (α := ℝ) n; have := Nat.cast_nonneg (α := ℝ) Bits; linarith)
  exact fin_arith hcR (Nat.cast_nonneg _) hAR (Nat.cast_nonneg _) hYR hk

/-! ## The theorem -/

theorem main_PRE (ξ ε : ℚ) (hξ : 0 < ξ) (hξ4 : ξ ≤ 1 / 4) (hε : 0 < ε) (N₀ : ℕ) :
    ∃ P : Program, Deterministic P ∧
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ),
        (Outputs P blankTape (instanceWords z τ) noSolutionWords ∧ ∀ c, ¬ IsSolution z τ c) ∨
        (∃ c, IsSolution z τ c ∧ Outputs P blankTape (instanceWords z τ) (solutionWords c)) ∨
        (Outputs P blankTape (instanceWords z τ) (contWords z τ) ∧ N₀ ≤ n ∧
          ManySums (ξ : ℝ) z)) ∧
      ∀ B : ℕ → ℕ, IsSubexpEnvelope B → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n ≥ N, ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
          CostWithin P blankTape (instanceWords z τ)
            (C * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n)) := by
  refine ⟨(harness (Body (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) N₀)).toProgram,
    (harness_noRand (noRand_Body _ _ _)).toProgram, ?_, ?_⟩
  · intro n z τ
    obtain ⟨⟨out, hok, hout⟩, -⟩ := run_spec ξ.den (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) N₀
      (by omega) le_rfl z τ
    rcases okb_cases hξ hξ4 N₀ z τ hok with ⟨rfl, h⟩ | ⟨c, hc, rfl⟩ | ⟨rfl, h1, h2⟩
    · exact Or.inl ⟨hout, h⟩
    · exact Or.inr (Or.inl ⟨c, hc, hout⟩)
    · exact Or.inr (Or.inr ⟨hout, h1, h2⟩)
  · intro B hB
    have hg : SubE (fun n => (n : ℝ) + B n + 1) :=
      (SubE.linear.add (SubE.env hB)).add (SubE.const 1)
    have hg0 : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ) + B n + 1 := fun n => by positivity
    have hf : SubE (fun n => ((n : ℝ) + B n + 1) ^ 3) :=
      ((hg.mul hg hg0 hg0).mul hg (fun n => mul_nonneg (hg0 n) (hg0 n)) hg0).mono
        (fun n => le_of_eq (by ring))
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨N1, hN1⟩ := hf ε hεR
    set K : ℝ := ((18 * ξ.den + N₀ + 100 : ℕ) : ℝ) with hK
    have hK0 : 0 ≤ K := Nat.cast_nonneg _
    refine ⟨3500 * K ^ 3 * 8, max N1 N₀, by positivity, fun n hn z τ hbits => ?_⟩
    obtain ⟨-, t, ht1, ht2⟩ := run_spec ξ.den (3 * ξ.den - 2 * ξ.num.toNat) (3 * ξ.den) N₀
      (by omega) le_rfl z τ
    refine ⟨t, ht1, ht2.trans ?_⟩
    have hc := cost_le hξ hξ4 N₀ (le_of_max_le_right hn) z τ
    have hb : ((instanceBits z τ : ℕ) : ℝ) ≤ (B n : ℝ) := by exact_mod_cast hbits
    have hf' := hN1 n (le_of_max_le_left hn)
    set a := (1 / 2 - (ξ : ℝ) / 9) with ha
    have hpow : (2 : ℝ) ^ ((a + ε) * n) = 2 ^ (a * n) * 2 ^ ((ε : ℝ) * n) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    rw [hpow]
    refine hc.trans ?_
    have hx0 : (0 : ℝ) ≤ (n : ℝ) + instanceBits z τ + 1 := by positivity
    have h1 : (K * ((n : ℝ) + instanceBits z τ + 1)) ^ 3 ≤ K ^ 3 * ((n : ℝ) + B n + 1) ^ 3 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (by linarith) 3) (pow_nonneg hK0 3)
    have h2 : K ^ 3 * ((n : ℝ) + B n + 1) ^ 3 ≤ K ^ 3 * 2 ^ ((ε : ℝ) * n) :=
      mul_le_mul_of_nonneg_left hf' (pow_nonneg hK0 3)
    have hA : (0 : ℝ) ≤ 2 ^ (a * n) := by positivity
    calc 3500 * (K * ((n : ℝ) + instanceBits z τ + 1)) ^ 3 * (8 * 2 ^ (a * n))
        ≤ 3500 * (K ^ 3 * 2 ^ ((ε : ℝ) * n)) * (8 * 2 ^ (a * n)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 3500 * K ^ 3 * 8 * (2 ^ (a * n) * 2 ^ ((ε : ℝ) * n)) := by ring

end SubsetSumPartialMatch.SubsetSum.PRE


