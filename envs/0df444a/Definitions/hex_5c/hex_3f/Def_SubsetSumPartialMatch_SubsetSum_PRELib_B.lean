-- Prove2me | Definitions.hex_5c.hex_3f.Def_SubsetSumPartialMatch_SubsetSum_PRELib_B
-- name    : SubsetSumPartialMatch_SubsetSum_PRELib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:34:38.863679+00:00
-- url     : https://prove2.me/theorems/5c3fc0e0-3dc5-4c67-a555-a2f78ec406f0
-- title:
--   PRE library B: lookup, decoding and arithmetic loops; program harness (prologue/epilogue)
-- statement:
--   Supporting library for the deterministic preprocessing step of Theorem 2.2 (pp. 10-11). It contains RAM loops with cost-annotated specifications: the meet-in-the-middle lookup of $\tau-s$ in a direct-address table, the decoding of a witness mask into output bits, $\sum_i|z_i|$, powers, $\lfloor\log_2 V\rfloor$ and $\lfloor\log_4 N\rfloor$. It also contains the program harness: a prologue that copies the input into an array and leaves a large region of fresh memory, an epilogue that writes the output, and a specification `harness_spec2` for bodies whose output satisfies a given predicate.
-- source:
--   Subset Sum via Partial Match, proof of Theorem 2.2, pp. 10-11 (few-sums case: [AKKN16, Lemma 3.2])

import Definitions.hex_b4.hex_19.Def_SubsetSumPartialMatch_SubsetSum_PRELib_A


/-!
# PRE part E: the lookup loop of the meet in the middle
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

def lookSeg : List Instr :=
  rd 42 4 41 ++ rd 43 5 41 ++ [.sub 44 16 42, .add 44 44 18] ++ rd 45 3 44

def lookBody : Block :=
  (Block.straight lookSeg).seq
    ((Block.ite 45 (Block.straight [.add 46 45 43]) (Block.straight [])).seq
      (Block.straight [.add 41 41 9]))

def lookRegs : List ℕ := [40, 41, 42, 43, 44, 45, 46, 62, 63]

def LInv (τ : ℤ) (LL LR : List (ℤ × ℤ)) (mL : Mem) (k : ℕ) (m : Mem) : Prop :=
  m 41 = k ∧
  (m 46 = 0 → ∀ j (hj : j < LR.length), j < k → τ - LR[j].1 ∉ LL.map Prod.fst) ∧
  (m 46 ≠ 0 → ∃ eL ∈ LL, ∃ eR ∈ LR, eL.1 + eR.1 = τ ∧ m 46 = eL.2 + eR.2 + 1) ∧
  Fr lookRegs [] mL m

theorem lookSeg_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W)
    (m : Mem) (k : ℕ) (h41 : m 41 = k)
    {s M τ Dp : ℤ} (hs : m (ad 4 k) = s) (hM : m (ad 5 k) = M) (h16 : m 16 = τ)
    (h18 : m 18 = Dp) (hkey : 0 ≤ τ - s + Dp) (hb1 : 16 * k + 100 ≤ Γ)
    (hb2 : |τ - s| ≤ Γ) (hb4 : 16 * (τ - s + Dp) + 100 ≤ Γ) :
    OKs W lookSeg m ∧ mexecs lookSeg m 43 = M ∧
      mexecs lookSeg m 45 = m (ad 3 (τ - s + Dp).toNat) ∧
      Fr [42, 43, 44, 45, 62, 63] [] m (mexecs lookSeg m) := by
  have hk0 : (0 : ℤ) ≤ m 41 := by rw [h41]; positivity
  obtain ⟨e1, f1⟩ := rd_spec (v := 42) (j := 4) (i := 41) (by norm_num) (by norm_num) m hk0
  set m1 := mexecs (rd 42 4 41) m with hm1
  rw [h41, Int.toNat_natCast, hs] at e1
  have ok1 := OKs_rd (v := 42) (j := 4) (i := 41) (by norm_num) (by norm_num) (by norm_num) m hW8 hk0
    (by rw [h41, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  have r1 : ∀ a, a ≠ 42 → a ≠ 62 → a ≠ 63 → m1 a = m a := fun a h1 h2 h3 =>
    fr_nil_reg f1 (by simp [h1, h2, h3])
  have h41' : m1 41 = k := by rw [r1 41 (by norm_num) (by norm_num) (by norm_num), h41]
  have hk1 : (0 : ℤ) ≤ m1 41 := by rw [h41']; positivity
  obtain ⟨e2, f2⟩ := rd_spec (v := 43) (j := 5) (i := 41) (by norm_num) (by norm_num) m1 hk1
  set m2 := mexecs (rd 43 5 41) m1 with hm2
  rw [h41', Int.toNat_natCast, r1 _ (by have := ad_ge 5 k; omega) (by have := ad_ge 5 k; omega)
    (by have := ad_ge 5 k; omega), hM] at e2
  have ok2 := OKs_rd (v := 43) (j := 5) (i := 41) (by norm_num) (by norm_num) (by norm_num) m1 hW8 hk1
    (by rw [h41', Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))
  have r2 : ∀ a, a ≠ 43 → a ≠ 62 → a ≠ 63 → m2 a = m1 a := fun a h1 h2 h3 =>
    fr_nil_reg f2 (by simp [h1, h2, h3])
  have g42 : m2 42 = s := by rw [r2 42 (by norm_num) (by norm_num) (by norm_num), e1]
  have g16 : m2 16 = τ := by
    rw [r2 16 (by norm_num) (by norm_num) (by norm_num), r1 16 (by norm_num) (by norm_num) (by norm_num), h16]
  have g18 : m2 18 = Dp := by
    rw [r2 18 (by norm_num) (by norm_num) (by norm_num), r1 18 (by norm_num) (by norm_num) (by norm_num), h18]
  set m3 := mexecs [.sub 44 16 42, .add 44 44 18] m2 with hm3
  have hm3e : m3 = Function.update (Function.update m2 44 (τ - s)) 44 (τ - s + Dp) := by
    rw [hm3]; simp [mexec, Function.update_apply, g42, g16, g18]
  have ok3 : OKs W [.sub 44 16 42, .add 44 44 18] m2 := by
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
    simp only [g42, g16, g18]
    norm_num
    exact ⟨wl_of hΓ hb2, wl_of hΓ (by rw [abs_le]; constructor <;> linarith)⟩
  have g44 : m3 44 = τ - s + Dp := by rw [hm3e]; simp
  have hk3 : (0 : ℤ) ≤ m3 44 := by rw [g44]; exact hkey
  obtain ⟨e4, f4⟩ := rd_spec (v := 45) (j := 3) (i := 44) (by norm_num) (by norm_num) m3 hk3
  have ok4 := OKs_rd (v := 45) (j := 3) (i := 44) (by norm_num) (by norm_num) (by norm_num) m3 hW8 hk3
    (by rw [g44]; exact wl_nat hΓ (by unfold ad; omega))
  have hseg : lookSeg = rd 42 4 41 ++ (rd 43 5 41 ++
      ([.sub 44 16 42, .add 44 44 18] ++ rd 45 3 44)) := by
    simp [lookSeg, List.append_assoc]
  have hfin : mexecs lookSeg m = mexecs (rd 45 3 44) m3 := by
    rw [hseg, mexecs_append, mexecs_append, mexecs_append]
  have r3 : ∀ a, a ≠ 42 → a ≠ 43 → a ≠ 44 → a ≠ 62 → a ≠ 63 → m3 a = m a := by
    intro a h1 h2 h3 h4 h5
    rw [hm3e, Function.update_of_ne h3, Function.update_of_ne h3, r2 a h2 h4 h5, r1 a h1 h4 h5]
  have hadT := ad_ge 3 (τ - s + Dp).toNat
  rw [hfin]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hseg, OKs_append, OKs_append, OKs_append]
    exact ⟨ok1, ok2, ok3, ok4⟩
  · rw [fr_nil_reg f4 (by simp), hm3e]; simp [e2]
  · rw [e4, g44, r3 _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [fr_nil_reg f4 (by simp [ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2]),
      r3 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2]


theorem look_step {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {X : ℕ} {τ Dp : ℤ}
    {LL LR : List (ℤ × ℤ)} {mL : Mem} (hLR : LRep 4 5 LR mL) (hLL : TRep 3 X Dp LL mL)
    (hL16 : mL 16 = τ) (hL18 : mL 18 = Dp)
    (hBR : ∀ eR ∈ LR, (X : ℤ) ≤ τ - eR.1 + Dp ∧ 16 * (τ - eR.1 + Dp) + 100 ≤ Γ ∧
      |τ - eR.1| ≤ Γ ∧ 0 ≤ eR.2)
    (hBL : ∀ eL ∈ LL, (X : ℤ) ≤ eL.1 + Dp ∧ 0 ≤ eL.2)
    (hBLR : ∀ eL ∈ LL, ∀ eR ∈ LR, eL.2 + 1 + eR.2 ≤ Γ) (hlen : 16 * LR.length + 100 ≤ Γ)
    (k : ℕ) (hk : k < LR.length) (m : Mem) (hI : LInv τ LL LR mL k m) (h9 : m 9 = 1) :
    RQ W lookBody m (fun m' => LInv τ LL LR mL (k + 1) m' ∧ m' 40 = m 40 ∧ m' 9 = 1) 20 := by
  obtain ⟨h41, hz, hnz, hF⟩ := hI
  have hmA : ∀ a, 64 ≤ a → m a = mL a := fun a ha =>
    hF a (by simp only [lookRegs, List.mem_cons, List.not_mem_nil, or_false, not_or]; omega) (by simp)
  have hreg : ∀ r, r < 64 → r ∉ lookRegs → m r = mL r := fun r h1 h2 => hF.reg h1 h2
  have h16 : m 16 = τ := by rw [hreg 16 (by norm_num) (by simp [lookRegs]), hL16]
  have h18 : m 18 = Dp := by rw [hreg 18 (by norm_num) (by simp [lookRegs]), hL18]
  set x := LR[k] with hx
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hBR x (List.getElem_mem _)
  have hxs : m (ad 4 k) = x.1 := by rw [hmA _ (ad_ge _ _), (hLR k hk).1]
  have hxm : m (ad 5 k) = x.2 := by rw [hmA _ (ad_ge _ _), (hLR k hk).2]
  have hT : TRep 3 X Dp LL m := hLL.congr fun k => hmA _ (ad_ge _ _)
  obtain ⟨ok1, g43, g45, f1⟩ := lookSeg_spec hW8 hΓ m k h41 hxs hxm h16 h18
    (by have : (0 : ℤ) ≤ X := by positivity
        linarith) (by omega) hb3 hb2
  set m1 := mexecs lookSeg m with hm1
  have r1 : ∀ a, a ∉ [42, 43, 44, 45, 62, 63] → m1 a = m a := fun a ha => fr_nil_reg f1 ha
  refine RQ.mono (T := lookSeg.length + ((1 + 1) + 1)) ?_ (fun _ h => h) (by simp [lookSeg, rd])
  refine RQ.seq (Q₁ := fun m' => m' = m1) (RQ.str ok1 rfl le_rfl) fun m1' hm1' => ?_
  subst hm1'
  refine RQ.seq (Q₁ := fun m2 => m2 41 = k ∧
      (m2 46 = 0 → ∀ j (hj : j < LR.length), j < k + 1 → τ - LR[j].1 ∉ LL.map Prod.fst) ∧
      (m2 46 ≠ 0 → ∃ eL ∈ LL, ∃ eR ∈ LR, eL.1 + eR.1 = τ ∧ m2 46 = eL.2 + eR.2 + 1) ∧
      Fr lookRegs [] mL m2 ∧ m2 40 = m 40 ∧ m2 9 = 1) (RQ.ite (by norm_num) ?_ ?_) ?_
  · intro hpos
    have hpres : τ - x.1 ∈ LL.map Prod.fst :=
      tab_pos hT (fun e he => (hBL e he).1) (by linarith) (by rw [← g45]; exact hpos)
    obtain ⟨eL, heL, heL1⟩ := List.mem_map.1 hpres
    have hv : m1 45 = eL.2 + 1 := by
      rw [g45, ← tab_get hT heL, heL1]
    have hbnd := hBLR eL heL x (List.getElem_mem _)
    have he2 := (hBL eL heL).2
    refine RQ.str ?_ ?_ (by simp)
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      rw [hv, g43]
      exact ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> linarith)⟩
    · simp only [mexecs_cons, mexecs_nil, mexec, hv, g43]
      refine ⟨by rw [Function.update_of_ne (by norm_num), r1 41 (by simp), h41],
        fun h0 => by simp at h0; omega, fun _ => ⟨eL, heL, x, List.getElem_mem _, by linarith,
          by simp; ring⟩, ?_, by rw [Function.update_of_ne (by norm_num), r1 40 (by simp)],
        by rw [Function.update_of_ne (by norm_num), r1 9 (by simp), h9]⟩
      refine (hF.trans (f1.mono (fun a ha => by simp at ha; simp [lookRegs]; omega) (by simp))).trans
        (Fr.upd_reg (by simp [lookRegs]) _)
  · intro hneg
    have habs : τ - x.1 ∉ LL.map Prod.fst :=
      tab_neg hT (fun e he => (hBL e he).2) (by rw [← g45]; exact hneg)
    refine RQ.str (by simp) ?_ (by simp)
    simp only [mexecs_nil]
    refine ⟨by rw [r1 41 (by simp), h41], fun h0 j hj hjk => ?_, fun h0 => ?_, ?_,
      r1 40 (by simp), by rw [r1 9 (by simp), h9]⟩
    · rw [r1 46 (by simp)] at h0
      by_cases hjk' : j < k
      · exact hz h0 j hj hjk'
      · have : j = k := by omega
        subst this; exact habs
    · rw [r1 46 (by simp)] at h0 ⊢; exact hnz h0
    · exact hF.trans (f1.mono (fun a ha => by simp at ha; simp [lookRegs]; omega) (by simp))
  · rintro m2 ⟨g41, gz, gnz, gF, g40, g9⟩
    refine RQ.str ?_ ?_ (by simp)
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      rw [g41, g9]
      exact ⟨by norm_num, by norm_num, by norm_num, wl_nat (v := k + 1) hΓ (by omega) |>.trans' (by push_cast; rfl)⟩
    · simp only [mexecs_cons, mexecs_nil, mexec, g41, g9]
      refine ⟨⟨by simp, fun h0 => gz (by rwa [Function.update_of_ne (by norm_num)] at h0),
        fun h0 => by rw [Function.update_of_ne (by norm_num)] at h0 ⊢; exact gnz h0,
        gF.trans (Fr.upd_reg (by simp [lookRegs]) _)⟩, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num), g40]
      · rw [Function.update_of_ne (by norm_num), g9]

def lookLoop : Block := forLoop 40 9 lookBody

theorem look_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {X : ℕ} {τ Dp : ℤ}
    {LL LR : List (ℤ × ℤ)} {mL : Mem} (hLR : LRep 4 5 LR mL) (hLL : TRep 3 X Dp LL mL)
    (hL16 : mL 16 = τ) (hL18 : mL 18 = Dp) (hL9 : mL 9 = 1) (hL40 : mL 40 = LR.length)
    (hL41 : mL 41 = 0) (hL46 : mL 46 = 0)
    (hBR : ∀ eR ∈ LR, (X : ℤ) ≤ τ - eR.1 + Dp ∧ 16 * (τ - eR.1 + Dp) + 100 ≤ Γ ∧
      |τ - eR.1| ≤ Γ ∧ 0 ≤ eR.2)
    (hBL : ∀ eL ∈ LL, (X : ℤ) ≤ eL.1 + Dp ∧ 0 ≤ eL.2)
    (hBLR : ∀ eL ∈ LL, ∀ eR ∈ LR, eL.2 + 1 + eR.2 ≤ Γ) (hlen : 16 * LR.length + 100 ≤ Γ) :
    RQ W lookLoop mL (fun m => LInv τ LL LR mL LR.length m ∧ m 40 = 0 ∧ m 9 = 1)
      (LR.length * (20 + 3) + 1) := by
  refine RQ.for (T := 20) (by norm_num) (by norm_num) (by norm_num) LR.length
    (wl_nat hΓ (by omega)) (fun k m => LInv τ LL LR mL k m) ?_ ?_ ?_ hL40 hL9
  · intro k m v ⟨h41, hz, hnz, hF⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact h41,
      fun h0 => hz (by rwa [Function.update_of_ne (by norm_num)] at h0),
      fun h0 => by rw [Function.update_of_ne (by norm_num)] at h0 ⊢; exact hnz h0,
      hF.trans (Fr.upd_reg (by simp [lookRegs]) _)⟩
  · intro k hk m hI _ h9
    exact look_step hW8 hΓ hLR hLL hL16 hL18 hBR hBL hBLR hlen k hk m hI h9
  · exact ⟨hL41, fun _ j _ hj => absurd hj (by omega), fun h => absurd hL46 h, Fr.refl _ _ _⟩

theorem noRand_lookLoop : lookLoop.NoRand := by
  unfold lookLoop lookBody
  refine noRand_forLoop ((Block.noRand_straight ?_).seq (((Block.noRand_straight ?_).ite
    (Block.noRand_straight ?_)).seq (Block.noRand_straight ?_))) <;> simp [lookSeg, rd]


/-! ## Decoding a mask into output bits -/

def shS (S : Finset ℕ) (k : ℕ) : ℤ := ∑ j ∈ S, if k ≤ j then (2 : ℤ) ^ (j - k) else 0

theorem shS_succ (S : Finset ℕ) (k : ℕ) :
    shS S k = (if k ∈ S then 1 else 0) + 2 * shS S (k + 1) := by
  unfold shS
  rw [Finset.mul_sum, ← Finset.sum_ite_eq' S k (fun _ => (1 : ℤ)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : j = k
  · subst h1; simp
  · by_cases h2 : k + 1 ≤ j
    · rw [if_pos (by omega), if_neg h1, if_pos h2,
        show j - k = (j - (k + 1)) + 1 by omega, pow_succ]; ring
    · rw [if_neg (by omega), if_neg h1, if_neg h2]; ring

theorem shS_zero (S : Finset ℕ) : shS S 0 = ∑ j ∈ S, (2 : ℤ) ^ j := by
  unfold shS; simp

theorem shS_nonneg (S : Finset ℕ) (k : ℕ) : 0 ≤ shS S k := by
  unfold shS; refine Finset.sum_nonneg fun j _ => ?_; split_ifs <;> positivity

theorem shS_le (S : Finset ℕ) : ∀ k, shS S k ≤ shS S 0
  | 0 => le_rfl
  | k + 1 => by
    have := shS_succ S k; have := shS_le S k; have := shS_nonneg S (k + 1)
    split_ifs at * <;> linarith

def decBody : List Instr :=
  [.const 51 2, .mod 52 47 51, .div 47 47 51, .store 49 52, .const 51 16, .add 49 49 51]

def DInv (S : Finset ℕ) (mD : Mem) (k : ℕ) (m : Mem) : Prop :=
  m 47 = shS S k ∧ m 49 = ((ad 10 (k + 1) : ℕ) : ℤ) ∧
    (∀ j < k, m (ad 10 (j + 1)) = if j ∈ S then 1 else 0) ∧
    (∀ a, a ∉ [47, 48, 49, 51, 52] → (∀ j < k, a ≠ ad 10 (j + 1)) → m a = mD a)

theorem dec_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (S : Finset ℕ) (n : ℕ)
    (hZΓ : 16 * n + 200 ≤ Γ) (hSΓ : shS S 0 ≤ Γ) {mD : Mem}
    (h47 : mD 47 = shS S 0) (h49 : mD 49 = ((ad 10 1 : ℕ) : ℤ)) (h48 : mD 48 = n) (h9 : mD 9 = 1) :
    RQ W (forLoop 48 9 (Block.straight decBody)) mD (fun m => DInv S mD n m ∧ m 9 = 1)
      (n * (6 + 3) + 1) := by
  refine (RQ.for (T := 6) (by norm_num) (by norm_num) (by norm_num) n
    (wl_nat hΓ (by omega)) (fun k m => DInv S mD k m ∧ m 9 = 1) ?_ ?_ ?_ h48 h9).mono
    (fun m h => h.1) le_rfl
  · intro k m v ⟨⟨g47, g49, gb, gf⟩, g9⟩
    refine ⟨⟨by rw [Function.update_of_ne (by norm_num)]; exact g47,
      by rw [Function.update_of_ne (by norm_num)]; exact g49, fun j hj => ?_, fun a ha hb => ?_⟩,
      by rw [Function.update_of_ne (by norm_num)]; exact g9⟩
    · rw [Function.update_of_ne (by have := ad_ge 10 (j + 1); omega)]; exact gb j hj
    · have : a ≠ 48 := by simp at ha; omega
      rw [Function.update_of_ne this]; exact gf a ha hb
  · intro k hk m ⟨⟨g47, g49, gb, gf⟩, g9⟩ g48 _
    have hsk := shS_succ S k
    have hsn := shS_nonneg S (k + 1)
    have hsl := shS_le S k
    have e52 : shS S k % 2 = if k ∈ S then 1 else 0 := by split_ifs at hsk ⊢ <;> omega
    have e47 : shS S k / 2 = shS S (k + 1) := by split_ifs at hsk <;> omega
    set A := ad 10 (k + 1) with hAd
    have hA64 : 64 ≤ A := ad_ge _ _
    have hAΓ : A + 16 ≤ Γ := by rw [hAd]; unfold ad; omega
    have hA : (((A : ℕ) : ℤ)).natAbs = A := by omega
    set b : ℤ := if k ∈ S then 1 else 0 with hb
    have hb01 : 0 ≤ b ∧ b ≤ 1 := by rw [hb]; split_ifs <;> norm_num
    have hmex : mexecs decBody m = Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update m 51 2) 52 b) 47 (shS S (k + 1))) A b) 51 16) 49
        ((A : ℤ) + 16) := by
      simp (disch := omega) only [decBody, mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, g47, g49, g9, hA, e52, e47]
    refine RQ.str ?_ ?_ (by simp [decBody])
    · simp (disch := omega) only [decBody, OKs_cons, OKs_nil, IOK, mexec, and_true,
        Function.update_self, Function.update_of_ne, g47, g49, g9, hA, e52, e47]
      refine ⟨⟨by norm_num, wl_nat (v := 2) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
        ⟨by norm_num, wl_nat (v := 16) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩⟩
      exact wl_nat (v := A + 16) hΓ (by omega) |>.trans' (by push_cast; rfl)
    · rw [hmex]
      have g9' : Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update m 51 2) 52 b) 47 (shS S (k + 1))) A b) 51 16) 49
          ((A : ℤ) + 16) 9 = 1 := by
        rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by omega), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), g9]
      refine ⟨⟨⟨?_, ?_, fun j hj => ?_, fun a ha hb' => ?_⟩, g9'⟩, ?_, g9'⟩
      · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self, hAd]; unfold ad; push_cast; ring
      · have hj64 := ad_ge 10 (j + 1)
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]
        · rw [Function.update_of_ne (by rw [hAd, ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          exact gb j (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        rw [Function.update_of_ne ha.2.2.1, Function.update_of_ne ha.2.2.2.1,
          Function.update_of_ne (hb' k (by omega)), Function.update_of_ne ha.1,
          Function.update_of_ne ha.2.2.2.2, Function.update_of_ne ha.2.2.2.1]
        exact gf a (by simp; omega) (fun j hj => hb' j (by omega))
      · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by omega), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
  · exact ⟨⟨by rw [h47], by rw [h49], fun j hj => absurd hj (by omega), fun a _ _ => rfl⟩, h9⟩

end SubsetSumPartialMatch.SubsetSum.PRE


/-!
# PRE part F: small loops (sum of absolute values, powers, logarithms)
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-! ## `Σ_{i<n} |z_i|` -/

def absBody : Block :=
  (Block.straight ([.add 55 54 9, .add 55 55 9] ++ rd 53 0 55)).seq
    ((Block.ite 53 (Block.straight []) (Block.straight [.const 56 0, .sub 53 56 53])).seq
      (Block.straight [.add 57 57 53, .add 54 54 9]))

def AInv (zz : ℕ → ℤ) (mP : Mem) (k : ℕ) (m : Mem) : Prop :=
  m 54 = k ∧ m 57 = ∑ j ∈ Finset.range k, |zz j| ∧ Fr [53, 54, 55, 56, 57, 58, 62, 63] [] mP m

theorem abs_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {zz : ℕ → ℤ} {n : ℕ}
    (hsum : ∑ j ∈ Finset.range n, |zz j| ≤ Γ) (hnΓ : 16 * n + 200 ≤ Γ) {mP : Mem}
    (hzz : ∀ i, i < n → mP (ad 0 (i + 2)) = zz i) (h54 : mP 54 = 0) (h57 : mP 57 = 0)
    (h58 : mP 58 = n) (h9 : mP 9 = 1) :
    RQ W (forLoop 58 9 absBody) mP (fun m => AInv zz mP n m ∧ m 58 = 0 ∧ m 9 = 1)
      (n * (12 + 3) + 1) := by
  have hpart : ∀ k, k ≤ n → ∑ j ∈ Finset.range k, |zz j| ≤ Γ := fun k hk =>
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk)
      (fun _ _ _ => abs_nonneg _)) hsum
  have hone : ∀ i, i < n → |zz i| ≤ Γ := fun i hi =>
    le_trans (Finset.single_le_sum (f := fun j => |zz j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hi)) hsum
  refine RQ.for (T := 12) (by norm_num) (by norm_num) (by norm_num) n
    (wl_nat hΓ (by omega)) (fun k m => AInv zz mP k m) ?_ ?_ ?_ h58 h9
  · intro k m v ⟨g54, g57, gF⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact g54,
      by rw [Function.update_of_ne (by norm_num)]; exact g57, gF.trans (Fr.upd_reg (by simp) _)⟩
  · intro k hk m ⟨g54, g57, gF⟩ _ g9
    have hA : ∀ a, 64 ≤ a → m a = mP a := fun a ha => gF a (by simp; omega) (by simp)
    have e1 : mexecs [.add 55 54 9, .add 55 55 9] m =
        Function.update (Function.update m 55 ((k : ℤ) + 1)) 55 ((k : ℤ) + 1 + 1) := by
      simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, g54, g9]
    set m1 := Function.update (Function.update m 55 ((k : ℤ) + 1)) 55 ((k : ℤ) + 1 + 1) with hm1
    have g155 : m1 55 = ((k + 2 : ℕ) : ℤ) := by rw [hm1, Function.update_self]; push_cast; ring
    obtain ⟨e2, f2⟩ := rd_spec (v := 53) (j := 0) (i := 55) (by norm_num) (by norm_num) m1
      (by rw [g155]; positivity)
    rw [g155, Int.toNat_natCast, hm1, Function.update_of_ne (by have := ad_ge 0 (k + 2); omega),
      Function.update_of_ne (by have := ad_ge 0 (k + 2); omega), hA _ (ad_ge _ _), hzz k hk] at e2
    set m2 := mexecs (rd 53 0 55) m1 with hm2
    have r2 : ∀ a, a ≠ 53 → a ≠ 55 → a ≠ 62 → a ≠ 63 → m2 a = m a := fun a h1 h2 h3 h4 => by
      rw [fr_nil_reg f2 (by simp [h1, h3, h4]), hm1, Function.update_of_ne h2, Function.update_of_ne h2]
    refine RQ.mono (T := 7 + ((2 + 1) + 2)) ?_ (fun _ h => h) (by norm_num)
    refine RQ.seq (Q₁ := fun m' => m' = m2) (RQ.str ?_ ?_ (by simp [rd])) fun m' hm' => ?_
    · rw [OKs_append, e1]
      refine ⟨?_, OKs_rd (by norm_num) (by norm_num) (by norm_num) m1 hW8 (by rw [g155]; positivity)
        (by rw [g155, Int.toNat_natCast]; exact wl_nat hΓ (by unfold ad; omega))⟩
      simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
        Function.update_of_ne, g54, g9]
      exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
        by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
    · rw [mexecs_append, e1]
    subst hm'
    refine RQ.seq (Q₁ := fun m3 => m3 53 = |zz k| ∧ ∀ a, a ≠ 53 → a ≠ 56 → m3 a = m2 a)
      (RQ.ite (by norm_num) (fun hp => RQ.str (by simp) ?_ (by simp))
        (fun hn => RQ.str ?_ ?_ le_rfl)) fun m3 ⟨g53, gr⟩ => ?_
    · simp only [mexecs_nil]
      rw [e2] at hp ⊢; exact ⟨(abs_of_pos hp).symm, fun _ _ _ => by simp⟩
    · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
        Function.update_of_ne, e2]
      exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
        wl_of hΓ (by have := hone k hk; rw [abs_le] at this ⊢; constructor <;> linarith)⟩
    · rw [e2] at hn
      simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, e2]
      refine ⟨by rw [abs_of_nonpos hn]; ring, fun a h1 h2 => ?_⟩
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    have g357 : m3 57 = ∑ j ∈ Finset.range k, |zz j| := by
      rw [gr 57 (by norm_num) (by norm_num), r2 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num), g57]
    have g354 : m3 54 = k := by
      rw [gr 54 (by norm_num) (by norm_num), r2 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num), g54]
    have g39 : m3 9 = 1 := by
      rw [gr 9 (by norm_num) (by norm_num), r2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num), g9]
    have hsk := hpart (k + 1) hk
    rw [Finset.sum_range_succ] at hsk
    refine RQ.str ?_ ?_ (by simp)
    · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
        Function.update_of_ne, g357, g354, g39, g53]
      exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by
          rw [abs_of_nonneg (by positivity)]; exact hsk)⟩,
        by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
    · simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, g357, g354, g39, g53]
      refine ⟨⟨by rw [Function.update_self]; push_cast; ring, by rw [Function.update_of_ne (by norm_num),
        Function.update_self, Finset.sum_range_succ], fun a ha _ => ?_⟩, ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        rw [Function.update_of_ne ha.2.1, Function.update_of_ne ha.2.2.2.2.1,
          gr a ha.1 ha.2.2.2.1, r2 a ha.1 ha.2.2.1 ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2]
        exact gF a (by simp; omega) (by simp)
      · rw [gr 58 (by norm_num) (by norm_num), r2 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      · trivial
  · exact ⟨h54, by simpa using h57, Fr.refl _ _ _⟩


/-! ## Powers: `a := a * b^K` -/

theorem pow_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {a b c : ℕ}
    (ha : a < 62) (hb : b < 62) (hc : c < 62) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha9 : a ≠ 9) (hc9 : c ≠ 9) {x y : ℤ} {K : ℕ} (hKΓ : K ≤ Γ)
    (hbd : ∀ j ≤ K, |x * y ^ j| ≤ Γ) {m₀ : Mem} (h1 : m₀ a = x) (h2 : m₀ b = y) (h3 : m₀ c = K)
    (h9 : m₀ 9 = 1) :
    RQ W (forLoop c 9 (Block.straight [.mul a a b])) m₀
      (fun m => (m a = x * y ^ K ∧ Fr [a, c] [] m₀ m) ∧ m c = 0 ∧ m 9 = 1) (K * (1 + 3) + 1) := by
  refine RQ.for (T := 1) (by omega) (by norm_num) hc9 K (wl_nat hΓ hKΓ)
    (fun k m => m a = x * y ^ k ∧ Fr [a, c] [] m₀ m) ?_ ?_ ⟨by simp [h1], Fr.refl _ _ _⟩ h3 h9
  · intro k m v ⟨g1, gF⟩
    exact ⟨by rw [Function.update_of_ne hac]; exact g1, gF.trans (Fr.upd_reg (by simp) _)⟩
  · intro k hk m ⟨g1, gF⟩ gc g9
    have g2 : m b = y := by rw [fr_nil_reg gF (by simp; omega), h2]
    refine RQ.str ?_ ?_ le_rfl
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      rw [g1, g2]
      exact ⟨by omega, by omega, by omega, wl_of hΓ (by rw [mul_assoc, ← pow_succ]; exact hbd _ hk)⟩
    · simp only [mexecs_cons, mexecs_nil, mexec, g1, g2]
      refine ⟨⟨by rw [Function.update_self, pow_succ]; ring, gF.trans (Fr.upd_reg (by simp) _)⟩,
        by rw [Function.update_of_ne (Ne.symm hac)], by rw [Function.update_of_ne (Ne.symm ha9), g9]⟩

theorem noRand_pow (a b c : ℕ) : (forLoop c 9 (Block.straight [.mul a a b])).NoRand :=
  noRand_forLoop (Block.noRand_straight (by simp))

/-! ## `Nat.log 2` by halving -/

def logBody : List Instr := [.div 12 12 11, .add 13 13 9, .sub 14 12 9]

def LgInv (V0 : ℕ) (m₀ : Mem) (m : Mem) : Prop :=
  m 11 = 2 ∧ m 9 = 1 ∧ ∃ v : ℕ, 1 ≤ v ∧ v ≤ V0 ∧ m 12 = v ∧ m 14 = (v : ℤ) - 1 ∧
    m 13 = ((Nat.log 2 V0 - Nat.log 2 v : ℕ) : ℤ) ∧ Nat.log 2 v ≤ Nat.log 2 V0 ∧
    Fr [12, 13, 14] [] m₀ m

theorem log_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {V0 : ℕ} (hV : 1 ≤ V0)
    (hVΓ : V0 ≤ Γ) {m₀ : Mem} (h11 : m₀ 11 = 2) (h9 : m₀ 9 = 1) (h12 : m₀ 12 = V0)
    (h13 : m₀ 13 = 0) (h14 : m₀ 14 = (V0 : ℤ) - 1) :
    RQ W (Block.while 14 (Block.straight logBody)) m₀
      (fun m => m 13 = Nat.log 2 V0 ∧ m 11 = 2 ∧ m 9 = 1 ∧ Fr [12, 13, 14] [] m₀ m)
      (Nat.log 2 V0 * (3 + 2) + 1) := by
  refine (RQ.while (T := 3) (by norm_num) (Nat.log 2 V0) (LgInv V0 m₀)
    (fun m => Nat.log 2 (m 12).toNat) ?_ ⟨h11, h9, V0, hV, le_rfl, h12, h14, by simp [h13], le_rfl,
      Fr.refl _ _ _⟩ (by rw [h12]; simp)).mono ?_ le_rfl
  · intro m ⟨g11, g9, v, hv1, hvV, g12, g14, g13, glog, gF⟩ hpos
    rw [g14] at hpos
    have hv2 : 2 ≤ v := by omega
    have hlv : 1 ≤ Nat.log 2 v := Nat.log_pos (by norm_num) hv2
    have hdiv : Nat.log 2 (v / 2) = Nat.log 2 v - 1 := Nat.log_div_base 2 v
    have e12 : (v : ℤ) / 2 = ((v / 2 : ℕ) : ℤ) := by omega
    have hlogV : Nat.log 2 V0 < V0 := Nat.log_lt_self 2 (by omega)
    refine RQ.str ?_ ?_ le_rfl
    · simp (disch := omega) only [logBody, OKs_cons, OKs_nil, IOK, mexec, and_true,
        Function.update_self, Function.update_of_ne, g12, g11, g13, g9]
      refine ⟨by norm_num, ⟨by norm_num, by norm_num, by norm_num,
        wl_nat (v := Nat.log 2 V0 - Nat.log 2 v + 1) hΓ (by omega) |>.trans' (by push_cast; rfl)⟩, by norm_num, by norm_num, by norm_num, ?_⟩
      exact wl_of hΓ (by rw [e12, abs_le]; constructor <;> omega)
    · simp (disch := omega) only [logBody, mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, g12, g11, g13, g9, e12]
      refine ⟨⟨by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
          Function.update_of_ne (by norm_num), g11], by rw [Function.update_of_ne (by norm_num),
          Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), g9],
        v / 2, by omega, by omega, by simp, by simp, by simp; omega, by omega, ?_⟩, ?_⟩
      · refine gF.trans fun a ha _ => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
        rw [Function.update_of_ne ha.2.2, Function.update_of_ne ha.2.1, Function.update_of_ne ha.1]
      · simp only [Int.toNat_natCast]; omega
  · intro m ⟨⟨g11, g9, v, hv1, _, g12, g14, g13, glog, gF⟩, hle⟩
    rw [g14] at hle
    have : v = 1 := by omega
    subst this
    exact ⟨by rw [g13]; simp, g11, g9, gF⟩

theorem noRand_log : (Block.while 14 (Block.straight logBody)).NoRand :=
  (Block.noRand_straight (by simp [logBody])).while

/-! ## `h = ⌊log₄ N⌋` by a counted loop -/

def hBody : Block :=
  (Block.straight [.const 39 4, .mul 39 36 39, .sub 39 41 39, .add 39 39 9]).seq
    (Block.ite 39 (Block.straight [.const 39 4, .mul 36 36 39, .add 37 37 9]) (Block.straight []))

def HInv (N : ℕ) (m₀ : Mem) (k : ℕ) (m : Mem) : Prop :=
  m 37 = (min k (Nat.log 4 N) : ℕ) ∧ m 36 = (4 : ℤ) ^ (min k (Nat.log 4 N)) ∧
    Fr [36, 37, 38, 39] [] m₀ m

theorem h_loop {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {N K : ℕ} (hN : 1 ≤ N)
    (hNΓ : 4 * N + 4 ≤ Γ) (hKΓ : K ≤ Γ) {m₀ : Mem} (h41 : m₀ 41 = N) (h9 : m₀ 9 = 1)
    (h36 : m₀ 36 = 1) (h37 : m₀ 37 = 0) (h38 : m₀ 38 = K) :
    RQ W (forLoop 38 9 hBody) m₀ (fun m => HInv N m₀ K m ∧ m 38 = 0 ∧ m 9 = 1) (K * (8 + 3) + 1) := by
  have hpow : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
  have hlt : N < 4 ^ (Nat.log 4 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  refine RQ.for (T := 8) (by norm_num) (by norm_num) (by norm_num) K (wl_nat hΓ hKΓ)
    (fun k m => HInv N m₀ k m) ?_ ?_ ⟨by simp [h37], by simp [h36], Fr.refl _ _ _⟩ h38 h9
  · intro k m v ⟨g37, g36, gF⟩
    exact ⟨by rw [Function.update_of_ne (by norm_num)]; exact g37,
      by rw [Function.update_of_ne (by norm_num)]; exact g36, gF.trans (Fr.upd_reg (by simp) _)⟩
  · intro k hk m ⟨g37, g36, gF⟩ _ g9
    have g41 : m 41 = N := by rw [fr_nil_reg gF (by simp), h41]
    set h := min k (Nat.log 4 N) with hh
    have hPh : 4 ^ h ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow
    have hPh' : ((4 : ℤ) ^ h) = ((4 ^ h : ℕ) : ℤ) := by push_cast; rfl
    have hi0 : (0 : ℤ) ≤ ((4 : ℕ) : ℤ) ^ h := by positivity
    have hi1 : ((4 : ℕ) : ℤ) ^ h ≤ N := by exact_mod_cast hPh
    have hi0' : (0 : ℤ) ≤ (4 : ℤ) ^ h := by positivity
    have hi1' : (4 : ℤ) ^ h ≤ N := by exact_mod_cast hPh
    refine RQ.mono (T := 4 + (3 + 1)) ?_ (fun _ h => h) (by norm_num)
    unfold hBody
    have e1 : mexecs [.const 39 4, .mul 39 36 39, .sub 39 41 39, .add 39 39 9] m =
        Function.update (Function.update (Function.update (Function.update m 39 4) 39 (4 ^ h * 4)) 39
          ((N : ℤ) - 4 ^ h * 4)) 39 ((N : ℤ) - 4 ^ h * 4 + 1) := by
      simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, g36, g41, g9]
    refine RQ.seq (Q₁ := fun m' => m' = Function.update m 39 ((N : ℤ) - 4 ^ h * 4 + 1))
      (RQ.str ?_ ?_ le_rfl) fun m1 hm1 => ?_
    · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
        Function.update_of_ne, g36, g41, g9]
      rw [hPh']
      refine ⟨⟨by norm_num, wl_nat (v := 4) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
        wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
        wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩, by norm_num, by norm_num, by norm_num,
        wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
    · rw [e1]; simp only [Function.update_idem]
    subst hm1
    refine RQ.ite (by norm_num) (fun hp => ?_) (fun hn => ?_)
    · rw [Function.update_self] at hp
      have hkH : k < Nat.log 4 N := by
        by_contra hc
        have : h = Nat.log 4 N := by omega
        rw [this] at hp hPh'; rw [hPh'] at hp
        have : 4 ^ Nat.log 4 N * 4 = 4 ^ (Nat.log 4 N + 1) := by rw [pow_succ]
        push_cast at hp; omega
      have hhk : h = k := by omega
      refine RQ.str ?_ ?_ le_rfl
      · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
          Function.update_of_ne, g36, g37]
        have : 4 ^ (k + 1) ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) hkH) hpow
        have h4k : (4 : ℤ) ^ k * 4 ≤ N := by rw [pow_succ] at this; exact_mod_cast this
        have h4k' : ((4 : ℕ) : ℤ) ^ k * 4 ≤ N := by rw [pow_succ] at this; exact_mod_cast this
        have h4k0 : (0 : ℤ) ≤ (4 : ℤ) ^ k * 4 := by positivity
        have h4k0' : (0 : ℤ) ≤ ((4 : ℕ) : ℤ) ^ k * 4 := by positivity
        rw [hPh', hhk]
        refine ⟨⟨by norm_num, wl_nat (v := 4) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
          wl_of hΓ (by rw [abs_le]; constructor <;> (push_cast; omega))⟩,
          by norm_num, by norm_num, by norm_num, ?_⟩
        rw [g9]; exact wl_of hΓ (by rw [abs_le]; constructor <;> omega)
      · have e2 : mexecs [.const 39 4, .mul 36 36 39, .add 37 37 9]
            (Function.update m 39 ((N : ℤ) - 4 ^ h * 4 + 1)) = Function.update (Function.update
            (Function.update (Function.update m 39 ((N : ℤ) - 4 ^ h * 4 + 1)) 39 4) 36 (4 ^ h * 4)) 37
            ((h : ℤ) + 1) := by
          simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
            Function.update_of_ne, g36, g37, g9]
        rw [e2]
        have hh1 : min (k + 1) (Nat.log 4 N) = k + 1 := by omega
        refine ⟨⟨by rw [Function.update_self, hh1, hhk]; push_cast; ring,
          by rw [Function.update_of_ne (by norm_num), Function.update_self, hh1, hhk, pow_succ],
          ?_⟩, ?_, ?_⟩
        · refine fun a ha _ => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
          rw [Function.update_of_ne ha.2.1, Function.update_of_ne ha.1, Function.update_of_ne ha.2.2.2,
            Function.update_of_ne ha.2.2.2]
          exact gF a (by simp; omega) (by simp)
        · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
            Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]
        · rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num),
            Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), g9]
    · rw [Function.update_self] at hn
      have hkH : Nat.log 4 N ≤ k := by
        by_contra hc
        have : h = k := by omega
        rw [this] at hn hPh'
        have : 4 ^ (k + 1) ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hpow
        rw [hPh'] at hn; push_cast at hn; rw [pow_succ] at this; omega
      refine RQ.str (by simp) ?_ (by simp)
      simp only [mexecs_nil]
      have hh1 : min (k + 1) (Nat.log 4 N) = h := by omega
      refine ⟨⟨by rw [Function.update_of_ne (by norm_num), g37, hh1],
        by rw [Function.update_of_ne (by norm_num), g36, hh1], gF.trans (Fr.upd_reg (by simp) _)⟩,
        by rw [Function.update_of_ne (by norm_num)], by rw [Function.update_of_ne (by norm_num), g9]⟩

theorem noRand_h : (forLoop 38 9 hBody).NoRand := by
  unfold hBody
  exact noRand_forLoop ((Block.noRand_straight (by simp)).seq
    ((Block.noRand_straight (by simp)).ite (Block.noRand_straight (by simp))))

theorem noRand_abs : (forLoop 58 9 absBody).NoRand := by
  unfold absBody
  exact noRand_forLoop ((Block.noRand_straight (by simp [rd])).seq
    (((Block.noRand_straight (by simp)).ite (Block.noRand_straight (by simp))).seq
      (Block.noRand_straight (by simp))))

theorem noRand_dec : (forLoop 48 9 (Block.straight decBody)).NoRand :=
  noRand_forLoop (Block.noRand_straight (by simp [decBody]))

end SubsetSumPartialMatch.SubsetSum.PRE


/-!
# C32 part B: input/output harness

`harness Body` saves the registers' input cells, copies the input words into array `0`, runs
`Body`, and moves array `10` (length in register `8`) to the output cells.
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

theorem ht_str {W : ℕ} (is : List Instr) {P : Mem → Prop} (hP : ∀ m, P m → OKs W is m) :
    HT W (Block.straight is) P (fun m m' => m' = mexecs is m) is.length :=
  (ht_straight W is).conseq hP (fun _ _ _ h => h) le_rfl

theorem wl_small {W c : ℕ} (hW : 8 ≤ W) (hc : c < 128) : wordLen (c : ℤ) ≤ W :=
  le_trans (wordLen_le_of_lt_two_pow (m := 7) (by simp; omega)) (by omega)

/-! ## Prologue -/

def pro1 : List Instr := [.mul 0 0 0, .mul 0 0 0, .mul 0 0 0, .store 0 1, .const 1 1]

def saveLoop : ℕ → List Instr
  | 0 => []
  | t + 1 => saveLoop t ++ [.add 0 0 1, .store 0 (t + 2)]

def pro2 : List Instr := [.const 2 62, .sub 1 0 2, .load 3 1, .const 9 1, .add 4 3 9, .const 6 1,
  .add 5 4 6]

theorem saveLoop_eq (X : ℕ) (hX : 64 ≤ X) : ∀ t, t ≤ 62 → ∀ m : Mem, m 0 = X → m 1 = 1 →
    mexecs (saveLoop t) m = fun a => if a = 0 then ((X + t : ℕ) : ℤ)
      else if X + 1 ≤ a ∧ a ≤ X + t then m (a - X + 1) else m a
  | 0, _, m, h0, _ => by
    funext a; simp only [saveLoop, mexecs_nil]
    split_ifs with h1 h2
    · subst h1; simpa using h0
    · omega
    · rfl
  | t + 1, ht, m, h0, h1 => by
    simp only [saveLoop, mexecs_append, saveLoop_eq X hX t (by omega) m h0 h1, mexecs_cons,
      mexecs_nil, mexec]
    funext a
    simp only [Function.update_apply]
    have hn1 : ¬ ((1 : ℕ) = 0) := by omega
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    have hn3 : ¬ ((t + 2 : ℕ) = 0) := by omega
    have hn4 : ¬ (X + 1 ≤ t + 2 ∧ t + 2 ≤ X + t) := by omega
    simp only [hn1, hn2, hn3, hn4, if_false, if_true, h1]
    have e : (((X + t : ℕ) : ℤ) + 1).natAbs = X + (t + 1) := by omega
    rw [e]
    clear e hn1 hn2 hn3 hn4
    split_ifs <;> first | rfl | omega | (congr 1; omega) | (push_cast; ring_nf)

theorem saveLoop_ok {W : ℕ} (hW : 8 ≤ W) (X : ℕ) (hX : 64 ≤ X) (hXW : wordLen ((X + 62 : ℕ) : ℤ) ≤ W) :
    ∀ t, t ≤ 62 → ∀ m : Mem, m 0 = X → m 1 = 1 → OKs W (saveLoop t) m
  | 0, _, m, _, _ => by simp [saveLoop]
  | t + 1, ht, m, h0, h1 => by
    rw [saveLoop, OKs_append]
    refine ⟨saveLoop_ok hW X hX hXW t (by omega) m h0 h1, ?_⟩
    rw [saveLoop_eq X hX t (by omega) m h0 h1]
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by omega⟩
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    simp only [show (1 : ℕ) ≠ 0 by omega, if_false, hn2, h1]
    refine le_trans (wordLen_mono ?_) hXW
    omega

/-- Source address of input word `i` (0-based) after the save step. -/
def src (X i : ℕ) : ℕ := if i < 63 then X + i else i + 1

/-! ## The copy loop (descending) -/

def cbody : Block :=
  (Block.straight [.sub 10 5 9, .const 11 63, .sub 12 11 10]).seq
    ((Block.ite 12 (Block.straight [.add 13 1 10]) (Block.straight [.add 13 10 9])).seq
      (Block.straight ([.load 14 13] ++ wr 0 10 14)))

def copyIn : Block := forLoop 5 9 cbody

def CI (X : ℕ) (inp : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 1 = X ∧ m 9 = 1 ∧ (∀ i < inp.length, inp.length - k ≤ i → m (ad 0 i) = inp.getD i 0) ∧
    (∀ i < inp.length - k, m (src X i) = inp.getD i 0)

theorem src_ge {X i : ℕ} (hX : 64 ≤ X) : 64 ≤ src X i ∨ i + 1 = src X i := by
  unfold src; split_ifs <;> omega

theorem ht_copyIn {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (X : ℕ) (inp : List ℤ)
    (hX : 64 + 16 * inp.length + 16 ≤ X) (hXΓ : X + inp.length + 64 ≤ Γ) :
    HT W copyIn (fun m => (CI X inp 0 m ∧ ∀ a, X + 63 ≤ a → m a = 0) ∧ m 5 = inp.length ∧ m 9 = 1)
      (fun _ m' => CI X inp inp.length m' ∧ ∀ a, X + 63 ≤ a → m' a = 0)
      (inp.length * (11 + 3) + 1) := by
  refine (HT.for (W := W) (T := 11) (by norm_num) (by norm_num) (by norm_num) inp.length ?_
    (fun _ k m => CI X inp k m ∧ ∀ a, X + 63 ≤ a → m a = 0) ?_ ?_).conseq (fun m h => h)
    (fun _ _ _ h => h.1) le_rfl
  · exact wordLen_le_of_natAbs_le hΓ (by simp; omega)
  · intro m₀ k m v ⟨⟨h1, h9, ha, hs⟩, hfr⟩
    refine ⟨⟨by rw [Function.update_of_ne (by norm_num)]; exact h1,
      by rw [Function.update_of_ne (by norm_num)]; exact h9, fun i hi hk => ?_, fun i hi => ?_⟩,
      fun a ha' => by rw [Function.update_of_ne (by omega)]; exact hfr a ha'⟩
    · rw [Function.update_of_ne (by have := ad_ge 0 i; omega)]; exact ha i hi hk
    · rw [Function.update_of_ne (by unfold src; split_ifs <;> omega)]; exact hs i hi
  · intro m₀ k hk
    refine HT.ofRQ fun m₁ ⟨⟨⟨h1, h9, ha, hs⟩, hfr⟩, h5, _⟩ => ?_
    unfold cbody
    set L := inp.length with hLdef
    have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
    set i := L - 1 - k with hi
    have hiL : i < L := by omega
    refine RQ.mono (T := 3 + (2 + 6)) ?_ (fun _ h => h) (by norm_num)
    refine RQ.seq (Q₁ := fun m => m = mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁)
      (RQ.str ?_ rfl le_rfl) fun m2 hm2 => ?_
    · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
      simp only [h5, h9, if_false, if_true]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
        by norm_num, by norm_num, by norm_num, hwl _ ?_⟩ <;> omega
    subst hm2
    have e10 : mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ 10 = (i : ℤ) := by
      simp [mexec, Function.update_apply, h5, h9]; omega
    have e12 : mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ 12 = 63 - (i : ℤ) := by
      simp [mexec, Function.update_apply, h5, h9]; omega
    have eo : ∀ a, a ≠ 10 → a ≠ 11 → a ≠ 12 →
        mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ a = m₁ a := by
      intro a h10 h11 h12; simp [mexec, Function.update_apply, h10, h11, h12]
    set m2 := mexecs [.sub 10 5 9, .const 11 63, .sub 12 11 10] m₁ with hm2
    refine RQ.seq (Q₁ := fun m => m = Function.update m2 13 ((src X i : ℕ) : ℤ))
      (RQ.ite (by norm_num) (fun hp => RQ.str ?_ ?_ le_rfl) (fun hp => RQ.str ?_ ?_ le_rfl))
      fun m3 hm3 => ?_
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      refine ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      rw [eo 1 (by norm_num) (by norm_num) (by norm_num), e10, h1]; omega
    · simp only [mexecs_cons, mexecs_nil, mexec]
      rw [e12] at hp
      rw [eo 1 (by norm_num) (by norm_num) (by norm_num), e10, h1, src, if_pos (by omega)]
      push_cast; rfl
    · simp only [OKs_cons, OKs_nil, IOK, and_true]
      refine ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      rw [eo 9 (by norm_num) (by norm_num) (by norm_num), e10, h9]; omega
    · simp only [mexecs_cons, mexecs_nil, mexec]
      rw [e12] at hp
      rw [eo 9 (by norm_num) (by norm_num) (by norm_num), e10, h9, src, if_neg (by omega)]
      push_cast; rfl
    subst hm3
    have hsrc : 64 ≤ src X i := by unfold src; split_ifs <;> omega
    set m3 := Function.update m2 13 ((src X i : ℕ) : ℤ) with hm3
    have e3_10 : m3 10 = (i : ℤ) := by rw [hm3, Function.update_of_ne (by norm_num), e10]
    have e3s : m3 (src X i) = inp.getD i 0 := by
      rw [hm3, Function.update_of_ne (by omega), eo _ (by omega) (by omega) (by omega)]
      exact hs i (by omega)
    set v := inp.getD i 0 with hv
    have e4 : mexecs [.load 14 13] m3 = Function.update m3 14 v := by
      simp only [mexecs_cons, mexecs_nil, mexec]
      rw [hm3, Function.update_self, Int.natAbs_natCast, ← hm3, e3s]
    have hadW : wordLen ((ad 0 i : ℕ) : ℤ) ≤ W := hwl _ (by unfold ad; simp; omega)
    refine RQ.str ?_ ?_ (by simp [wr])
    · rw [OKs_append, e4]
      refine ⟨by simp [IOK], OKs_wr (by norm_num) (by norm_num) (by norm_num) _ hW8 ?_ ?_⟩
      · rw [Function.update_of_ne (by norm_num), e3_10]; positivity
      · rw [Function.update_of_ne (by norm_num), e3_10]; simpa using hadW
    · rw [mexecs_append, e4, wr_eq (by norm_num) (by norm_num) _
        (by rw [Function.update_of_ne (by norm_num), e3_10]; positivity)]
      rw [Function.update_of_ne (show (10 : ℕ) ≠ 14 by norm_num), e3_10, Int.toNat_natCast,
        Function.update_self]
      have hfar : ∀ a, 64 ≤ a → a ≠ ad 0 i → Function.update (Function.update (Function.update
          (Function.update m3 14 v) 62 ((64 + 0 : ℕ) : ℤ)) 63 ((ad 0 i : ℕ) : ℤ)) (ad 0 i) v a = m₁ a := by
        intro a ha hne
        rw [Function.update_of_ne hne, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), hm3, Function.update_of_ne (by omega),
          eo _ (by omega) (by omega) (by omega)]
      have hreg : ∀ a, a = 1 ∨ a = 5 ∨ a = 9 → Function.update (Function.update (Function.update
          (Function.update m3 14 v) 62 ((64 + 0 : ℕ) : ℤ)) 63 ((ad 0 i : ℕ) : ℤ)) (ad 0 i) v a = m₁ a := by
        intro a ha
        have h64 : a < 64 := by omega
        rw [Function.update_of_ne (by have := ad_ge 0 i; omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3,
          Function.update_of_ne (by omega), eo _ (by omega) (by omega) (by omega)]
      refine ⟨⟨⟨by rw [hreg 1 (by simp)]; exact h1, by rw [hreg 9 (by simp)]; exact h9,
        fun i' hi' hk' => ?_, fun i' hi' => ?_⟩, fun a ha' => ?_⟩, by rw [hreg 5 (by simp)],
        by rw [hreg 9 (by simp)]; exact h9⟩
      · by_cases hii : i' = i
        · subst hii; rw [Function.update_self]
        · rw [hfar _ (ad_ge 0 i') (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)]
          exact ha i' hi' (by omega)
      · have hs' : 64 ≤ src X i' ∧ src X i' ≠ ad 0 i := by
          unfold src ad; split_ifs <;> constructor <;> omega
        rw [hfar _ hs'.1 hs'.2]
        exact hs i' (by omega)
      · rw [hfar _ (by omega) (by unfold ad; omega)]; exact hfr a ha'


/-! ## Epilogue -/

def epi1 : List Instr := [.const 9 1, .const 21 16, .mul 20 8 21, .const 21 96, .add 20 20 21,
  .store 20 8, .const 23 1, .const 22 63]

def nbody : List Instr := [.sub 24 23 9] ++ rd 25 10 24 ++
  [.add 26 20 23, .store 26 25, .add 27 26 26, .sub 28 26 9, .store 27 28, .add 23 23 9]

/-- Node invariant after `k` nodes. -/
def NI (Z mo : ℕ) (out : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 9 = 1 ∧ m 8 = mo ∧ m 20 = Z ∧ m 23 = k + 1 ∧ m Z = mo ∧
    (∀ u < mo, m (ad 10 u) = out.getD u 0) ∧
    (∀ j, 1 ≤ j → j ≤ k → j ≤ mo → m (Z + j) = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ k → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ))

theorem rq_nodes {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem) (h0 : NI (16 * out.length + 96) out.length out 0 m₀)
    (h22 : m₀ 22 = 63) :
    RQ W (forLoop 22 9 (Block.straight nbody)) m₀
      (fun m => NI (16 * out.length + 96) out.length out 63 m) (63 * (12 + 3) + 1) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  refine (RQ.for (T := 12) (by norm_num) (by norm_num) (by norm_num) 63 (wl_small hW8 (by norm_num))
    (fun k m => NI Z mo out k m) ?_ ?_ h0 (by rw [h22]; rfl) h0.1).mono (fun _ h => h.1) le_rfl
  · intro k m v ⟨h9, h8, h20, h23, hZm, hout, hn, hl⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num), h9], by rw [Function.update_of_ne (by norm_num), h8],
      by rw [Function.update_of_ne (by norm_num), h20], by rw [Function.update_of_ne (by norm_num), h23],
      by rw [Function.update_of_ne (by omega), hZm], fun u hu => ?_, fun j h1 h2 h3 => ?_,
      fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by have := ad_ge 10 u; omega)]; exact hout u hu
    · rw [Function.update_of_ne (by omega)]; exact hn j h1 h2 h3
    · rw [Function.update_of_ne (by omega)]; exact hl j h1 h2
  · intro k hk m ⟨h9, h8, h20, h23, hZm, hout, hn, hl⟩ h22' _
    -- after `sub 24 23 9`
    have hm1 : mexecs [.sub 24 23 9] m = Function.update m 24 (k : ℤ) := by
      simp [mexec, h23, h9]
    obtain ⟨m1, hm1d⟩ : ∃ m1, Function.update m 24 (k : ℤ) = m1 := ⟨_, rfl⟩
    have e24 : m1 24 = k := by simp [← hm1d]
    have r1 : ∀ a, a ≠ 24 → m1 a = m a := fun a ha => by rw [← hm1d, Function.update_of_ne ha]
    have hrd := rd_eq (v := 25) (j := 10) (i := 24) (by norm_num) (by norm_num) m1 (by rw [e24]; positivity)
    rw [e24, Int.toNat_natCast] at hrd
    obtain ⟨m2, hm2d⟩ : ∃ m2, mexecs (rd 25 10 24) m1 = m2 := ⟨_, rfl⟩
    rw [hm2d] at hrd
    have r2 : ∀ a, a < 62 → a ≠ 24 → a ≠ 25 → m2 a = m a := by
      intro a h1 h2 h3; rw [hrd]; simp [Function.update_apply, h3, r1 a h2]; omega
    have r2v : m2 25 = m (ad 10 k) := by
      rw [hrd]; simp [r1 _ (show ad 10 k ≠ 24 by have := ad_ge 10 k; omega)]
    have r2f : ∀ a, 64 ≤ a → m2 a = m a := by
      intro a ha; rw [hrd]; simp [Function.update_apply, r1 a (by omega)]; omega
    have hZ64 : 64 ≤ Z := by omega
    refine RQ.str ?_ ?_ (by simp [nbody, rd])
    · rw [nbody, OKs_append, OKs_append, mexecs_append, hm1, hm1d, hm2d]
      refine ⟨⟨⟨⟨by norm_num, by norm_num, by norm_num, hwl _ (by rw [h23, h9]; omega)⟩, trivial⟩,
        OKs_rd (by norm_num) (by norm_num) (by norm_num) _ hW8 (by rw [e24]; positivity)
          (by rw [e24, Int.toNat_natCast]; exact hwl _ (by unfold ad; simp; omega))⟩, ?_⟩
      simp only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_apply]
      simp only [r2 20 (by norm_num) (by norm_num) (by norm_num),
        r2 23 (by norm_num) (by norm_num) (by norm_num), r2 9 (by norm_num) (by norm_num) (by norm_num),
        h20, h23, h9]
      norm_num
      refine ⟨hwl _ ?_, hwl _ ?_, hwl _ ?_, hwl _ ?_⟩ <;> omega
    · rw [nbody, mexecs_append, mexecs_append, hm1, hm1d, hm2d]
      simp only [mexecs_cons, mexecs_nil, mexec]
      have e20 := r2 20 (by norm_num) (by norm_num) (by norm_num)
      have e23 := r2 23 (by norm_num) (by norm_num) (by norm_num)
      have e9 := r2 9 (by norm_num) (by norm_num) (by norm_num)
      have e8 := r2 8 (by norm_num) (by norm_num) (by norm_num)
      rw [h20] at e20; rw [h23] at e23; rw [h9] at e9; rw [h8] at e8
      have eA : ((Z : ℤ) + ((k : ℤ) + 1)).natAbs = Z + (k + 1) := by omega
      have eB : ((Z : ℤ) + ((k : ℤ) + 1) + ((Z : ℤ) + ((k : ℤ) + 1))).natAbs = 2 * (Z + (k + 1)) := by
        omega
      have e22 := r2 22 (by norm_num) (by norm_num) (by norm_num)
      generalize hZk : Z + (k + 1) = A at eA eB ⊢
      have hA : 64 ≤ A := by omega
      clear hrd hm2d hm1 hm1d r1 e24 h22' h0
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20, e23, e9, eA, eB]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun j hj1 hj2 hj3 => ?_, fun j hj1 hj2 => ?_⟩,
        e22, trivial⟩
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e9]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e8]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        push_cast; ring
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ hZ64, hZm]
      · have := ad_ge 10 u
        have hu' : ad 10 u < Z := by unfold ad; omega
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hout u hu]
      · by_cases hjk : j = k + 1
        · subst hjk
          rw [hZk]
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2v, hout k (by omega)]; rfl
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hn j hj1 (by omega) hj3]
      · by_cases hjk : j = k + 1
        · subst hjk
          rw [hZk]
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          omega
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hl j hj1 (by omega)]


/-! ### Copying the tail of the output -/

def obody : List Instr := [.sub 32 31 9] ++ rd 33 10 32 ++ [.store 31 33, .add 31 31 9]

def CO (Z mo : ℕ) (out : List ℤ) (k : ℕ) (m : Mem) : Prop :=
  m 9 = 1 ∧ m 8 = mo ∧ m 20 = Z ∧ m 31 = ((64 + k : ℕ) : ℤ) ∧ m Z = mo ∧
    (∀ u < mo, 64 + k ≤ u + 1 → m (ad 10 u) = out.getD u 0) ∧
    (∀ j, 64 ≤ j → j < 64 + k → m j = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ 63 → j ≤ mo → m (Z + j) = out.getD (j - 1) 0) ∧
    (∀ j, 1 ≤ j → j ≤ 63 → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ))

theorem rq_copyOut {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem)
    (h0 : CO (16 * out.length + 96) out.length out 0 m₀) (h30 : m₀ 30 = ((out.length - 63 : ℕ) : ℤ)) :
    RQ W (forLoop 30 9 (Block.straight obody)) m₀
      (fun m => CO (16 * out.length + 96) out.length out (out.length - 63) m)
      ((out.length - 63) * (8 + 3) + 1) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  refine (RQ.for (T := 8) (by norm_num) (by norm_num) (by norm_num) (mo - 63)
    (hwl _ (by simp; omega)) (fun k m => CO Z mo out k m) ?_ ?_ h0 h30 h0.1).mono (fun _ h => h.1) le_rfl
  · intro k m v ⟨h9, h8, h20, h31, hZm, hout, hc, hn, hl⟩
    refine ⟨by rw [Function.update_of_ne (by norm_num), h9], by rw [Function.update_of_ne (by norm_num), h8],
      by rw [Function.update_of_ne (by norm_num), h20], by rw [Function.update_of_ne (by norm_num), h31],
      by rw [Function.update_of_ne (by omega), hZm], fun u hu hk => ?_, fun j h1 h2 => ?_,
      fun j h1 h2 h3 => ?_, fun j h1 h2 => ?_⟩
    · rw [Function.update_of_ne (by have := ad_ge 10 u; omega)]; exact hout u hu hk
    · rw [Function.update_of_ne (by omega)]; exact hc j h1 h2
    · rw [Function.update_of_ne (by omega)]; exact hn j h1 h2 h3
    · rw [Function.update_of_ne (by omega)]; exact hl j h1 h2
  · intro k hk m ⟨h9, h8, h20, h31, hZm, hout, hc, hn, hl⟩ h30' _
    have hm1 : mexecs [.sub 32 31 9] m = Function.update m 32 ((63 + k : ℕ) : ℤ) := by
      simp [mexec, h31, h9]; push_cast; ring
    obtain ⟨m1, hm1d⟩ : ∃ m1, Function.update m 32 ((63 + k : ℕ) : ℤ) = m1 := ⟨_, rfl⟩
    have e32 : m1 32 = ((63 + k : ℕ) : ℤ) := by simp [← hm1d]
    have r1 : ∀ a, a ≠ 32 → m1 a = m a := fun a ha => by rw [← hm1d, Function.update_of_ne ha]
    have hrd := rd_eq (v := 33) (j := 10) (i := 32) (by norm_num) (by norm_num) m1 (by rw [e32]; positivity)
    rw [e32, Int.toNat_natCast] at hrd
    obtain ⟨m2, hm2d⟩ : ∃ m2, mexecs (rd 33 10 32) m1 = m2 := ⟨_, rfl⟩
    rw [hm2d] at hrd
    have r2 : ∀ a, a < 62 → a ≠ 32 → a ≠ 33 → m2 a = m a := by
      intro a h1 h2 h3; rw [hrd]; simp [Function.update_apply, h3, r1 a h2]; omega
    have r2v : m2 33 = m (ad 10 (63 + k)) := by
      rw [hrd]; simp [r1 _ (show ad 10 (63 + k) ≠ 32 by have := ad_ge 10 (63 + k); omega)]
    have r2f : ∀ a, 64 ≤ a → m2 a = m a := by
      intro a ha; rw [hrd]; simp [Function.update_apply, r1 a (by omega)]; omega
    have e31 := r2 31 (by norm_num) (by norm_num) (by norm_num)
    have e9 := r2 9 (by norm_num) (by norm_num) (by norm_num)
    have e8 := r2 8 (by norm_num) (by norm_num) (by norm_num)
    have e20 := r2 20 (by norm_num) (by norm_num) (by norm_num)
    have e30 := r2 30 (by norm_num) (by norm_num) (by norm_num)
    rw [h31] at e31; rw [h9] at e9; rw [h8] at e8; rw [h20] at e20
    have hkm : 64 + k ≤ mo := by omega
    refine RQ.str ?_ ?_ (by simp [obody, rd])
    · rw [obody, OKs_append, OKs_append, mexecs_append, hm1, hm1d, hm2d]
      refine ⟨⟨⟨⟨by norm_num, by norm_num, by norm_num, hwl _ (by rw [h31, h9]; omega)⟩, trivial⟩,
        OKs_rd (by norm_num) (by norm_num) (by norm_num) _ hW8 (by rw [e32]; positivity)
          (by rw [e32, Int.toNat_natCast]; exact hwl _ (by unfold ad; simp; omega))⟩, ?_⟩
      simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
      refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, hwl _ ?_⟩
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e31, e9]
      omega
    · rw [obody, mexecs_append, mexecs_append, hm1, hm1d, hm2d]
      simp only [mexecs_cons, mexecs_nil, mexec]
      have eA : (((64 + k : ℕ) : ℤ)).natAbs = 64 + k := by omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, e31, e9, eA]
      clear hrd hm2d hm1 hm1d r1 e32 h0
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu hk' => ?_, fun j hj1 hj2 => ?_, fun j hj1 hj2 hj3 => ?_,
        fun j hj1 hj2 => ?_⟩, ?_, trivial⟩
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e9]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e8]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e20]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        omega
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hZm]
      · have hne : ad 10 u ≠ 64 + k := by unfold ad; omega
        have h64 := ad_ge 10 u
        simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (ad_ge 10 u), hout u hu (by omega)]
      · by_cases hjk : j = 64 + k
        · subst hjk
          simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2v, hout _ (by omega) (by omega)]; congr 1; omega
        · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
          rw [r2f _ (by omega), hc j hj1 (by omega)]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hn j hj1 hj2 hj3]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        rw [r2f _ (by omega), hl j hj1 hj2]
      · simp (disch := omega) only [Function.update_self, Function.update_of_ne, e30]

/-! ### The final chain through the nodes -/

def chain : ℕ → List Instr
  | 0 => []
  | J + 1 => [.load (J + 1) 0, .add 0 0 0, .load 0 0] ++ chain J

theorem chain_eq (Z : ℕ) (hZ : 64 ≤ Z) : ∀ J, J ≤ 63 → ∀ m : Mem, m 0 = ((Z + J : ℕ) : ℤ) →
    (∀ j, 1 ≤ j → j ≤ J → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ)) →
    mexecs (chain J) m 0 = Z ∧ (∀ j, 1 ≤ j → j ≤ J → mexecs (chain J) m j = m (Z + j)) ∧
      (∀ a, J < a → mexecs (chain J) m a = m a)
  | 0, _, m, h0, _ => ⟨by simpa [chain] using h0, fun j h1 h2 => by omega, fun a _ => rfl⟩
  | J + 1, hJ, m, h0, hl => by
    have eA : (m 0).natAbs = Z + (J + 1) := by rw [h0]; omega
    have hm3 : mexecs [.load (J + 1) 0, .add 0 0 0, .load 0 0] m =
        Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0 ((Z + J : ℕ) : ℤ) := by
      simp only [mexecs_cons, mexecs_nil, mexec]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, eA, Function.update_idem]
      have eB : (m 0 + m 0).natAbs = 2 * (Z + (J + 1)) := by rw [h0]; omega
      rw [eB, hl (J + 1) (by omega) le_rfl]
      congr 2
    obtain ⟨m3, hm3d⟩ : ∃ m3, Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0
        ((Z + J : ℕ) : ℤ) = m3 := ⟨_, rfl⟩
    have r3 : ∀ a, a ≠ 0 → a ≠ J + 1 → m3 a = m a := fun a h1 h2 => by
      rw [← hm3d, Function.update_of_ne h1, Function.update_of_ne h2]
    obtain ⟨i0, i1, i2⟩ := chain_eq Z hZ J (by omega) m3 (by rw [← hm3d, Function.update_self])
      (fun j h1 h2 => by rw [r3 _ (by omega) (by omega)]; exact hl j h1 (by omega))
    simp only [chain, mexecs_append, hm3, hm3d]
    refine ⟨i0, fun j h1 h2 => ?_, fun a ha => ?_⟩
    · by_cases hj : j = J + 1
      · subst hj; rw [i2 _ (by omega), ← hm3d, Function.update_of_ne (by omega), Function.update_self]
      · rw [i1 j h1 (by omega), r3 _ (by omega) (by omega)]
    · rw [i2 a (by omega), r3 a (by omega) (by omega)]

theorem chain_ok {W : ℕ} (Z : ℕ) (hZ : 64 ≤ Z) (hW : wordLen ((2 * (Z + 63) : ℕ) : ℤ) ≤ W) :
    ∀ J, J ≤ 63 → ∀ m : Mem, m 0 = ((Z + J : ℕ) : ℤ) →
    (∀ j, 1 ≤ j → j ≤ J → m (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ)) → OKs W (chain J) m
  | 0, _, _, _, _ => by simp [chain]
  | J + 1, hJ, m, h0, hl => by
    rw [chain, OKs_append]
    have eA : (m 0).natAbs = Z + (J + 1) := by rw [h0]; omega
    refine ⟨?_, ?_⟩
    · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
      refine ⟨⟨by omega, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num⟩
      rw [Function.update_of_ne (by omega), h0]
      refine le_trans (wordLen_mono ?_) hW; omega
    · have hm3 : mexecs [.load (J + 1) 0, .add 0 0 0, .load 0 0] m =
          Function.update (Function.update m (J + 1) (m (Z + (J + 1)))) 0 ((Z + J : ℕ) : ℤ) := by
        simp only [mexecs_cons, mexecs_nil, mexec]
        simp (disch := omega) only [Function.update_self, Function.update_of_ne, eA, Function.update_idem]
        have eB : (m 0 + m 0).natAbs = 2 * (Z + (J + 1)) := by rw [h0]; omega
        rw [eB, hl (J + 1) (by omega) le_rfl]
        congr 2
      rw [hm3]
      exact chain_ok Z hZ hW J (by omega) _ (by rw [Function.update_self])
        (fun j h1 h2 => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl j h1 (by omega))


/-! ### The whole epilogue -/

def epiFinal : List Instr := [.const 34 63, .add 0 20 34] ++ chain 63 ++ [.load 0 0]

def epi : Block :=
  (Block.straight epi1).seq ((forLoop 22 9 (Block.straight nbody)).seq
    ((Block.straight [.const 29 63, .sub 30 8 29]).seq
      ((Block.ite 30 Block.skip (Block.straight [.const 30 0])).seq
        ((Block.straight [.const 31 64]).seq ((forLoop 30 9 (Block.straight obody)).seq
          (Block.straight epiFinal))))))

def epiCost (mo : ℕ) : ℕ := 8 + ((63 * (12 + 3) + 1) + (2 + (2 + (1 + (((mo - 63) * (8 + 3) + 1) + 192)))))

theorem chain_length : ∀ J, (chain J).length = 3 * J
  | 0 => rfl
  | J + 1 => by simp [chain, chain_length J]; ring

theorem rq_epi {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (out : List ℤ)
    (hbig : 64 * out.length + 4096 ≤ Γ) (m₀ : Mem) (h8 : m₀ 8 = out.length)
    (hout : ∀ u < out.length, m₀ (ad 10 u) = out.getD u 0) :
    RQ W epi m₀ (fun m => m 0 = out.length ∧ ∀ i < out.length, m (i + 1) = out.getD i 0)
      (epiCost out.length) := by
  set mo := out.length with hmo
  set Z := 16 * mo + 96 with hZ
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hZ64 : 64 ≤ Z := by omega
  unfold epi epiCost
  refine RQ.seq (Q₁ := fun m => NI Z mo out 0 m ∧ m 22 = 63) (RQ.str ?_ ?_ (by simp [epi1])) ?_
  · simp only [epi1, OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    refine ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
      ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
      ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩⟩
  · simp only [epi1, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    have eZ : ((mo : ℤ) * 16 + 96).natAbs = Z := by omega
    rw [eZ]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu => ?_, fun j h1 h2 _ => by omega, fun j h1 h2 => by omega⟩, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; omega
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; norm_num
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8]
    · have h64 := ad_ge 10 u
      have hu' : ad 10 u < Z := by unfold ad; omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hout u hu
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  intro m1 ⟨hN1, h22⟩
  refine RQ.seq (rq_nodes hW8 hΓ out hbig m1 hN1 h22) fun m2 hN2 => ?_
  obtain ⟨h9, h8', h20, h23, hZm, hout2, hn2, hl2⟩ := hN2
  refine RQ.seq (Q₁ := fun m => m = Function.update (Function.update m2 29 63) 30 ((mo : ℤ) - 63))
    (RQ.str ?_ ?_ le_rfl) ?_
  · simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']
    exact ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩
  · simp only [mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']
    rfl
  rintro m3 rfl
  refine RQ.seq (Q₁ := fun m => m = Function.update (Function.update m2 29 63) 30 ((mo - 63 : ℕ) : ℤ))
    (RQ.ite (by norm_num) (fun hp => RQ.skip ?_ _) (fun hp => RQ.str ?_ ?_ le_rfl)) ?_
  · simp only [Function.update_self] at hp; congr 1; omega
  · simp [IOK]; omega
  · simp only [Function.update_self] at hp
    simp only [mexecs_cons, mexecs_nil, mexec, Function.update_idem]; congr 1; omega
  rintro m4 rfl
  refine RQ.seq (Q₁ := fun m => CO Z mo out 0 m ∧ m 30 = ((mo - 63 : ℕ) : ℤ))
    (RQ.str (by simp [IOK]; exact wl_small hW8 (by norm_num)) ?_ le_rfl) ?_
  · simp only [mexecs_cons, mexecs_nil, mexec]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u hu _ => ?_, fun j h1 h2 => by omega, fun j h1 h2 h3 => ?_,
      fun j h1 h2 => ?_⟩, ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h9]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h8']; rfl
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20]; rfl
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; norm_num
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hZm
    · have h64 := ad_ge 10 u
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]; exact hout2 u hu
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hn2 j h1 h2 h3
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      exact hl2 j h1 h2
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  intro m5 ⟨hC5, h30⟩
  refine RQ.seq (rq_copyOut hW8 hΓ out hbig m5 hC5 h30) fun m6 hC6 => ?_
  obtain ⟨_, _, h20', _, hZm6, _, hc6, hn6, hl6⟩ := hC6
  -- final chain
  have hm7 : mexecs [.const 34 63, .add 0 20 34] m6 =
      Function.update (Function.update m6 34 63) 0 ((Z + 63 : ℕ) : ℤ) := by
    simp only [mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20']
    push_cast; rfl
  obtain ⟨m7, hm7d⟩ : ∃ m7, Function.update (Function.update m6 34 63) 0 ((Z + 63 : ℕ) : ℤ) = m7 :=
    ⟨_, rfl⟩
  have r7 : ∀ a, a ≠ 0 → a ≠ 34 → m7 a = m6 a := fun a h1 h2 => by
    rw [← hm7d, Function.update_of_ne h1, Function.update_of_ne h2]
  have h70 : m7 0 = ((Z + 63 : ℕ) : ℤ) := by rw [← hm7d, Function.update_self]
  have hl7 : ∀ j, 1 ≤ j → j ≤ 63 → m7 (2 * (Z + j)) = ((Z + j - 1 : ℕ) : ℤ) := fun j h1 h2 => by
    rw [r7 _ (by omega) (by omega)]; exact hl6 j h1 h2
  obtain ⟨c0, c1, c2⟩ := chain_eq Z hZ64 63 le_rfl m7 h70 hl7
  refine RQ.str ?_ ?_ (by simp [epiFinal, chain_length])
  · rw [epiFinal, OKs_append, OKs_append, mexecs_append, hm7, hm7d]
    refine ⟨⟨?_, chain_ok Z hZ64 (hwl _ (by simp; omega)) 63 le_rfl m7 h70 hl7⟩, by simp [IOK]⟩
    simp only [OKs_cons, OKs_nil, IOK, mexec, and_true]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, h20']
    exact ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩
  · rw [epiFinal, mexecs_append, mexecs_append, hm7, hm7d]
    simp only [mexecs_cons, mexecs_nil, mexec]
    have e0 : (mexecs (chain 63) m7 0).natAbs = Z := by rw [c0]; simp
    rw [e0, c2 Z (by omega), r7 _ (by omega) (by omega), hZm6]
    refine ⟨by simp; rfl, fun i hi => ?_⟩
    rw [Function.update_of_ne (by omega)]
    by_cases hi63 : i + 1 ≤ 63
    · rw [c1 (i + 1) (by omega) hi63, r7 _ (by omega) (by omega), hn6 (i + 1) (by omega) hi63 (by omega)]
      rfl
    · rw [c2 _ (by omega), r7 _ (by omega) (by omega), hc6 (i + 1) (by omega) (by omega)]
      rfl


/-! ### The prologue from the initial memory -/

theorem rq_pro {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (inp : List ℤ)
    (hL : 2 ≤ inp.length) (hhead : inp.getD 0 0 = ((inp.length - 2 : ℕ) : ℤ))
    (hbig : inp.length ^ 8 + 64 ≤ Γ) :
    RQ W (Block.straight (pro1 ++ saveLoop 62 ++ pro2)) (initMem inp)
      (fun m => (CI (inp.length ^ 8) inp 0 m ∧ m 5 = inp.length ∧ m 9 = 1) ∧
        ∀ a, inp.length ^ 8 + 63 ≤ a → m a = 0) 200 := by
  set L := inp.length with hLd
  set X := L ^ 8 with hXd
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hX64 : 64 ≤ X := by
    have : 2 ^ 8 ≤ L ^ 8 := Nat.pow_le_pow_left hL 8
    omega
  have hXL : 64 + 16 * L + 16 ≤ X := by
    have h1 : L * 2 ^ 7 ≤ L ^ 8 := by
      rw [show L ^ 8 = L * L ^ 7 by ring]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 7)
    omega
  have hL2 : L ^ 2 ≤ X := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hL4 : L ^ 4 ≤ X := Nat.pow_le_pow_right (by omega) (by norm_num)
  have i0 : initMem inp 0 = (L : ℤ) := rfl
  have i1 : initMem inp 1 = ((L - 2 : ℕ) : ℤ) := hhead
  have iS : ∀ a, 1 ≤ a → initMem inp a = inp.getD (a - 1) 0 := by
    intro a ha; obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩; rfl
  -- after `pro1`
  have hp1 : mexecs pro1 (initMem inp) = Function.update (Function.update (Function.update
      (initMem inp) 0 (X : ℤ)) X ((L - 2 : ℕ) : ℤ)) 1 1 := by
    simp only [pro1, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, Function.update_idem, i0, i1]
    have e : ((L : ℤ) * L * (L * L) * (L * L * (L * L))) = (X : ℤ) := by rw [hXd]; push_cast; ring
    rw [e, Int.natAbs_natCast]
  obtain ⟨m1, hm1⟩ : ∃ m1, Function.update (Function.update (Function.update
      (initMem inp) 0 (X : ℤ)) X ((L - 2 : ℕ) : ℤ)) 1 1 = m1 := ⟨_, rfl⟩
  have m1_0 : m1 0 = X := by rw [← hm1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have m1_1 : m1 1 = 1 := by rw [← hm1, Function.update_self]
  have m1_X : m1 X = ((L - 2 : ℕ) : ℤ) := by
    rw [← hm1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have m1_o : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ X → m1 a = initMem inp a := fun a h0 h1 hX => by
    rw [← hm1, Function.update_of_ne h1, Function.update_of_ne hX, Function.update_of_ne h0]
  have hs := saveLoop_eq X hX64 62 le_rfl m1 m1_0 m1_1
  obtain ⟨m2, hm2⟩ : ∃ m2, mexecs (saveLoop 62) m1 = m2 := ⟨_, rfl⟩
  rw [hm2] at hs
  have m2_0 : m2 0 = ((X + 62 : ℕ) : ℤ) := by rw [hs]; simp
  have m2_s : ∀ a, X + 1 ≤ a → a ≤ X + 62 → m2 a = m1 (a - X + 1) := by
    intro a h1 h2; rw [hs]; simp only; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  have m2_o : ∀ a, a ≠ 0 → (a < X + 1 ∨ X + 62 < a) → m2 a = m1 a := by
    intro a h0 h1; rw [hs]; simp only; rw [if_neg h0, if_neg (by omega)]
  refine RQ.str ?_ ?_ (by simp [pro1, pro2, saveLoop])
  · rw [OKs_append, OKs_append, mexecs_append, hp1, hm1, hm2]
    refine ⟨⟨?_, saveLoop_ok hW8 X hX64 (hwl _ (by simp; omega)) 62 le_rfl m1 m1_0 m1_1⟩, ?_⟩
    · simp only [pro1, OKs_cons, OKs_nil, IOK, mexec, and_true]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, i0]
      refine ⟨⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ ?_⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by simp; omega⟩
      · have : ((L : ℤ) * L).natAbs = L ^ 2 := by rw [Int.natAbs_mul]; simp; ring
        omega
      · have : ((L : ℤ) * L * (L * L)).natAbs = L ^ 4 := by
          rw [show ((L : ℤ) * L * (L * L)) = ((L ^ 4 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        omega
      · have : ((L : ℤ) * L * (L * L) * (L * L * (L * L))).natAbs = X := by
          rw [show ((L : ℤ) * L * (L * L) * (L * L * (L * L))) = ((X : ℕ) : ℤ) by rw [hXd]; push_cast; ring,
            Int.natAbs_natCast]
        omega
    · simp only [pro2, OKs_cons, OKs_nil, IOK, mexec, and_true]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, m2_0]
      have eX : ((X + 62 : ℕ) : ℤ) - 62 = X := by push_cast; ring
      rw [eX, Int.natAbs_natCast, m2_o X (by omega) (by omega), m1_X]
      refine ⟨⟨by norm_num, wl_small hW8 (by norm_num)⟩, ⟨by norm_num, by norm_num, by norm_num, hwl _ (by simp; omega)⟩,
        ⟨by norm_num, by norm_num⟩, ⟨by norm_num, wl_small hW8 (by norm_num)⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩, ⟨by norm_num, by simp; omega⟩,
        ⟨by norm_num, by norm_num, by norm_num, hwl _ (by omega)⟩⟩
  · rw [mexecs_append, mexecs_append, hp1, hm1, hm2]
    simp only [pro2, mexecs_cons, mexecs_nil, mexec]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, m2_0]
    have eX : ((X + 62 : ℕ) : ℤ) - 62 = X := by push_cast; ring
    rw [eX, Int.natAbs_natCast, m2_o X (by omega) (by omega), m1_X]
    refine ⟨⟨⟨?_, ?_, fun i hi hk => by omega, fun i hi => ?_⟩, ?_, ?_⟩, fun a ha => ?_⟩
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    · have hs1 : 64 ≤ src X i := by unfold src; split_ifs <;> omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      unfold src
      split_ifs with h63
      · by_cases hi0 : i = 0
        · subst hi0; rw [m2_o _ (by omega) (by omega)]; simp [m1_X, ← hhead]
        · rw [m2_s _ (by omega) (by omega), m1_o _ (by omega) (by omega) (by omega), iS _ (by omega)]
          congr 1; omega
      · rw [m2_o _ (by omega) (by omega), m1_o _ (by omega) (by omega) (by omega), iS _ (by omega)]
        rfl
    · push_cast; omega
    · trivial
    · have hXL' : L ≤ X := by omega
      simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      rw [m2_o _ (by omega) (by omega), m1_o _ (by omega) (by omega) (by omega), iS _ (by omega)]
      exact List.getD_eq_default _ _ (by omega)


/-! ### The harness -/

def harness (Body : Block) : Block :=
  (Block.straight (pro1 ++ saveLoop 62 ++ pro2)).seq (copyIn.seq (Body.seq epi))

theorem harness_noRand {Body : Block} (h : Body.NoRand) : (harness Body).NoRand := by
  have hs : ∀ l : List Instr, (∀ d, Instr.rand d ∉ l) → (Block.straight l).NoRand :=
    fun l hl => Block.noRand_straight hl
  have hsave : ∀ t d, Instr.rand d ∉ saveLoop t := by
    intro t d; induction t with
    | zero => simp [saveLoop]
    | succ t ih => simp [saveLoop, ih]
  have hchain : ∀ t d, Instr.rand d ∉ chain t := by
    intro t d; induction t with
    | zero => simp [chain]
    | succ t ih => simp [chain, ih]
  have hrd : ∀ v j i d, Instr.rand d ∉ rd v j i := by intro v j i d; simp [rd]
  refine (hs _ ?_).seq ((noRand_forLoop (((hs _ (by simp)).seq ((Block.NoRand.ite (hs _ (by simp))
    (hs _ (by simp))).seq (hs _ ?_))))).seq (h.seq ?_))
  · intro d; simp [pro1, pro2, hsave]
  · intro d; simp [wr]
  · unfold epi
    refine (hs _ (by simp [epi1])).seq ((noRand_forLoop (hs _ ?_)).seq ((hs _ (by simp)).seq
      ((Block.NoRand.ite Block.noRand_skip (hs _ (by simp))).seq ((hs _ (by simp)).seq
        ((noRand_forLoop (hs _ ?_)).seq (hs _ ?_))))))
    · intro d; simp [nbody, rd]
    · intro d; simp [obody, rd]
    · intro d; simp [epiFinal, hchain]

theorem outputOf_eq {c : Config} {out : List ℤ} (h0 : c.mem 0 = out.length)
    (h : ∀ i < out.length, c.mem (i + 1) = out.getD i 0) : outputOf c = out := by
  unfold outputOf
  rw [h0, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [h i h2]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem harness_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (Body : Block) (TB : ℕ)
    (inp out : List ℤ) (hL : 2 ≤ inp.length) (hhead : inp.getD 0 0 = ((inp.length - 2 : ℕ) : ℤ))
    (hinp : ∀ w ∈ inp, w.natAbs ≤ Γ) (hbig : inp.length ^ 8 + 2 * inp.length + 64 ≤ Γ)
    (hbigO : 64 * out.length + 4096 ≤ Γ)
    (hbody : ∀ m₀, (∀ i < inp.length, m₀ (ad 0 i) = inp.getD i 0) →
      (∀ a, inp.length ^ 8 + 63 ≤ a → m₀ a = 0) → m₀ 1 = ((inp.length ^ 8 : ℕ) : ℤ) → m₀ 9 = 1 →
      RQ W Body m₀ (fun m => m 8 = out.length ∧ ∀ u < out.length, m (ad 10 u) = out.getD u 0) TB) :
    Outputs (harness Body).toProgram blankTape inp out ∧
      CostWithin (harness Body).toProgram blankTape inp
        ((200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost out.length))) * κ W : ℕ) := by
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hX : 64 + 16 * inp.length + 16 ≤ inp.length ^ 8 := by
    have h1 : inp.length * 2 ^ 7 ≤ inp.length ^ 8 := by
      rw [show inp.length ^ 8 = inp.length * inp.length ^ 7 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 7)
    omega
  have hR : RQ W (harness Body) (initMem inp)
      (fun m => m 0 = out.length ∧ ∀ i < out.length, m (i + 1) = out.getD i 0)
      (200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost out.length))) := by
    refine RQ.seq (rq_pro hW8 hΓ inp hL hhead (by omega)) fun m1 ⟨⟨hC, h5, h9⟩, hfr⟩ => ?_
    refine RQ.seq (RQ.ofHT (ht_copyIn hW8 hΓ _ inp hX (by omega)) ⟨⟨hC, hfr⟩, h5, h9⟩)
      fun m2 ⟨hC2, hfr2⟩ => ?_
    refine RQ.seq (hbody m2 (fun i hi => hC2.2.2.1 i hi (by omega)) hfr2 hC2.1 hC2.2.1)
      fun m3 ⟨h8, hout⟩ => ?_
    exact rq_epi hW8 hΓ out hbigO m3 h8 hout
  have hb : Bnd W (initMem inp) := by
    refine ⟨hW8, fun a => ?_⟩
    rcases a with _ | b
    · exact hwl _ (by simp [initMem]; omega)
    · show wordLen (inp.getD b 0) ≤ W
      rcases Nat.lt_or_ge b inp.length with hb | hb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        exact hwl _ (hinp _ (List.getElem_mem hb))
      · rw [List.getD_eq_default _ _ hb]; exact hwl _ (by simp)
  obtain ⟨c', ⟨h0, hq⟩, ho, hc⟩ := hR.toProgram hb
  exact ⟨outputOf_eq h0 hq ▸ ho, hc⟩


theorem epiCost_mono {a b : ℕ} (h : a ≤ b) : epiCost a ≤ epiCost b := by
  unfold epiCost; have : (a - 63) * (8 + 3) ≤ (b - 63) * (8 + 3) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- The harness with a body whose output is only known to satisfy a predicate. -/
theorem harness_spec2 {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (Body : Block) (TB : ℕ)
    (inp : List ℤ) (OK : List ℤ → Prop) (Lo : ℕ) (hLo : ∀ out, OK out → out.length ≤ Lo)
    (hL : 2 ≤ inp.length) (hhead : inp.getD 0 0 = ((inp.length - 2 : ℕ) : ℤ))
    (hinp : ∀ w ∈ inp, w.natAbs ≤ Γ) (hbig : inp.length ^ 8 + 2 * inp.length + 64 ≤ Γ)
    (hbigO : 64 * Lo + 4096 ≤ Γ)
    (hbody : ∀ m₀, (∀ i < inp.length, m₀ (ad 0 i) = inp.getD i 0) →
      (∀ a, inp.length ^ 8 + 63 ≤ a → m₀ a = 0) → m₀ 1 = ((inp.length ^ 8 : ℕ) : ℤ) → m₀ 9 = 1 →
      RQ W Body m₀ (fun m => ∃ out, OK out ∧ m 8 = out.length ∧
        ∀ u < out.length, m (ad 10 u) = out.getD u 0) TB) :
    (∃ out, OK out ∧ Outputs (harness Body).toProgram blankTape inp out) ∧
      CostWithin (harness Body).toProgram blankTape inp
        ((200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost Lo))) * κ W : ℕ) := by
  have hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := fun v hv => wordLen_le_of_natAbs_le hΓ hv
  have hX : 64 + 16 * inp.length + 16 ≤ inp.length ^ 8 := by
    have h1 : inp.length * 2 ^ 7 ≤ inp.length ^ 8 := by
      rw [show inp.length ^ 8 = inp.length * inp.length ^ 7 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 7)
    omega
  have hR : RQ W (harness Body) (initMem inp)
      (fun m => ∃ out, OK out ∧ m 0 = out.length ∧ ∀ i < out.length, m (i + 1) = out.getD i 0)
      (200 + ((inp.length * (11 + 3) + 1) + (TB + epiCost Lo))) := by
    refine RQ.seq (rq_pro hW8 hΓ inp hL hhead (by omega)) fun m1 ⟨⟨hC, h5, h9⟩, hfr⟩ => ?_
    refine RQ.seq (RQ.ofHT (ht_copyIn hW8 hΓ _ inp hX (by omega)) ⟨⟨hC, hfr⟩, h5, h9⟩)
      fun m2 ⟨hC2, hfr2⟩ => ?_
    refine RQ.seq (hbody m2 (fun i hi => hC2.2.2.1 i hi (by omega)) hfr2 hC2.1 hC2.2.1)
      fun m3 ⟨out, hok, h8, hout⟩ => ?_
    have hlo := hLo out hok
    exact (rq_epi hW8 hΓ out (by omega) m3 h8 hout).mono (fun m h => ⟨out, hok, h⟩)
      (epiCost_mono hlo)
  have hb : Bnd W (initMem inp) := by
    refine ⟨hW8, fun a => ?_⟩
    rcases a with _ | b
    · exact hwl _ (by simp [initMem]; omega)
    · show wordLen (inp.getD b 0) ≤ W
      rcases Nat.lt_or_ge b inp.length with hb | hb
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
        exact hwl _ (hinp _ (List.getElem_mem hb))
      · rw [List.getD_eq_default _ _ hb]; exact hwl _ (by simp)
  obtain ⟨c', ⟨out, hok, h0, hq⟩, ho, hc⟩ := hR.toProgram hb
  exact ⟨⟨out, hok, outputOf_eq h0 hq ▸ ho⟩, hc⟩

end SubsetSumPartialMatch.SubsetSum.PRE


