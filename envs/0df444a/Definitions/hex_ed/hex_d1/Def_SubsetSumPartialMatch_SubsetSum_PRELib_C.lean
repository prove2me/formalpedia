-- Prove2me | Definitions.hex_ed.hex_d1.Def_SubsetSumPartialMatch_SubsetSum_PRELib_C
-- name    : SubsetSumPartialMatch_SubsetSum_PRELib_C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:26:56.983403+00:00
-- url     : https://prove2.me/theorems/edd18f51-52b6-4ce8-b1c1-cf2a654fc27f
-- title:
--   PRE library C: the phases of the deterministic preprocessing program of Theorem 2.2
-- statement:
--   Supporting library for the deterministic preprocessing step of Theorem 2.2 (pp. 10-11, [AKKN16, Lemma 3.2]). It contains the phases of the preprocessing program with their specifications: parsing and computing $D=|\tau|+\sum|z_i|$; the list of the $N_{\rm sum}$ distinct prefix sums over $[0,n'/3)$; the exact integer test of $N_{\rm sum}>2^{(1-2\xi/3)n'/3}$; the many-sums output; and the few-sums meet-in-the-middle with left block $[0,t)$, $t=2m-\lfloor\log_4 N_{\rm sum}\rfloor$, and right block $[t,n')$.
-- source:
--   Subset Sum via Partial Match, proof of Theorem 2.2, pp. 10-11 (few-sums case: [AKKN16, Lemma 3.2])

import Definitions.hex_5c.hex_3f.Def_SubsetSumPartialMatch_SubsetSum_PRELib_B


/-!
# PRE part G: the body of the preprocessing program
-/

namespace SubsetSumPartialMatch.SubsetSum.PRE
open SubsetSumPartialMatch.SubsetSum

/-! ## Reading and writing at constant indices -/

theorem rdc_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {d j r : ℕ} (hd : d < 62)
    (hr : r < 62) (hj : j < 16) (hdr : d ≠ r) (i : ℕ) (hiΓ : 16 * i + 100 ≤ Γ) (m : Mem) :
    OKs W ([.const r (i : ℤ)] ++ rd d j r) m ∧
      mexecs ([.const r (i : ℤ)] ++ rd d j r) m d = m (ad j i) ∧
      mexecs ([.const r (i : ℤ)] ++ rd d j r) m r = i ∧
      Fr [d, r, 62, 63] [] m (mexecs ([.const r (i : ℤ)] ++ rd d j r) m) := by
  have h1 : mexecs [.const r (i : ℤ)] m = Function.update m r (i : ℤ) := rfl
  have hr0 : (0 : ℤ) ≤ Function.update m r (i : ℤ) r := by simp
  obtain ⟨e, f⟩ := rd_spec (v := d) (j := j) (i := r) hd hr _ hr0
  simp only [Function.update_self, Int.toNat_natCast] at e
  rw [Function.update_of_ne (by have := ad_ge j i; omega)] at e
  have ok0 : OKs W [.const r (i : ℤ)] m := by
    simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by omega, wl_nat hΓ (by omega)⟩
  rw [mexecs_append, h1, OKs_append, h1]
  refine ⟨⟨ok0, OKs_rd hd hr hj _ hW8 hr0 (by simp; exact wl_nat hΓ (by unfold ad; omega))⟩, e, ?_, ?_⟩
  · rw [fr_nil_reg f (by simp; omega)]; simp
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [fr_nil_reg f (by simp [ha.1, ha.2.2.1, ha.2.2.2]), Function.update_of_ne ha.2.1]

theorem wrc_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {j r s : ℕ} (hr : r < 62)
    (hs : s < 62) (hj : j < 16) (hrs : r ≠ s) (i : ℕ) (hiΓ : 16 * i + 100 ≤ Γ) (m : Mem)
    (hv : s ≠ r → True) :
    OKs W ([.const r (i : ℤ)] ++ wr j r s) m ∧
      mexecs ([.const r (i : ℤ)] ++ wr j r s) m (ad j i) = m s ∧
      (∀ a, a ≠ r → a ≠ 62 → a ≠ 63 → a ≠ ad j i → mexecs ([.const r (i : ℤ)] ++ wr j r s) m a = m a) := by
  have h1 : mexecs [.const r (i : ℤ)] m = Function.update m r (i : ℤ) := rfl
  have hr0 : (0 : ℤ) ≤ Function.update m r (i : ℤ) r := by simp
  obtain ⟨e, f⟩ := wr_spec (j := j) (i := r) (v := s) hs hr _ hr0
  simp only [Function.update_self, Int.toNat_natCast] at e f
  rw [Function.update_of_ne (Ne.symm hrs)] at e
  have ok0 : OKs W [.const r (i : ℤ)] m := by
    simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by omega, wl_nat hΓ (by omega)⟩
  rw [mexecs_append, h1, OKs_append, h1]
  refine ⟨⟨ok0, OKs_wr hs hr hj _ hW8 hr0 (by simp; exact wl_nat hΓ (by unfold ad; omega))⟩, e, ?_⟩
  intro a h1 h2 h3 h4
  rw [f a h2 h3 h4, Function.update_of_ne h1]


/-! ## Persistent registers -/

def Base (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X mm : ℕ) (m : Mem) : Prop :=
  m 9 = 1 ∧ m 15 = n ∧ m 16 = τ ∧ m 17 = D ∧ m 18 = X + D ∧ m 19 = mm ∧
    ∀ i < n, m (ad 0 (i + 2)) = zz i

theorem Base.fr {n : ℕ} {zz : ℕ → ℤ} {τ D : ℤ} {X mm : ℕ} {m m' : Mem}
    (h : Base n zz τ D X mm m) {rs js : List ℕ} (hF : Fr rs js m m')
    (hrs : ∀ r ∈ rs, r < 64 ∧ r ≠ 9 ∧ (r < 15 ∨ 19 < r))
    (hjs : ∀ j ∈ js, j ≠ 0 ∧ j < 16) : Base n zz τ D X mm m' := by
  obtain ⟨h9, h15, h16, h17, h18, h19, h0⟩ := h
  have hr : ∀ r, r < 64 → (r = 9 ∨ (15 ≤ r ∧ r ≤ 19)) → m' r = m r := fun r h1 h2 =>
    hF.reg h1 (fun hm => by have := hrs r hm; omega)
  refine ⟨by rw [hr 9 (by norm_num) (by omega), h9], by rw [hr 15 (by norm_num) (by omega), h15],
    by rw [hr 16 (by norm_num) (by omega), h16], by rw [hr 17 (by norm_num) (by omega), h17],
    by rw [hr 18 (by norm_num) (by omega), h18], by rw [hr 19 (by norm_num) (by omega), h19],
    fun i hi => ?_⟩
  rw [hF _ (fun hm => by have := hrs _ hm; have := ad_ge 0 (i + 2); omega) (fun j hj i' => by
    have := hjs j hj; rw [ne_eq, ad_eq_ad (by norm_num) this.2]; omega), h0 i hi]

/-! ## Part 1: parse, `D`, `m`, and the initial left list -/

def parseSeg : List Instr :=
  ([.const 60 0] ++ rd 15 0 60) ++ (([.const 60 1] ++ rd 16 0 60) ++
    [.const 54 0, .const 57 0, .const 58 0, .add 58 58 15])

theorem parseSeg_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n : ℕ} {τ : ℤ}
    (hnΓ : 16 * n + 200 ≤ Γ) (m : Mem) (h0 : m (ad 0 0) = n) (h1 : m (ad 0 1) = τ) :
    OKs W parseSeg m ∧ mexecs parseSeg m 15 = n ∧ mexecs parseSeg m 16 = τ ∧
      mexecs parseSeg m 54 = 0 ∧ mexecs parseSeg m 57 = 0 ∧ mexecs parseSeg m 58 = n ∧
      Fr [15, 16, 54, 57, 58, 60, 62, 63] [] m (mexecs parseSeg m) := by
  obtain ⟨ok1, e1, -, f1⟩ := rdc_spec hW8 hΓ (d := 15) (j := 0) (r := 60) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (by omega) m
  set m1 := mexecs ([.const 60 (0 : ℕ)] ++ rd 15 0 60) m with hm1
  obtain ⟨ok2, e2, -, f2⟩ := rdc_spec hW8 hΓ (d := 16) (j := 0) (r := 60) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 (by omega) m1
  set m2 := mexecs ([.const 60 (1 : ℕ)] ++ rd 16 0 60) m1 with hm2
  have a1 : ∀ a, 64 ≤ a → m1 a = m a := fun a ha => fr_nil_reg f1 (by simp; omega)
  rw [a1 _ (ad_ge _ _), h1] at e2
  rw [h0] at e1
  have g15 : m2 15 = n := by rw [fr_nil_reg f2 (by simp), e1]
  have hseg : parseSeg = ([.const 60 (0 : ℕ)] ++ rd 15 0 60) ++ (([.const 60 (1 : ℕ)] ++ rd 16 0 60) ++
      [.const 54 0, .const 57 0, .const 58 0, .add 58 58 15]) := by simp [parseSeg]
  have hfin : mexecs parseSeg m = mexecs [.const 54 0, .const 57 0, .const 58 0, .add 58 58 15] m2 := by
    rw [hseg, mexecs_append, mexecs_append]
  have e3 : mexecs [.const 54 0, .const 57 0, .const 58 0, .add 58 58 15] m2 =
      Function.update (Function.update (Function.update (Function.update m2 54 0) 57 0) 58 0) 58
        (0 + n) := by
    simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, g15]
  rw [hfin, e3]
  refine ⟨?_, by simp (disch := omega) only [Function.update_of_ne]; exact g15,
    by simp (disch := omega) only [Function.update_of_ne]; exact e2,
    by simp (disch := omega) only [Function.update_self, Function.update_of_ne],
    by simp (disch := omega) only [Function.update_self, Function.update_of_ne],
    by simp, ?_⟩
  · rw [hseg]
    refine (OKs_append _ _ _ _).2 ⟨ok1, (OKs_append _ _ _ _).2 ⟨ok2, ?_⟩⟩
    show OKs W [.const 54 0, .const 57 0, .const 58 0, .add 58 58 15] m2
    simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, g15]
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      by simpa using wl_nat (v := n) hΓ (by omega)⟩
  · intro a ha _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [Function.update_of_ne ha.2.2.2.2.1, Function.update_of_ne ha.2.2.2.2.1,
      Function.update_of_ne ha.2.2.2.1, Function.update_of_ne ha.2.2.1,
      fr_nil_reg f2 (by simp [ha.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2]),
      fr_nil_reg f1 (by simp [ha.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2])]


def absTau : Block :=
  Block.ite 16 (Block.straight [.const 17 0, .add 17 17 16]) (Block.straight [.const 17 0, .sub 17 17 16])

theorem absTau_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {τ : ℤ} (hτ : |τ| ≤ Γ)
    (m : Mem) (h16 : m 16 = τ) :
    RQ W absTau m (fun m' => m' 17 = |τ| ∧ Fr [17] [] m m') 3 := by
  refine RQ.ite (by norm_num) (fun hp => RQ.str ?_ ?_ le_rfl) (fun hn => RQ.str ?_ ?_ le_rfl)
  · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h16]
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      wl_of hΓ (by simpa using hτ)⟩
  · rw [h16] at hp
    simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h16]
    refine ⟨by rw [abs_of_pos hp]; ring, fun a ha _ => ?_⟩
    simp at ha; rw [Function.update_of_ne ha, Function.update_of_ne ha]
  · simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h16]
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      wl_of hΓ (by rw [abs_le] at hτ ⊢; constructor <;> linarith)⟩
  · rw [h16] at hn
    simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h16]
    refine ⟨by rw [abs_of_nonpos hn]; ring, fun a ha _ => ?_⟩
    simp at ha; rw [Function.update_of_ne ha, Function.update_of_ne ha]

def setup1 : List Instr :=
  [.add 17 17 57, .add 18 1 17, .const 60 5, .add 19 15 60, .const 60 6, .div 19 19 60,
    .add 19 19 19, .const 61 0]

def setup4 : List Instr := [.const 60 0, .add 61 9 60] ++ wr 3 18 61

def setup5 : List Instr := [.const 24 1, .const 20 0, .const 23 1, .const 22 0, .add 22 22 19]

def setupSeg : List Instr :=
  setup1 ++ (([.const 60 (0 : ℕ)] ++ wr 1 60 61) ++ (([.const 60 (0 : ℕ)] ++ wr 2 60 61) ++
    (setup4 ++ setup5)))

theorem setup_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X : ℕ} {τ Zb : ℤ}
    (hZb : 0 ≤ Zb) (hbig : 16 * (X + 2 * (|τ| + Zb)) + 16 * n + 300 ≤ Γ) (m : Mem)
    (h17 : m 17 = |τ|) (h57 : m 57 = Zb) (h1 : m 1 = X) (h9 : m 9 = 1) (h15 : m 15 = n) :
    OKs W setupSeg m ∧
      (let m' := mexecs setupSeg m
       m' 9 = 1 ∧ m' 15 = n ∧ m' 17 = |τ| + Zb ∧ m' 18 = X + (|τ| + Zb) ∧
       m' 19 = ((2 * ((n + 5) / 6) : ℕ) : ℤ) ∧ m' 20 = 0 ∧ m' 22 = ((2 * ((n + 5) / 6) : ℕ) : ℤ) ∧
       m' 23 = 1 ∧ m' 24 = 1 ∧ m' (ad 1 0) = 0 ∧ m' (ad 2 0) = 0 ∧
       m' (ad 3 (X + (|τ| + Zb)).toNat) = 1 ∧
       (∀ a, a ∉ [17, 18, 19, 20, 22, 23, 24, 60, 61, 62, 63] → a ≠ ad 1 0 → a ≠ ad 2 0 →
         a ≠ ad 3 (X + (|τ| + Zb)).toNat → m' a = m a)) := by
  have hτ0 := abs_nonneg τ
  set D := |τ| + Zb with hD
  set mm := 2 * ((n + 5) / 6) with hmm
  have hmmn : mm ≤ n + 5 := by omega
  -- part 1: registers
  have e1 : mexecs setup1 m = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update m 17 D) 18 (X + D)) 60 5)
        19 ((n : ℤ) + 5)) 60 6) 19 (((n : ℤ) + 5) / 6)) 19 (((n : ℤ) + 5) / 6 + ((n : ℤ) + 5) / 6))
        61 0 := by
    simp (disch := omega) only [setup1, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h17, h57, h1, h15]
    rfl
  have ok1 : OKs W setup1 m := by
    simp (disch := omega) only [setup1, OKs_cons, OKs_nil, IOK, mexec, and_true,
      Function.update_self, Function.update_of_ne, h17, h57, h1, h15]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      ⟨by norm_num, wl_nat (v := 5) hΓ (by omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      ⟨by norm_num, wl_nat (v := 6) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      by norm_num, wl_nat (v := 0) hΓ (by omega)⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, mexecs setup1 m = m1 := ⟨_, rfl⟩
  rw [hm1] at e1
  have g1 : ∀ a, a ∉ [17, 18, 19, 60, 61] → m1 a = m a := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    rw [e1]; simp (disch := omega) only [Function.update_of_ne]
  have g1_18 : m1 18 = X + D := by rw [e1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have g1_19 : m1 19 = mm := by
    rw [e1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]; rw [hmm]; push_cast; omega
  have g1_61 : m1 61 = 0 := by rw [e1]; simp
  have g1_17 : m1 17 = D := by rw [e1]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  -- part 2, 3: the two list cells
  obtain ⟨ok2, e2, f2⟩ := wrc_spec hW8 hΓ (j := 1) (r := 60) (s := 61) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (by omega) m1 (fun _ => trivial)
  obtain ⟨m2, hm2⟩ : ∃ m2, mexecs ([.const 60 (0 : ℕ)] ++ wr 1 60 61) m1 = m2 := ⟨_, rfl⟩
  rw [hm2, g1_61] at e2; rw [hm2] at f2
  have g2_61 : m2 61 = 0 := by rw [f2 61 (by norm_num) (by norm_num) (by norm_num) (by unfold ad; omega), g1_61]
  obtain ⟨ok3, e3, f3⟩ := wrc_spec hW8 hΓ (j := 2) (r := 60) (s := 61) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (by omega) m2 (fun _ => trivial)
  obtain ⟨m3, hm3⟩ : ∃ m3, mexecs ([.const 60 (0 : ℕ)] ++ wr 2 60 61) m2 = m3 := ⟨_, rfl⟩
  rw [hm3, g2_61] at e3; rw [hm3] at f3
  have g3 : ∀ a, a ≠ 60 → a ≠ 62 → a ≠ 63 → a ≠ ad 1 0 → a ≠ ad 2 0 → m3 a = m1 a := fun a h1 h2 h3 h4 h5 => by
    rw [f3 a h1 h2 h3 h5, f2 a h1 h2 h3 h4]
  have hr3 : ∀ a, a < 60 → m3 a = m1 a := fun a ha =>
    g3 a (by omega) (by omega) (by omega) (by unfold ad; omega) (by unfold ad; omega)
  -- part 4: the table cell
  have hDp0 : (0 : ℤ) ≤ X + D := by positivity
  have e4a : mexecs [.const 60 0, .add 61 9 60] m3 = Function.update (Function.update m3 60 0) 61 1 := by
    simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, hr3 9 (by norm_num), g1 9 (by simp), h9]; norm_num
  obtain ⟨m4a, hm4a⟩ : ∃ m4a, Function.update (Function.update m3 60 0) 61 1 = m4a := ⟨_, rfl⟩
  have g4a18 : m4a 18 = X + D := by
    rw [← hm4a, Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), hr3 18 (by norm_num), g1_18]
  obtain ⟨e4, f4⟩ := wr_spec (j := 3) (i := 18) (v := 61) (by norm_num) (by norm_num) m4a (by rw [g4a18]; exact hDp0)
  have ok4b := OKs_wr (j := 3) (i := 18) (v := 61) (by norm_num) (by norm_num) (by norm_num) m4a hW8
    (by rw [g4a18]; exact hDp0) (by rw [g4a18]; exact wl_nat hΓ (by unfold ad; omega))
  rw [g4a18] at e4 f4
  obtain ⟨m4, hm4⟩ : ∃ m4, mexecs (wr 3 18 61) m4a = m4 := ⟨_, rfl⟩
  rw [hm4] at e4 f4
  rw [← hm4a, Function.update_self] at e4
  have g4 : ∀ a, a ≠ 60 → a ≠ 61 → a ≠ 62 → a ≠ 63 → a ≠ ad 3 (X + D).toNat → m4 a = m3 a := by
    intro a h1 h2 h3 h4 h5; rw [f4 a h3 h4 h5, ← hm4a, Function.update_of_ne h2, Function.update_of_ne h1]
  have hr4 : ∀ a, a < 60 → m4 a = m1 a := fun a ha => by
    rw [g4 a (by omega) (by omega) (by omega) (by omega) (by have := ad_ge 3 (X + D).toNat; omega), hr3 a ha]
  have ok4 : OKs W setup4 m3 := by
    rw [setup4, OKs_append, e4a, hm4a]
    refine ⟨?_, ok4b⟩
    simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, hr3 9 (by norm_num), g1 9 (by simp), h9]
    exact ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      wl_nat (v := 1) hΓ (by omega)⟩
  have hm4' : mexecs setup4 m3 = m4 := by rw [setup4, mexecs_append, e4a, hm4a, hm4]
  -- part 5
  have e5 : mexecs setup5 m4 = Function.update (Function.update (Function.update (Function.update
      (Function.update m4 24 1) 20 0) 23 1) 22 0) 22 (0 + mm) := by
    simp (disch := omega) only [setup5, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, hr4 19 (by norm_num), g1_19]
  have ok5 : OKs W setup5 m4 := by
    simp (disch := omega) only [setup5, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, hr4 19 (by norm_num), g1_19]
    exact ⟨⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := mm) hΓ (by omega)⟩
  have hfin : mexecs setupSeg m = mexecs setup5 m4 := by
    rw [setupSeg, mexecs_append, mexecs_append, mexecs_append, mexecs_append, hm1, hm2, hm3, hm4']
  refine ⟨?_, ?_⟩
  · rw [setupSeg]
    refine (OKs_append _ _ _ _).2 ⟨ok1, ?_⟩
    rw [hm1]
    refine (OKs_append _ _ _ _).2 ⟨ok2, ?_⟩
    rw [hm2]
    refine (OKs_append _ _ _ _).2 ⟨ok3, ?_⟩
    rw [hm3]
    refine (OKs_append _ _ _ _).2 ⟨ok4, ?_⟩
    rw [hm4']; exact ok5
  · simp only
    rw [hfin, e5]
    have hu : ∀ a, a ≠ 20 → a ≠ 22 → a ≠ 23 → a ≠ 24 → Function.update (Function.update
        (Function.update (Function.update (Function.update m4 24 1) 20 0) 23 1) 22 0) 22 (0 + (mm : ℤ)) a
        = m4 a := fun a h1 h2 h3 h4 => by
      rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h1, Function.update_of_ne h4]
    have had : ∀ j i, j < 16 → ad j i ≠ 20 ∧ ad j i ≠ 22 ∧ ad j i ≠ 23 ∧ ad j i ≠ 24 ∧ ad j i ≠ 60 ∧
        ad j i ≠ 61 ∧ ad j i ≠ 62 ∧ ad j i ≠ 63 := fun j i _ => by have := ad_ge j i; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · rw [hu 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr4 9 (by norm_num), g1 9 (by simp), h9]
    · rw [hu 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr4 15 (by norm_num), g1 15 (by simp), h15]
    · rw [hu 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr4 17 (by norm_num), g1_17]
    · rw [hu 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr4 18 (by norm_num), g1_18]
    · rw [hu 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num), hr4 19 (by norm_num), g1_19]
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := had 1 0 (by norm_num)
      rw [hu _ a1 a2 a3 a4, g4 _ a5 a6 a7 a8 (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega),
        f3 _ a5 a7 a8 (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), e2]
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := had 2 0 (by norm_num)
      rw [hu _ a1 a2 a3 a4, g4 _ a5 a6 a7 a8 (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), e3]
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := had 3 (X + D).toNat (by norm_num)
      rw [hu _ a1 a2 a3 a4, e4]
    · intro a ha h1 h2 h3
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
      rw [hu a ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.1,
        g4 a ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2 h3,
        g3 a ha.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.2.2.2 h1 h2,
        g1 a (by simp; omega)]


def P1 : Block :=
  (Block.straight parseSeg).seq ((forLoop 58 9 absBody).seq (absTau.seq (Block.straight setupSeg)))

def T1 (n : ℕ) : ℕ := parseSeg.length + ((n * (12 + 3) + 1) + ((2 + 1) + setupSeg.length))

/-- The state after part 1. -/
def S1 (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X : ℕ) (m : Mem) : Prop :=
  Base n zz τ D X (2 * ((n + 5) / 6)) m ∧ m 20 = 0 ∧ m 22 = ((2 * ((n + 5) / 6) : ℕ) : ℤ) ∧
    m 23 = 1 ∧ m 24 = 1 ∧ LRep 1 2 [(0, 0)] m ∧ TRep 3 X (X + D) [(0, 0)] m ∧
    (∀ k, X ≤ k → m (ad 6 k) = 0)

theorem p1_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X : ℕ} {τ : ℤ} {zz : ℕ → ℤ}
    (hnΓ : 16 * n + 200 ≤ Γ) (hsum : ∑ j ∈ Finset.range n, |zz j| ≤ Γ) (hτ : |τ| ≤ Γ)
    (hbig : 16 * (X + 2 * (|τ| + ∑ j ∈ Finset.range n, |zz j|)) + 16 * n + 300 ≤ Γ)
    (m : Mem) (h0 : m (ad 0 0) = n) (h1 : m (ad 0 1) = τ) (hzz : ∀ i < n, m (ad 0 (i + 2)) = zz i)
    (hfresh : ∀ a, X + 63 ≤ a → m a = 0) (h1X : m 1 = X) (h9 : m 9 = 1) :
    RQ W P1 m (S1 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X) (T1 n) := by
  obtain ⟨okP, e15, e16, e54, e57, e58, fP⟩ := parseSeg_spec hW8 hΓ hnΓ m h0 h1
  set Zb := ∑ j ∈ Finset.range n, |zz j| with hZb
  have hZb0 : 0 ≤ Zb := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine RQ.seq (RQ.str okP (Q := fun m' => m' = mexecs parseSeg m) rfl le_rfl) ?_
  intro mP hmP
  have pA : ∀ a, 64 ≤ a → mP a = m a := fun a ha => by rw [hmP]; exact fr_nil_reg fP (by simp <;> omega)
  have p9 : mP 9 = 1 := by rw [hmP, fr_nil_reg fP (by simp), h9]
  have p1 : mP 1 = X := by rw [hmP, fr_nil_reg fP (by simp), h1X]
  rw [← hmP] at e15 e16 e54 e57 e58
  refine RQ.seq (abs_loop hW8 hΓ hsum hnΓ (mP := mP) (fun i hi => by rw [pA _ (ad_ge _ _), hzz i hi])
    e54 e57 e58 p9) ?_
  intro mA ⟨⟨a54, a57, aF⟩, a58, a9⟩
  have aR : ∀ a, a ∉ [53, 54, 55, 56, 57, 58, 62, 63] → mA a = mP a := fun a ha => fr_nil_reg aF ha
  refine RQ.seq (absTau_spec hW8 hΓ hτ mA (by rw [aR 16 (by simp), e16])) ?_
  intro mT ⟨t17, tF⟩
  have tR : ∀ a, a ≠ 17 → mT a = mA a := fun a ha => fr_nil_reg tF (by simpa using ha)
  have hT57 : mT 57 = Zb := by rw [tR 57 (by norm_num), a57]
  have hT1 : mT 1 = X := by rw [tR 1 (by norm_num), aR 1 (by simp), p1]
  have hT9 : mT 9 = 1 := by rw [tR 9 (by norm_num), a9]
  have hT15 : mT 15 = n := by rw [tR 15 (by norm_num), aR 15 (by simp), e15]
  have hTA : ∀ a, 64 ≤ a → mT a = m a := fun a ha => by
    rw [tR a (by omega), aR a (by simp <;> omega), pA a ha]
  obtain ⟨okS, s9, s15, s17, s18, s19, s20, s22, s23, s24, s10, s20', s3, sF⟩ :=
    setup_spec hW8 hΓ hZb0 hbig mT t17 hT57 hT1 hT9 hT15
  refine RQ.str okS ?_ le_rfl
  have hDp0 : (0 : ℤ) ≤ X + (|τ| + Zb) := by positivity
  have hsA : ∀ j k, j ≠ 1 → j ≠ 2 → j ≠ 3 → j < 16 →
      mexecs setupSeg mT (ad j k) = m (ad j k) := fun j k h1 h2 h3 hj => by
    have := ad_ge j k
    rw [sF _ (by simp <;> omega) (by rw [ne_eq, ad_eq_ad hj (by norm_num)]; omega)
      (by rw [ne_eq, ad_eq_ad hj (by norm_num)]; omega)
      (by rw [ne_eq, ad_eq_ad hj (by norm_num)]; omega), hTA _ this]
  refine ⟨⟨s9, s15, ?_, s17, s18, s19, fun i hi => by
      rw [hsA 0 (i + 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hzz i hi]⟩,
    s20, s22, s23, s24, ?_, ?_, ?_⟩
  · rw [sF 16 (by simp) (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega),
      tR 16 (by norm_num), aR 16 (by simp), e16]
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact ⟨s10, s20'⟩
  · refine ⟨fun e he => ?_, fun k hk hne => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp only [zero_add]; rw [s3]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, zero_add] at hne
      have := ad_ge 3 k
      rw [sF _ (by simp <;> omega) (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), hTA _ this]
      exact hfresh _ (by unfold ad; omega)
  · intro k hk
    rw [hsA 6 k (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hfresh _ (by unfold ad; omega)


/-! ## Size assumptions -/

structure Big (Γ n q X : ℕ) (D : ℤ) : Prop where
  D0 : 0 ≤ D
  b1 : 16 * ((X : ℤ) + 2 * D) + 16 * n + 300 ≤ Γ
  b2 : 2 ^ (3 * q * (2 * ((n + 5) / 6)) + 3 * (2 * ((n + 5) / 6)) + 10) ≤ Γ
  b3 : (2 : ℤ) ^ (2 * ((n + 5) / 6) + 2) * (D + 1) ≤ Γ
  bq : 3 * q ≤ Γ

theorem Big.pow_le {Γ n q X : ℕ} {D : ℤ} (h : Big Γ n q X D) {k : ℕ}
    (hk : k ≤ 3 * q * (2 * ((n + 5) / 6)) + 3 * (2 * ((n + 5) / 6)) + 10) : 2 ^ k ≤ Γ :=
  (Nat.pow_le_pow_right (by norm_num) hk).trans h.b2

theorem Big.n_le {Γ n q X : ℕ} {D : ℤ} (h : Big Γ n q X D) : 16 * n + 300 ≤ Γ := by
  have := h.b1; have := h.D0; omega

theorem abs_sum_le_Zb {zz : ℕ → ℤ} {n : ℕ} (hzz0 : ∀ j, n ≤ j → zz j = 0) (S : Finset ℕ) :
    |∑ j ∈ S, zz j| ≤ ∑ j ∈ Finset.range n, |zz j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not S (· < n)]
  rw [Finset.sum_eq_zero (s := S.filter (fun j => ¬ j < n)) (fun j hj => by
    simp only [Finset.mem_filter] at hj; rw [hzz0 j (by omega), abs_zero]), add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp at hj ⊢; exact hj.2)
    (fun _ _ _ => abs_nonneg _)

/-- The state after extending the left list up to `i`. -/
def SLi (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X i : ℕ) (m : Mem) : Prop :=
  Base n zz τ D X (2 * ((n + 5) / 6)) m ∧ m 20 = (i : ℤ) ∧ m 23 = 2 ^ i ∧
    (∃ L, Good zz 0 i L ∧ m 24 = L.length ∧ LRep 1 2 L m ∧ TRep 3 X (X + D) L m) ∧
    (∀ k, X ≤ k → m (ad 6 k) = 0)

/-- The state after the first extension (the left list of the prefix `[0, m)`). -/
def S2 (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X : ℕ) (m : Mem) : Prop :=
  SLi n zz τ D X (2 * ((n + 5) / 6)) m

def T2 (n : ℕ) : ℕ := (2 * ((n + 5) / 6)) * (43 * 2 ^ (2 * ((n + 5) / 6)) + 20 + 3) + 1

theorem ext1_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) {m : Mem}
    (h : S1 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X m) :
    RQ W (extBlock 1 2 3) m (S2 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X) (T2 n) := by
  obtain ⟨hBase, h20, h22, h23, h24, hL, hT, h6⟩ := h
  set mm := 2 * ((n + 5) / 6) with hmm
  set D := |τ| + ∑ j ∈ Finset.range n, |zz j| with hD
  have hZD : ∑ j ∈ Finset.range n, |zz j| ≤ D := by rw [hD]; linarith [abs_nonneg τ]
  have hb1 := hB.b1
  have hD0 := hB.D0
  have hmmn : mm ≤ n + 5 := by omega
  have hP : 2 ^ mm ≤ Γ := hB.pow_le (by omega)
  have hP5 : 2 ^ (mm + 5) ≤ Γ := hB.pow_le (by omega)
  have hnG := hB.n_le
  refine (ext_spec hW8 hΓ (jS := 1) (jM := 2) (jT := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (X := X) (Dp := X + D) (zz := zz) (lo := 0) (i0 := 0) (hi := mm) (n := n) (Cmax := 2 ^ mm)
    le_rfl ?_ ?_ ?_ (by omega) hP (by omega) hBase.2.1 hBase.2.2.2.2.1 hBase.1 hBase.2.2.2.2.2.2 hzz0
    (by simpa using h20) (by simpa using h23) (by simpa using h22)
    ⟨[(0, 0)], good_init zz 0, by simpa using h24, hL, hT⟩).mono ?_ (by simp [T2, hmm])
  · intro e he
    have h1 := he.sum_le (abs_sum_le_Zb hzz0)
    have h2 := he.mask_lt
    have h3 := he.mask_nonneg
    rw [abs_le] at h1
    have : (2 : ℤ) ^ mm ≤ Γ := by exact_mod_cast hP
    refine ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith, by linarith⟩
  · simpa using SS_card_le zz 0 mm
  · have h10 : 2 ^ (mm + 10) ≤ Γ := hB.pow_le (by omega)
    have : 2 ^ (mm + 10) = 1024 * 2 ^ mm := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ mm := Nat.one_le_two_pow
    omega
  · intro m' ⟨⟨g20, g23, ⟨L, hG, g24, gL, gT⟩, gF⟩, _, _⟩
    refine ⟨hBase.fr gF (fun r hr => by simp [outerRegs] at hr; omega) (fun j hj => by simp at hj; omega),
      by rw [g20, Nat.zero_add, Nat.sub_zero], by rw [g23, Nat.zero_add, Nat.sub_zero],
      ⟨L, by rwa [Nat.zero_add, Nat.sub_zero] at hG, g24, gL, gT⟩, fun k hk => ?_⟩
    rw [gF _ (by have := ad_ge 6 k; simp [outerRegs] <;> omega) (fun j hj i => by
      simp at hj; rw [ne_eq, ad_eq_ad (by norm_num) (by omega)]; omega), h6 k hk]


/-! ## Frames of register-only segments -/

def regDst : Instr → Option ℕ
  | .const d _ => some d
  | .add d _ _ => some d
  | .sub d _ _ => some d
  | .mul d _ _ => some d
  | .div d _ _ => some d
  | .mod d _ _ => some d
  | .load d _ => some d
  | _ => none

theorem fr_regs (rs : List ℕ) : ∀ (is : List Instr) (m : Mem),
    (∀ i ∈ is, ∃ d ∈ rs, regDst i = some d) → Fr rs [] m (mexecs is m)
  | [], m, _ => Fr.refl _ _ _
  | i :: is, m, h => by
    obtain ⟨d, hd, hi⟩ := h i (by simp)
    have h1 : Fr rs [] m (mexec i m) := by
      cases i <;> simp [regDst] at hi <;> subst hi <;> exact Fr.upd_reg hd _
    exact h1.trans (fr_regs rs is _ (fun j hj => h j (by simp [hj])))

theorem S2.fr {n : ℕ} {zz : ℕ → ℤ} {τ D : ℤ} {X : ℕ} {m m' : Mem} (h : S2 n zz τ D X m)
    {rs : List ℕ} (hF : Fr rs [] m m')
    (hrs : ∀ r ∈ rs, r < 64 ∧ r ≠ 9 ∧ (r < 15 ∨ 24 < r ∨ r = 21 ∨ r = 22)) : S2 n zz τ D X m' := by
  obtain ⟨hB, h20, h23, ⟨L, hG, h24, hL, hT⟩, h6⟩ := h
  have hr : ∀ r, r < 64 → (r = 9 ∨ (15 ≤ r ∧ r ≤ 20) ∨ r = 23 ∨ r = 24) → m' r = m r := fun r h1 h2 =>
    hF.reg h1 (fun hm => by have := hrs r hm; omega)
  have hA : ∀ a, 64 ≤ a → m' a = m a := fun a ha => fr_nil_reg hF (fun hm => by have := hrs a hm; omega)
  refine ⟨hB.fr hF (fun r hr => by have := hrs r hr; omega) (by simp), by rw [hr 20 (by norm_num) (by omega), h20],
    by rw [hr 23 (by norm_num) (by omega), h23], ⟨L, hG, by rw [hr 24 (by norm_num) (by omega), h24],
    hL.congr fun k _ => ⟨hA _ (ad_ge _ _), hA _ (ad_ge _ _)⟩, hT.congr fun k => hA _ (ad_ge _ _)⟩,
    fun k hk => by rw [hA _ (ad_ge _ _), h6 k hk]⟩

theorem S2.N {n : ℕ} {zz : ℕ → ℤ} {τ D : ℤ} {X : ℕ} {m : Mem} (h : S2 n zz τ D X m) :
    m 24 = ((SS zz 0 (2 * ((n + 5) / 6))).card : ℤ) := by
  obtain ⟨_, _, _, ⟨L, hG, h24, _, _⟩, _⟩ := h
  rw [h24, good_length hG]

/-! ## The many-sums test -/

def testA (c1 : ℕ) : List Instr :=
  [.const 41 0, .add 41 41 24, .const 2 1, .const 3 2, .const 4 (c1 : ℤ), .mul 4 4 19]

def testB (c2 : ℕ) : List Instr := [.const 5 1, .const 6 0, .add 6 6 41, .const 7 (c2 : ℤ)]

def testC (N₀ : ℕ) : List Instr := [.sub 10 5 2, .const 11 (N₀ : ℤ), .sub 12 15 11, .add 12 12 9]

def TEST (c1 c2 N₀ : ℕ) : Block :=
  (Block.straight (testA c1)).seq ((forLoop 4 9 (Block.straight [.mul 2 2 3])).seq
    ((Block.straight (testB c2)).seq ((forLoop 7 9 (Block.straight [.mul 5 5 6])).seq
      (Block.straight (testC N₀)))))

def T3 (n c1 c2 : ℕ) : ℕ :=
  6 + ((c1 * (2 * ((n + 5) / 6)) * (1 + 3) + 1) + (4 + ((c2 * (1 + 3) + 1) + 4)))

/-- The state after the test. -/
def S3 (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X c1 c2 N₀ : ℕ) (m : Mem) : Prop :=
  S2 n zz τ D X m ∧ m 41 = ((SS zz 0 (2 * ((n + 5) / 6))).card : ℤ) ∧
    m 10 = ((SS zz 0 (2 * ((n + 5) / 6))).card : ℤ) ^ c2 - 2 ^ (c1 * (2 * ((n + 5) / 6))) ∧
    m 12 = (n : ℤ) - N₀ + 1

theorem card_SS_le_pow (zz : ℕ → ℤ) (mm : ℕ) : (SS zz 0 mm).card ≤ 2 ^ mm := by
  simpa using SS_card_le zz 0 mm

theorem test_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q c1 c2 N₀ : ℕ} {τ D : ℤ}
    {zz : ℕ → ℤ} (hB : Big Γ n q X D) (hc1 : c1 ≤ 3 * q) (hc2 : c2 ≤ 3 * q) (hN0 : N₀ ≤ Γ) {m : Mem}
    (h : S2 n zz τ D X m) :
    RQ W (TEST c1 c2 N₀) m (S3 n zz τ D X c1 c2 N₀) (T3 n c1 c2) := by
  set mm := 2 * ((n + 5) / 6) with hmm
  set N := (SS zz 0 mm).card with hN
  have hNle : N ≤ 2 ^ mm := card_SS_le_pow zz mm
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Finset.card_pos.2 ⟨0, Finset.mem_image.2 ⟨∅, by simp, by simp⟩⟩
  have hnG := hB.n_le
  have h24 := h.N
  have h19 : m 19 = mm := h.1.2.2.2.2.2.1
  have h9 : m 9 = 1 := h.1.1
  have h15 : m 15 = n := h.1.2.1
  have hP : 2 ^ (3 * q * mm) ≤ Γ := hB.pow_le (le_trans (Nat.le_add_right _ (3 * mm))
    (Nat.le_add_right _ 10))
  have hqm : 3 * q * mm ≤ Γ := (Nat.lt_two_pow_self).le.trans hP
  have hc1m : c1 * mm ≤ 3 * q * mm := Nat.mul_le_mul_right _ hc1
  have hNpow : ∀ j ≤ c2, N ^ j ≤ 2 ^ (3 * q * mm) := by
    intro j hj
    refine (Nat.pow_le_pow_left hNle j).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    rw [mul_comm mm j]; exact Nat.mul_le_mul_right _ (by omega)
  have hmmG : mm ≤ Γ := by omega
  have hPm : 2 ^ mm ≤ Γ := hB.pow_le (by omega)
  have hNG : N ≤ Γ := hNle.trans hPm
  have hc1G : c1 ≤ Γ := by have := hB.bq; omega
  have hc2G : c2 ≤ Γ := by have := hB.bq; omega
  have hc1mG : c1 * mm ≤ Γ := hc1m.trans hqm
  -- testA
  have okA : OKs W (testA c1) m := by
    simp (disch := omega) only [testA, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h24, h19]
    refine ⟨⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
      by simpa using wl_nat (v := N) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩,
      ⟨by norm_num, wl_nat (v := 2) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := c1) hΓ (by omega)⟩,
      by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := c1 * mm) hΓ (by omega)⟩
  refine RQ.seq (RQ.str okA (Q := fun m' => m' = mexecs (testA c1) m) rfl (by simp [testA])) ?_
  intro mA hmA
  have fA : Fr [41, 2, 3, 4] [] m mA := hmA ▸ fr_regs _ _ _ (by simp [testA, regDst])
  have a41 : mA 41 = N := by
    rw [hmA]; simp (disch := omega) only [testA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h24]; rw [zero_add]
  have a2 : mA 2 = 1 := by
    rw [hmA]; simp (disch := omega) only [testA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne]
  have a3 : mA 3 = 2 := by
    rw [hmA]; simp (disch := omega) only [testA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne]
  have a4 : mA 4 = ((c1 * mm : ℕ) : ℤ) := by
    rw [hmA]; simp (disch := omega) only [testA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h19]; push_cast; ring
  have a9 : mA 9 = 1 := by rw [fr_nil_reg fA (by simp), h9]
  refine RQ.seq (pow_loop hW8 hΓ (a := 2) (b := 3) (c := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x := 1) (y := 2)
    (K := c1 * mm) (by omega) (fun j hj => ?_) a2 a3 a4 a9) ?_
  · rw [one_mul, abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (hj.trans hc1m)).trans hP
  intro mB ⟨⟨b2, fB⟩, _, b9⟩
  have b41 : mB 41 = N := by rw [fr_nil_reg fB (by simp), a41]
  have okB : OKs W (testB c2) mB := by
    simp (disch := omega) only [testB, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, b41]
    refine ⟨⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := N) hΓ (by omega)⟩,
      by norm_num, wl_nat (v := c2) hΓ (by omega)⟩
  refine RQ.seq (RQ.str okB (Q := fun m' => m' = mexecs (testB c2) mB) rfl (by simp [testB])) ?_
  intro mC hmC
  have fC : Fr [5, 6, 7] [] mB mC := hmC ▸ fr_regs _ _ _ (by simp [testB, regDst])
  have c5 : mC 5 = 1 := by
    rw [hmC]; simp (disch := omega) only [testB, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne]
  have c6 : mC 6 = N := by
    rw [hmC]; simp (disch := omega) only [testB, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, b41]; simp
  have c7 : mC 7 = c2 := by
    rw [hmC]; simp (disch := omega) only [testB, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne]
  have c9 : mC 9 = 1 := by rw [fr_nil_reg fC (by simp), b9]
  refine RQ.seq (pow_loop hW8 hΓ (a := 5) (b := 6) (c := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (x := 1) (y := (N : ℤ))
    (K := c2) (by omega) (fun j hj => ?_) c5 c6 c7 c9) ?_
  · rw [one_mul, abs_of_nonneg (by positivity)]
    exact_mod_cast (hNpow j hj).trans hP
  intro mD ⟨⟨d5, fD⟩, _, d9⟩
  have d2 : mD 2 = 2 ^ (c1 * mm) := by
    rw [fr_nil_reg fD (by simp), fr_nil_reg fC (by simp), b2, one_mul]
  have d15 : mD 15 = n := by
    rw [fr_nil_reg fD (by simp), fr_nil_reg fC (by simp), fr_nil_reg fB (by simp),
      fr_nil_reg fA (by simp), h15]
  have hv1 : (N : ℤ) ^ c2 ≤ Γ := by exact_mod_cast (hNpow c2 le_rfl).trans hP
  have hv2 : (2 : ℤ) ^ (c1 * mm) ≤ Γ := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hc1m).trans hP
  have hv3 : (0 : ℤ) ≤ (N : ℤ) ^ c2 := by positivity
  have hv4 : (0 : ℤ) ≤ (2 : ℤ) ^ (c1 * mm) := by positivity
  have okC : OKs W (testC N₀) mD := by
    simp (disch := omega) only [testC, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, d5, d2, d15, d9]
    refine ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> linarith)⟩,
      ⟨by norm_num, wl_nat hΓ hN0⟩, ⟨by norm_num, by norm_num, by norm_num,
        wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
  refine RQ.str okC ?_ (by simp [testC])
  have fE : Fr [10, 11, 12] [] mD (mexecs (testC N₀) mD) := fr_regs _ _ _ (by simp [testC, regDst])
  have fAll : Fr [41, 2, 3, 4, 5, 6, 7, 10, 11, 12] [] m (mexecs (testC N₀) mD) :=
    (((fA.mono (by simp) (List.Subset.refl _)).trans ((fB.mono (by simp) (List.Subset.refl _)).trans
      (fC.mono (by simp) (List.Subset.refl _)))).trans (fD.mono (by simp) (List.Subset.refl _))).trans (fE.mono (by simp) (List.Subset.refl _))
  refine ⟨h.fr fAll (by simp), ?_, ?_, ?_⟩
  · rw [fr_nil_reg fE (by simp), fr_nil_reg fD (by simp), fr_nil_reg fC (by simp), b41]
  · simp (disch := omega) only [testC, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, d5, d2, d15, d9]; push_cast; ring
  · simp (disch := omega) only [testC, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, d5, d2, d15, d9]


/-! ## Writing output words -/

def outSeg : List ℕ → ℕ → List Instr
  | [], _ => []
  | r :: rs, i => ([.const 60 (i : ℤ)] ++ wr 10 60 r) ++ outSeg rs (i + 1)

theorem outSeg_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) :
    ∀ (rs : List ℕ) (i : ℕ) (m : Mem), (∀ r ∈ rs, r < 60) → 16 * (i + rs.length) + 100 ≤ Γ →
    OKs W (outSeg rs i) m ∧
      (∀ u (hu : u < rs.length), mexecs (outSeg rs i) m (ad 10 (i + u)) = m rs[u]) ∧
      (∀ a, a ≠ 60 → a ≠ 62 → a ≠ 63 → (∀ u < rs.length, a ≠ ad 10 (i + u)) →
        mexecs (outSeg rs i) m a = m a)
  | [], i, m, _, _ => ⟨trivial, fun u hu => absurd hu (by simp), fun _ _ _ _ _ => rfl⟩
  | r :: rs, i, m, hr, hb => by
    have hr0 : r < 60 := hr r (by simp)
    obtain ⟨ok1, e1, f1⟩ := wrc_spec hW8 hΓ (j := 10) (r := 60) (s := r) (by norm_num) (by omega)
      (by norm_num) (by omega) i (by simp at hb; omega) m (fun _ => trivial)
    obtain ⟨m1, hm1⟩ : ∃ m1, mexecs ([.const 60 (i : ℤ)] ++ wr 10 60 r) m = m1 := ⟨_, rfl⟩
    rw [hm1] at e1 f1
    obtain ⟨ok2, e2, f2⟩ := outSeg_spec hW8 hΓ rs (i + 1) m1 (fun r' h' => hr r' (by simp [h']))
      (by simp at hb; omega)
    simp only [outSeg]
    rw [OKs_append, mexecs_append ([Instr.const 60 (i : ℤ)] ++ wr 10 60 r) (outSeg rs (i + 1)), hm1]
    refine ⟨⟨ok1, ok2⟩, fun u hu => ?_, fun a h1 h2 h3 h4 => ?_⟩
    · rcases u with _ | u
      · rw [f2 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
          (fun u' _ => by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), Nat.add_zero, e1]
        rfl
      · simp only [List.length_cons] at hu
        have hru : rs[u] < 60 := hr _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        rw [show i + (u + 1) = i + 1 + u by omega, e2 u (by omega), f1 _ (by omega) (by omega)
          (by omega) (by have := ad_ge 10 i; omega)]
        rfl
    · rw [f2 a h1 h2 h3 (fun u hu => by
          have := h4 (u + 1) (by simp; omega); rwa [show i + (u + 1) = i + 1 + u by omega] at this),
        f1 a h1 h2 h3 (by have := h4 0 (by simp); simpa using this)]

/-! ## The many-sums branch: output `[2, u, m/2 + 1, 9 m²]` -/

def manyA : List Instr :=
  [.const 11 2, .const 12 2, .mul 12 12 41, .const 13 1, .add 13 13 17, .mul 12 12 13, .const 13 0,
    .sub 14 12 9]

def manyPre : List Instr :=
  [.add 51 13 9, .const 52 2, .div 52 19 52, .add 52 52 9, .mul 53 19 19, .const 54 9, .mul 53 53 54,
    .const 50 2]

def manyB : List Instr := manyPre ++ (outSeg [50, 51, 52, 53] 0 ++ [.const 8 4])

def MANY : Block :=
  (Block.straight manyA).seq ((Block.while 14 (Block.straight logBody)).seq (Block.straight manyB))

def manyOut (N Dn mm : ℕ) : List ℤ :=
  [2, ((Nat.log 2 (2 * N * (Dn + 1)) + 1 : ℕ) : ℤ), ((mm / 2 + 1 : ℕ) : ℤ), ((9 * mm ^ 2 : ℕ) : ℤ)]

def Tmany (V0 : ℕ) : ℕ := 8 + ((Nat.log 2 V0 * (3 + 2) + 1) + manyB.length)

theorem sq_le_four_pow (k : ℕ) : k ^ 2 ≤ 2 ^ (2 * k) := by
  rw [pow_mul]; norm_num
  calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
    _ = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem many_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q N Dn : ℕ}
    (hB : Big Γ n q X (Dn : ℤ)) (hN1 : 1 ≤ N) (hNle : N ≤ 2 ^ (2 * ((n + 5) / 6))) {m : Mem}
    (h41 : m 41 = N) (h17 : m 17 = Dn) (h19 : m 19 = ((2 * ((n + 5) / 6) : ℕ) : ℤ)) (h9 : m 9 = 1) :
    RQ W MANY m (fun m' => m' 8 = 4 ∧ ∀ u < 4, m' (ad 10 u) = (manyOut N Dn (2 * ((n + 5) / 6))).getD u 0)
      (Tmany (2 * N * (Dn + 1))) := by
  set mm := 2 * ((n + 5) / 6) with hmm
  set V0 := 2 * N * (Dn + 1) with hV0
  have hb3 := hB.b3
  have hV0G : V0 ≤ Γ := by
    have h1 : (2 : ℤ) ^ (mm + 2) = 4 * 2 ^ mm := by rw [pow_add]; ring
    have h2 : (N : ℤ) ≤ 2 ^ mm := by exact_mod_cast hNle
    have h3 : (V0 : ℤ) = 2 * N * (Dn + 1) := by rw [hV0]; push_cast; ring
    have h4 : (0 : ℤ) ≤ Dn := by positivity
    have : (V0 : ℤ) ≤ Γ := by rw [h3]; nlinarith
    exact_mod_cast this
  have hV1 : 1 ≤ V0 := Nat.mul_pos (Nat.mul_pos (by norm_num) hN1) (Nat.succ_pos _)
  have hVz : (2 * (N : ℤ) * (1 + (Dn : ℤ))) = (V0 : ℤ) := by rw [hV0]; push_cast; ring
  have hVzG : (V0 : ℤ) ≤ Γ := by exact_mod_cast hV0G
  have hnG := hB.n_le
  have okA : OKs W manyA m := by
    simp (disch := omega) only [manyA, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h41, h17, h9]
    refine ⟨⟨by norm_num, wl_nat (v := 2) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 2) hΓ (by omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := 2 * N) hΓ (by nlinarith)⟩,
      ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, by simpa using wl_nat (v := 1 + Dn) hΓ (by nlinarith)⟩,
      ⟨by norm_num, by norm_num, by norm_num, by simpa [hV0, add_comm] using wl_nat (v := V0) hΓ hV0G⟩,
      ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      by norm_num, by norm_num, by norm_num, wl_of hΓ (by
        rw [abs_le]; constructor <;> push_cast <;> nlinarith)⟩
  refine RQ.seq (RQ.str okA (Q := fun m' => m' = mexecs manyA m) rfl (by simp [manyA])) ?_
  intro mA hmA
  have fA : Fr [11, 12, 13, 14] [] m mA := hmA ▸ fr_regs _ _ _ (by simp [manyA, regDst])
  have ev : mA 11 = 2 ∧ mA 9 = 1 ∧ mA 12 = V0 ∧ mA 13 = 0 ∧ mA 14 = (V0 : ℤ) - 1 := by
    rw [hmA]
    simp (disch := omega) only [manyA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h41, h17, h9]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (try rfl) <;> (try trivial) <;> (rw [hV0]; push_cast; ring)
  obtain ⟨a11, a9, a12, a13, a14⟩ := ev
  refine RQ.seq (log_loop hW8 hΓ hV1 hV0G a11 a9 a12 a13 a14) ?_
  intro mL ⟨l13, _, l9, lF⟩
  have l19 : mL 19 = mm := by rw [fr_nil_reg lF (by simp), fr_nil_reg fA (by simp), h19]
  have hlog : Nat.log 2 V0 < V0 := Nat.log_lt_self 2 (by omega)
  have hmm2 : 9 * mm ^ 2 ≤ Γ := by
    have := sq_le_four_pow mm
    have : 2 ^ (2 * mm + 4) ≤ Γ := hB.pow_le (by omega)
    have : 2 ^ (2 * mm + 4) = 16 * 2 ^ (2 * mm) := by rw [pow_add]; ring
    omega
  have hmmG : mm ≤ n + 5 := by omega
  -- the register part of manyB
  have okP : OKs W manyPre mL := by
    simp (disch := omega) only [manyPre, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, l13, l9, l19]
    have w1 : wordLen ((Nat.log 2 V0 : ℤ) + 1) ≤ W := by
      have := wl_nat hΓ (v := Nat.log 2 V0 + 1) (by omega); push_cast at this; exact this
    have w4 : wordLen ((mm : ℤ) / 2 + 1) ≤ W := wl_of hΓ (by rw [abs_le]; constructor <;> omega)
    have hsq : mm ^ 2 = mm * mm := sq mm
    have w5 : wordLen ((mm : ℤ) * mm) ≤ W := by
      have := wl_nat hΓ (v := mm * mm) (by omega); push_cast at this; exact this
    have w7 : wordLen ((mm : ℤ) * mm * 9) ≤ W := by
      have := wl_nat hΓ (v := mm * mm * 9) (by omega); push_cast at this; exact this
    exact ⟨⟨by norm_num, by norm_num, by norm_num, w1⟩, ⟨by norm_num, wl_nat (v := 2) hΓ (by omega)⟩,
      by norm_num, ⟨by norm_num, by norm_num, by norm_num, w4⟩, ⟨by norm_num, by norm_num, by norm_num, w5⟩,
      ⟨by norm_num, wl_nat (v := 9) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num, w7⟩,
      by norm_num, wl_nat (v := 2) hΓ (by omega)⟩
  obtain ⟨mP, hmP⟩ : ∃ mP, mexecs manyPre mL = mP := ⟨_, rfl⟩
  have ev2 : mP 50 = 2 ∧ mP 51 = ((Nat.log 2 V0 + 1 : ℕ) : ℤ) ∧ mP 52 = ((mm / 2 + 1 : ℕ) : ℤ) ∧
      mP 53 = ((9 * mm ^ 2 : ℕ) : ℤ) := by
    rw [← hmP]
    simp (disch := omega) only [manyPre, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, l13, l9, l19]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try rfl) <;> push_cast <;> (try ring_nf) <;> omega
  obtain ⟨okO, eO, -⟩ := outSeg_spec hW8 hΓ [50, 51, 52, 53] 0 mP (by simp) (by simp; omega)
  have hB' : manyB = manyPre ++ (outSeg [50, 51, 52, 53] 0 ++ [.const 8 4]) := rfl
  refine RQ.str ?_ ?_ (by simp [Tmany])
  · rw [hB', OKs_append, hmP, OKs_append]
    refine ⟨okP, okO, ?_⟩
    simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 4) hΓ (by omega)⟩
  · rw [hB', mexecs_append, hmP, mexecs_append]
    refine ⟨by simp [mexec], fun u hu => ?_⟩
    simp only [mexecs_cons, mexecs_nil, mexec]
    rw [Function.update_of_ne (by have := ad_ge 10 u; omega)]
    obtain ⟨e50, e51, e52, e53⟩ := ev2
    interval_cases u
    · have := eO 0 (by simp); simp at this; rw [this, e50]; rfl
    · have := eO 1 (by simp); simp at this; rw [this, e51]; rfl
    · have := eO 2 (by simp); simp at this; rw [this, e52]; rfl
    · have := eO 3 (by simp); simp at this; rw [this, e53]; rfl


/-! ## The few-sums branch, part 1: `h`, and the left list up to `t = 2m − h` -/

theorem SLi.fr {n : ℕ} {zz : ℕ → ℤ} {τ D : ℤ} {X i : ℕ} {m m' : Mem} (h : SLi n zz τ D X i m)
    {rs : List ℕ} (hF : Fr rs [] m m')
    (hrs : ∀ r ∈ rs, r < 64 ∧ r ≠ 9 ∧ (r < 15 ∨ 24 < r ∨ r = 21 ∨ r = 22)) : SLi n zz τ D X i m' := by
    obtain ⟨hB, h20, h23, ⟨L, hG, h24, hL, hT⟩, h6⟩ := h
    have hr : ∀ r, r < 64 → (r = 9 ∨ (15 ≤ r ∧ r ≤ 20) ∨ r = 23 ∨ r = 24) → m' r = m r := fun r h1 h2 =>
      hF.reg h1 (fun hm => by have := hrs r hm; omega)
    have hA : ∀ a, 64 ≤ a → m' a = m a := fun a ha => fr_nil_reg hF (fun hm => by have := hrs a hm; omega)
    exact ⟨hB.fr hF (fun r hr => by have := hrs r hr; omega) (by simp),
      by rw [hr 20 (by norm_num) (by omega), h20], by rw [hr 23 (by norm_num) (by omega), h23],
      ⟨L, hG, by rw [hr 24 (by norm_num) (by omega), h24],
      hL.congr fun k _ => ⟨hA _ (ad_ge _ _), hA _ (ad_ge _ _)⟩, hT.congr fun k => hA _ (ad_ge _ _)⟩,
      fun k hk => by rw [hA _ (ad_ge _ _), h6 k hk]⟩

theorem ext_hB {Γ n q X : ℕ} {τ : ℤ} {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) {lo hi : ℕ}
    (hhi : hi ≤ 3 * (2 * ((n + 5) / 6))) (e : ℤ × ℤ) (he : EntOK zz lo hi e) :
    (X : ℤ) ≤ e.1 + (X + (|τ| + ∑ j ∈ Finset.range n, |zz j|)) ∧
      16 * (e.1 + (X + (|τ| + ∑ j ∈ Finset.range n, |zz j|))) + 100 ≤ Γ ∧ |e.1| ≤ Γ ∧ e.2 + 1 ≤ Γ := by
  have h1 := he.sum_le (abs_sum_le_Zb hzz0)
  have h2 := he.mask_lt
  have hb1 := hB.b1
  have hD0 := hB.D0
  have hτ := abs_nonneg τ
  have hP : 2 ^ hi ≤ Γ := hB.pow_le (by omega)
  have : (2 : ℤ) ^ hi ≤ Γ := by exact_mod_cast hP
  rw [abs_le] at h1
  refine ⟨by linarith, by linarith, by rw [abs_le]; constructor <;> linarith, by linarith⟩

theorem log4_le {N mm : ℕ} (hN : N ≤ 2 ^ (2 * mm)) : Nat.log 4 N ≤ mm := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  have h1 : 4 ^ Nat.log 4 N ≤ N := Nat.pow_log_le_self 4 (by omega)
  have h2 : 2 ^ (2 * mm) = 4 ^ mm := by rw [pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (h1.trans (hN.trans h2.le))

def few1Seg : List Instr := [.const 36 1, .const 37 0, .const 38 0, .add 38 38 19]
def few2Seg : List Instr := [.add 42 19 19, .sub 42 42 37, .sub 22 42 19]

def FEW1 : Block :=
  (Block.straight few1Seg).seq ((forLoop 38 9 hBody).seq ((Block.straight few2Seg).seq (extBlock 1 2 3)))

def hOf (n : ℕ) (zz : ℕ → ℤ) : ℕ := Nat.log 4 (SS zz 0 (2 * ((n + 5) / 6))).card

def tOf (n : ℕ) (zz : ℕ → ℤ) : ℕ := 2 * (2 * ((n + 5) / 6)) - hOf n zz

def Tfew1 (n : ℕ) (zz : ℕ → ℤ) : ℕ :=
  4 + (((2 * ((n + 5) / 6)) * (8 + 3) + 1) + (3 +
    ((2 * ((n + 5) / 6) - hOf n zz) * (43 * (4 * 2 ^ (2 * ((n + 5) / 6) + hOf n zz)) + 20 + 3) + 1)))

theorem few1_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q c1 c2 N₀ : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) {m : Mem}
    (h : S3 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X c1 c2 N₀ m) :
    RQ W FEW1 m (SLi n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X (tOf n zz)) (Tfew1 n zz) := by
  obtain ⟨hS2, h41, -, -⟩ := h
  set mm := 2 * ((n + 5) / 6) with hmm
  set D := |τ| + ∑ j ∈ Finset.range n, |zz j| with hD
  set N := (SS zz 0 mm).card with hN
  set hh := hOf n zz with hhh
  have hNle : N ≤ 2 ^ mm := card_SS_le_pow zz mm
  have hN1 : 1 ≤ N := by
    rw [hN]; exact Finset.card_pos.2 ⟨0, Finset.mem_image.2 ⟨∅, by simp, by simp⟩⟩
  have hmm2 : mm = 2 * ((n + 5) / 6) := rfl
  have hh_le : hh ≤ mm / 2 := log4_le (mm := mm / 2) (by rw [show 2 * (mm / 2) = mm by omega]; exact hNle)
  have hnG := hB.n_le
  have hPm : 2 ^ mm ≤ Γ := hB.pow_le (by omega)
  have hBase := hS2.1
  have h19 : m 19 = mm := hBase.2.2.2.2.2.1
  have h9 : m 9 = 1 := hBase.1
  -- few1Seg
  have ok1 : OKs W few1Seg m := by
    simp (disch := omega) only [few1Seg, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h19]
    exact ⟨⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
      ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      by simpa using wl_nat (v := mm) hΓ (by omega)⟩
  refine RQ.seq (RQ.str ok1 (Q := fun m' => m' = mexecs few1Seg m) rfl (by simp [few1Seg])) ?_
  intro mA hmA
  have fA : Fr [36, 37, 38] [] m mA := hmA ▸ fr_regs _ _ _ (by simp [few1Seg, regDst])
  have ev : mA 36 = 1 ∧ mA 37 = 0 ∧ mA 38 = mm := by
    rw [hmA]
    simp (disch := omega) only [few1Seg, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h19]
    refine ⟨?_, ?_, ?_⟩ <;> simp
  have a41 : mA 41 = N := by rw [fr_nil_reg fA (by simp), h41]
  have a9 : mA 9 = 1 := by rw [fr_nil_reg fA (by simp), h9]
  have h4N : 4 * N + 4 ≤ Γ := by
    have := hB.pow_le (k := mm + 3) (by omega)
    rw [pow_add] at this; have : 1 ≤ 2 ^ mm := Nat.one_le_two_pow; omega
  refine RQ.seq (h_loop hW8 hΓ (N := N) (K := mm) hN1 h4N (by omega) a41 a9 ev.1 ev.2.1 ev.2.2) ?_
  intro mB ⟨⟨b37, b36, fB⟩, _, b9⟩
  have hmin : min mm (Nat.log 4 N) = hh := by have : Nat.log 4 N = hh := rfl; omega
  rw [hmin] at b37
  have b19 : mB 19 = mm := by rw [fr_nil_reg fB (by simp), fr_nil_reg fA (by simp), h19]
  have ok2 : OKs W few2Seg mB := by
    simp (disch := omega) only [few2Seg, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, b19, b37]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩
  refine RQ.seq (RQ.str ok2 (Q := fun m' => m' = mexecs few2Seg mB) rfl (by simp [few2Seg])) ?_
  intro mC hmC
  have fC : Fr [42, 22] [] mB mC := hmC ▸ fr_regs _ _ _ (by simp [few2Seg, regDst])
  have c22 : mC 22 = ((tOf n zz - mm : ℕ) : ℤ) := by
    rw [hmC]
    simp (disch := omega) only [few2Seg, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, b19, b37]
    rw [tOf, ← hhh]; push_cast [show hh ≤ mm by omega, show 2 * mm - hh - mm = mm - hh by omega]; omega
  have fAll : Fr [36, 37, 38, 39, 42, 22] [] m mC :=
    ((fA.mono (by simp) (List.Subset.refl _)).trans (fB.mono (by simp) (List.Subset.refl _))).trans
      (fC.mono (by simp) (List.Subset.refl _))
  have hS2C : SLi n zz τ D X mm mC := SLi.fr hS2 fAll (by simp)
  obtain ⟨cBase, c20, c23, ⟨L, hG, c24, cL, cT⟩, c6⟩ := hS2C
  have ht : tOf n zz = 2 * mm - hh := rfl
  have hcard : (SS zz 0 (tOf n zz)).card ≤ 4 * 2 ^ (mm + hh) := by
    have h1 := SS_card_le_mul zz (lo := 0) (mid := mm) (hi := tOf n zz) (by omega) (by omega)
    have h2 : N < 4 ^ (hh + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h3 : 4 ^ (hh + 1) = 4 * 2 ^ (2 * hh) := by rw [pow_succ, pow_mul]; norm_num; ring
    have h4 : 2 ^ (mm + hh) = 2 ^ (2 * hh) * 2 ^ (tOf n zz - mm) := by
      rw [← pow_add]; congr 1; omega
    rw [← hN] at h1
    calc (SS zz 0 (tOf n zz)).card ≤ N * 2 ^ (tOf n zz - mm) := h1
      _ ≤ 4 * 2 ^ (2 * hh) * 2 ^ (tOf n zz - mm) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * 2 ^ (mm + hh) := by rw [h4]; ring
  refine (ext_spec hW8 hΓ (jS := 1) (jM := 2) (jT := 3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (X := X) (Dp := X + D) (zz := zz) (lo := 0) (i0 := mm) (hi := tOf n zz) (n := n)
    (Cmax := 4 * 2 ^ (mm + hh)) (by omega) (ext_hB hzz0 hB (by omega)) hcard ?_ (by omega)
    (hB.pow_le (by omega)) (by omega) cBase.2.1 cBase.2.2.2.2.1 cBase.1 cBase.2.2.2.2.2.2 hzz0
    c20 c23 c22 ⟨L, hG, c24, cL, cT⟩).mono ?_ ?_
  · have h10 : 2 ^ (mm + hh + 10) ≤ Γ := hB.pow_le (by omega)
    have : 2 ^ (mm + hh + 10) = 1024 * 2 ^ (mm + hh) := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ (mm + hh) := Nat.one_le_two_pow
    omega
  · intro m' ⟨⟨g20, g23, ⟨L', hG', g24, gL, gT⟩, gF⟩, _, _⟩
    have e : mm + (tOf n zz - mm) = tOf n zz := by omega
    rw [e] at g20 g23 hG'
    refine ⟨cBase.fr gF (fun r hr => by simp [outerRegs] at hr; omega) (fun j hj => by simp at hj; omega),
      g20, g23, ⟨L', hG', g24, gL, gT⟩, fun k hk => ?_⟩
    rw [gF _ (by have := ad_ge 6 k; simp [outerRegs] <;> omega) (fun j hj i => by
      simp at hj; rw [ne_eq, ad_eq_ad (by norm_num) (by omega)]; omega), c6 k hk]
  · simp only [Tfew1, ← hhh, ← hmm]
    have : tOf n zz - mm = mm - hh := by omega
    rw [this]


/-! ## Output of the few-sums branch -/

def solOut (n : ℕ) (S : Finset ℕ) : List ℤ := 1 :: (List.range n).map (fun j => if j ∈ S then 1 else 0)

def solA : List Instr := [.sub 47 46 9, .const 48 0, .add 48 48 15, .const 49 ((ad 10 1 : ℕ) : ℤ)]
def solB : List Instr := ([.const 50 1] ++ outSeg [50] 0) ++ [.const 8 1, .add 8 8 15]

def SOL : Block :=
  (Block.straight solA).seq ((forLoop 48 9 (Block.straight decBody)).seq (Block.straight solB))

def Tsol (n : ℕ) : ℕ := 4 + ((n * (6 + 3) + 1) + solB.length)

theorem sol_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n : ℕ} (S : Finset ℕ)
    (hnΓ : 16 * n + 300 ≤ Γ) (hSΓ : shS S 0 + 1 ≤ Γ) {m : Mem} (h46 : m 46 = shS S 0 + 1)
    (h15 : m 15 = n) (h9 : m 9 = 1) :
    RQ W SOL m (fun m' => m' 8 = ((n + 1 : ℕ) : ℤ) ∧ ∀ u < n + 1, m' (ad 10 u) = (solOut n S).getD u 0)
      (Tsol n) := by
  have hS0 := shS_nonneg S 0
  have okA : OKs W solA m := by
    simp (disch := omega) only [solA, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, h46, h15, h9]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> omega)⟩,
      ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩, ⟨by norm_num, by norm_num, by norm_num,
      by simpa using wl_nat (v := n) hΓ (by omega)⟩, by norm_num,
      wl_nat (v := ad 10 1) hΓ (by unfold ad; omega)⟩
  refine RQ.seq (RQ.str okA (Q := fun m' => m' = mexecs solA m) rfl (by simp [solA])) ?_
  intro mA hmA
  have ev : mA 47 = shS S 0 ∧ mA 48 = n ∧ mA 49 = ((ad 10 1 : ℕ) : ℤ) ∧ mA 9 = 1 := by
    rw [hmA]
    simp (disch := omega) only [solA, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, h46, h15, h9]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  refine RQ.seq (dec_loop hW8 hΓ S n (by omega) (by omega) ev.1 ev.2.2.1 ev.2.1 ev.2.2.2) ?_
  intro mD ⟨⟨_, _, dbits, dfr⟩, d9⟩
  have d15 : mD 15 = n := by
    rw [dfr 15 (by simp) (fun j _ => by unfold ad; omega), hmA,
      fr_nil_reg (fr_regs [47, 48, 49] solA m (by simp [solA, regDst])) (by simp), h15]
  obtain ⟨okO, eO, fO⟩ := outSeg_spec hW8 hΓ [50] 0 (Function.update mD 50 1) (by simp) (by simp; omega)
  have hsolB : solB = [.const 50 1] ++ (outSeg [50] 0 ++ [.const 8 1, .add 8 8 15]) := rfl
  refine RQ.str ?_ ?_ (by simp [Tsol])
  · rw [hsolB, OKs_append]
    refine ⟨by simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ?_⟩
    rw [OKs_append]
    refine ⟨okO, ?_⟩
    have e15 : mexecs (outSeg [50] 0) (mexecs [.const 50 1] mD) 15 = n := by
      rw [show mexecs [.const 50 1] mD = Function.update mD 50 1 from rfl,
        fO 15 (by norm_num) (by norm_num) (by norm_num) (fun u _ => by unfold ad; omega),
        Function.update_of_ne (by norm_num), d15]
    simp (disch := omega) only [OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, e15]
    exact ⟨⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, by norm_num, by norm_num, by norm_num,
      by simpa [add_comm] using wl_nat (v := n + 1) hΓ (by omega)⟩
  · rw [hsolB, mexecs_append, mexecs_append]
    have hu : mexecs [.const 50 1] mD = Function.update mD 50 1 := rfl
    rw [hu]
    have e15 : mexecs (outSeg [50] 0) (Function.update mD 50 1) 15 = n := by
      rw [fO 15 (by norm_num) (by norm_num) (by norm_num) (fun u _ => by unfold ad; omega),
        Function.update_of_ne (by norm_num), d15]
    refine ⟨?_, fun u hu => ?_⟩
    · simp (disch := omega) only [mexecs_cons, mexecs_nil, mexec, Function.update_self,
        Function.update_of_ne, e15]
      push_cast; ring
    · simp only [mexecs_cons, mexecs_nil, mexec]
      rw [Function.update_of_ne (by have := ad_ge 10 u; omega),
        Function.update_of_ne (by have := ad_ge 10 u; omega)]
      rcases u with _ | u
      · have := eO 0 (by simp); simp at this; rw [this]; simp [solOut]
      · rw [fO _ (by have := ad_ge 10 (u + 1); omega) (by have := ad_ge 10 (u + 1); omega)
          (by have := ad_ge 10 (u + 1); omega) (fun u' hu' => by
            simp at hu'; subst hu'; rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega),
          Function.update_of_ne (by have := ad_ge 10 (u + 1); omega), dbits u (by omega)]
        simp [solOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : u < n)]

def NOSOL : List Instr := ([.const 50 0] ++ outSeg [50] 0) ++ [.const 8 1]

theorem nosol_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) (hΓ1 : 300 ≤ Γ) (m : Mem) :
    OKs W NOSOL m ∧ mexecs NOSOL m 8 = 1 ∧ mexecs NOSOL m (ad 10 0) = 0 := by
  obtain ⟨okO, eO, fO⟩ := outSeg_spec hW8 hΓ [50] 0 (Function.update m 50 0) (by simp) (by simp; omega)
  have hu : mexecs [.const 50 0] m = Function.update m 50 0 := rfl
  have hN : NOSOL = [.const 50 0] ++ (outSeg [50] 0 ++ [.const 8 1]) := rfl
  rw [hN, OKs_append, mexecs_append, hu, OKs_append, mexecs_append]
  refine ⟨⟨by simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩,
    okO, by simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩⟩,
    by simp [mexec], ?_⟩
  simp only [mexecs_cons, mexecs_nil, mexec]
  rw [Function.update_of_ne (by unfold ad; omega)]
  have := eO 0 (by simp); simpa using this


/-! ## The few-sums branch, part 2: the right list on `[t, 3m)` -/

def wrcSeg (j : ℕ) : List Instr := [.const 60 (0 : ℕ)] ++ wr j 60 61
def rinitB : List Instr := [.const 61 1] ++ wr 6 18 61
def rinitC : List Instr := [.const 24 1, .add 22 19 19, .add 22 22 19, .sub 22 22 20]
def rinit : List Instr := [.const 61 0] ++ (wrcSeg 4 ++ (wrcSeg 5 ++ (rinitB ++ rinitC)))

/-- The state after the right list is initialized. -/
def S6 (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X t : ℕ) (m : Mem) : Prop :=
  Base n zz τ D X (2 * ((n + 5) / 6)) m ∧ m 20 = (t : ℤ) ∧ m 23 = 2 ^ t ∧ m 24 = 1 ∧
    m 22 = ((3 * (2 * ((n + 5) / 6)) - t : ℕ) : ℤ) ∧
    (∃ L, Good zz 0 t L ∧ TRep 3 X (X + D) L m) ∧ LRep 4 5 [(0, 0)] m ∧ TRep 6 X (X + D) [(0, 0)] m

theorem rinit_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n q X t : ℕ} {τ D : ℤ}
    {zz : ℕ → ℤ} (hB : Big Γ n q X D) (ht : t ≤ 3 * (2 * ((n + 5) / 6))) {m : Mem}
    (h : SLi n zz τ D X t m) :
    RQ W (Block.straight rinit) m (S6 n zz τ D X t) rinit.length := by
  obtain ⟨hBase, h20, h23, ⟨L, hG, h24, hL, hT⟩, h6⟩ := h
  have hD0 := hB.D0
  have hb1 := hB.b1
  have hnG := hB.n_le
  set Dp := (X : ℤ) + D with hDp
  have hDp0 : 0 ≤ Dp := by positivity
  set mm := 2 * ((n + 5) / 6) with hmm
  -- step 1
  obtain ⟨m1, hm1⟩ : ∃ m1, mexecs [.const 61 0] m = m1 := ⟨_, rfl⟩
  have e1 : m1 = Function.update m 61 0 := hm1.symm
  have ok1 : OKs W [.const 61 0] m := by
    simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 0) hΓ (by omega)⟩
  have g1 : m1 61 = 0 := by rw [e1]; simp
  -- step 2, 3
  obtain ⟨ok2, e2, f2⟩ := wrc_spec hW8 hΓ (j := 4) (r := 60) (s := 61) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (by omega) m1 (fun _ => trivial)
  obtain ⟨m2, hm2⟩ : ∃ m2, mexecs (wrcSeg 4) m1 = m2 := ⟨_, rfl⟩
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 4 60 61 = wrcSeg 4 from rfl, hm2, g1] at e2
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 4 60 61 = wrcSeg 4 from rfl, hm2] at f2
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 4 60 61 = wrcSeg 4 from rfl] at ok2
  have g2 : m2 61 = 0 := by rw [f2 61 (by norm_num) (by norm_num) (by norm_num) (by unfold ad; omega), g1]
  obtain ⟨ok3, e3, f3⟩ := wrc_spec hW8 hΓ (j := 5) (r := 60) (s := 61) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 0 (by omega) m2 (fun _ => trivial)
  obtain ⟨m3, hm3⟩ : ∃ m3, mexecs (wrcSeg 5) m2 = m3 := ⟨_, rfl⟩
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 5 60 61 = wrcSeg 5 from rfl, hm3, g2] at e3
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 5 60 61 = wrcSeg 5 from rfl, hm3] at f3
  rw [show [Instr.const 60 ((0 : ℕ) : ℤ)] ++ wr 5 60 61 = wrcSeg 5 from rfl] at ok3
  -- frames so far
  have g3 : ∀ a, a ≠ 60 → a ≠ 61 → a ≠ 62 → a ≠ 63 → a ≠ ad 4 0 → a ≠ ad 5 0 → m3 a = m a :=
    fun a h1 h2 h3 h4 h5 h6 => by
      rw [f3 a h1 h3 h4 h6, f2 a h1 h3 h4 h5, e1, Function.update_of_ne h2]
  have r3 : ∀ a, a < 60 → m3 a = m a := fun a ha =>
    g3 a (by omega) (by omega) (by omega) (by omega) (by unfold ad; omega) (by unfold ad; omega)
  have hBase3 := hBase
  -- step 4: table cell
  have e4a : mexecs [.const 61 1] m3 = Function.update m3 61 1 := rfl
  have g4a18 : Function.update m3 61 1 18 = Dp := by
    rw [Function.update_of_ne (by norm_num), r3 18 (by norm_num), hBase.2.2.2.2.1]
  obtain ⟨e4, f4⟩ := wr_spec (j := 6) (i := 18) (v := 61) (by norm_num) (by norm_num)
    (Function.update m3 61 1) (by rw [g4a18]; exact hDp0)
  have ok4b := OKs_wr (j := 6) (i := 18) (v := 61) (by norm_num) (by norm_num) (by norm_num)
    (Function.update m3 61 1) hW8 (by rw [g4a18]; exact hDp0)
    (by rw [g4a18]; exact wl_nat hΓ (by unfold ad; omega))
  rw [g4a18, Function.update_self] at e4
  rw [g4a18] at f4
  obtain ⟨m4, hm4⟩ : ∃ m4, mexecs rinitB m3 = m4 := ⟨_, rfl⟩
  have hm4' : mexecs (wr 6 18 61) (Function.update m3 61 1) = m4 := by
    rw [← hm4, rinitB, mexecs_append, e4a]
  rw [hm4'] at e4 f4
  have ok4 : OKs W rinitB m3 := by
    rw [rinitB, OKs_append, e4a]
    exact ⟨by simp only [OKs_cons, OKs_nil, IOK, and_true]; exact ⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩, ok4b⟩
  have g4 : ∀ a, a ≠ 61 → a ≠ 62 → a ≠ 63 → a ≠ ad 6 Dp.toNat → m4 a = m3 a := fun a h1 h2 h3 h4 => by
    rw [f4 a h2 h3 h4, Function.update_of_ne h1]
  have r4 : ∀ a, a < 60 → m4 a = m a := fun a ha => by
    rw [g4 a (by omega) (by omega) (by omega) (by have := ad_ge 6 Dp.toNat; omega), r3 a ha]
  -- step 5
  have ok5 : OKs W rinitC m4 := by
    simp (disch := omega) only [rinitC, OKs_cons, OKs_nil, IOK, mexec, and_true, Function.update_self,
      Function.update_of_ne, r4 19 (by norm_num), r4 20 (by norm_num), hBase.2.2.2.2.2.1, h20]
    exact ⟨⟨by norm_num, wl_nat (v := 1) hΓ (by omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> push_cast <;> omega)⟩,
      ⟨by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> push_cast <;> omega)⟩,
      by norm_num, by norm_num, by norm_num, wl_of hΓ (by rw [abs_le]; constructor <;> push_cast <;> omega)⟩
  have hfin : mexecs rinit m = mexecs rinitC m4 := by
    rw [rinit, mexecs_append, hm1, mexecs_append, hm2, mexecs_append, hm3, mexecs_append, hm4]
  refine RQ.str ?_ ?_ le_rfl
  · rw [rinit, OKs_append, hm1]
    refine ⟨ok1, ?_⟩
    rw [OKs_append, hm2]; refine ⟨ok2, ?_⟩
    rw [OKs_append, hm3]; refine ⟨ok3, ?_⟩
    rw [OKs_append, hm4]; exact ⟨ok4, ok5⟩
  rw [hfin]
  set m5 := mexecs rinitC m4 with hm5
  have f5 : Fr [24, 22] [] m4 m5 := fr_regs _ _ _ (by simp [rinitC, regDst])
  have fAll : Fr [22, 24, 60, 61, 62, 63] [4, 5, 6] m m5 := by
    intro a ha hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    have hj4 := hj 4 (by simp) 0
    have hj5 := hj 5 (by simp) 0
    have hj6 := hj 6 (by simp) Dp.toNat
    rw [fr_nil_reg f5 (by simp [ha.1, ha.2.1]), g4 a ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2 hj6,
      g3 a ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2 hj4 hj5]
  have cell : ∀ j i, j < 16 → j ≠ 4 → j ≠ 5 → j ≠ 6 → m5 (ad j i) = m (ad j i) := fun j i hj h4 h5 h6 =>
    fAll _ (by have := ad_ge j i; simp <;> omega) (fun j' hj' i' => by
      simp at hj'; rw [ne_eq, ad_eq_ad hj (by omega)]; omega)
  have m5_4 : ∀ i, m5 (ad 4 i) = m4 (ad 4 i) := fun i => fr_nil_reg f5 (by have := ad_ge 4 i; simp <;> omega)
  have m5_5 : ∀ i, m5 (ad 5 i) = m4 (ad 5 i) := fun i => fr_nil_reg f5 (by have := ad_ge 5 i; simp <;> omega)
  have m5_6 : ∀ i, m5 (ad 6 i) = m4 (ad 6 i) := fun i => fr_nil_reg f5 (by have := ad_ge 6 i; simp <;> omega)
  refine ⟨hBase.fr fAll (by simp) (by simp), ?_, ?_, ?_, ?_, ⟨L, hG, hT.congr fun k => cell 3 k
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩, ?_, ?_⟩
  · rw [fAll.reg (by norm_num) (by simp), h20]
  · rw [fAll.reg (by norm_num) (by simp), h23]
  · rw [hm5]; simp (disch := omega) only [rinitC, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne]
  · rw [hm5]; simp (disch := omega) only [rinitC, mexecs_cons, mexecs_nil, mexec, Function.update_self,
      Function.update_of_ne, r4 19 (by norm_num), r4 20 (by norm_num), hBase.2.2.2.2.2.1, h20]
    omega
  · intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    refine ⟨?_, ?_⟩
    · rw [m5_4, g4 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega),
        f3 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), e2]; rfl
    · rw [m5_5, g4 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega), e3]; rfl
  · refine ⟨fun e he => ?_, fun k hk hne => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he; simp only [zero_add]; rw [m5_6, e4]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, zero_add] at hne
      rw [m5_6, g4 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega),
        g3 _ (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega) (by unfold ad; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)
        (by rw [ne_eq, ad_eq_ad (by norm_num) (by norm_num)]; omega)]
      exact h6 k hk


/-- The state after the right list is built. -/
def S7 (n : ℕ) (zz : ℕ → ℤ) (τ D : ℤ) (X t : ℕ) (m : Mem) : Prop :=
  Base n zz τ D X (2 * ((n + 5) / 6)) m ∧ (∃ L, Good zz 0 t L ∧ TRep 3 X (X + D) L m) ∧
    (∃ L, Good zz t (3 * (2 * ((n + 5) / 6))) L ∧ m 24 = L.length ∧ LRep 4 5 L m)

def T7 (n t : ℕ) : ℕ :=
  (3 * (2 * ((n + 5) / 6)) - t) * (43 * 2 ^ (3 * (2 * ((n + 5) / 6)) - t) + 20 + 3) + 1

theorem ext3_spec {W Γ : ℕ} (hW8 : 8 ≤ W) (hΓ : wordLen (Γ : ℤ) ≤ W) {n X q t : ℕ} {τ : ℤ}
    {zz : ℕ → ℤ} (hzz0 : ∀ j, n ≤ j → zz j = 0)
    (hB : Big Γ n q X (|τ| + ∑ j ∈ Finset.range n, |zz j|)) (ht : t ≤ 3 * (2 * ((n + 5) / 6))) {m : Mem}
    (h : S6 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X t m) :
    RQ W (extBlock 4 5 6) m (S7 n zz τ (|τ| + ∑ j ∈ Finset.range n, |zz j|) X t) (T7 n t) := by
  obtain ⟨hBase, h20, h23, h24, h22, ⟨L, hG, hT⟩, hLR, hTR⟩ := h
  set mm := 2 * ((n + 5) / 6) with hmm
  set D := |τ| + ∑ j ∈ Finset.range n, |zz j| with hD
  have hnG := hB.n_le
  refine (ext_spec hW8 hΓ (jS := 4) (jM := 5) (jT := 6) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (X := X) (Dp := X + D) (zz := zz) (lo := t) (i0 := t) (hi := 3 * mm) (n := n)
    (Cmax := 2 ^ (3 * mm - t)) le_rfl (ext_hB hzz0 hB le_rfl) (SS_card_le zz t (3 * mm)) ?_ (by omega)
    (hB.pow_le (by omega)) (by omega) hBase.2.1 hBase.2.2.2.2.1 hBase.1 hBase.2.2.2.2.2.2 hzz0
    h20 h23 h22 ⟨[(0, 0)], good_init zz t, by simpa using h24, hLR, hTR⟩).mono ?_ le_rfl
  · have h10 : 2 ^ (3 * mm - t + 10) ≤ Γ := hB.pow_le (by omega)
    have : 2 ^ (3 * mm - t + 10) = 1024 * 2 ^ (3 * mm - t) := by rw [pow_add]; ring
    have : 1 ≤ 2 ^ (3 * mm - t) := Nat.one_le_two_pow
    omega
  · intro m' ⟨⟨_, _, ⟨L', hG', g24, gL, _⟩, gF⟩, _, _⟩
    have e : t + (3 * mm - t) = 3 * mm := by omega
    rw [e] at hG'
    refine ⟨hBase.fr gF (fun r hr => by simp [outerRegs] at hr; omega) (fun j hj => by simp at hj; omega),
      ⟨L, hG, hT.congr fun k => ?_⟩, ⟨L', hG', g24, gL⟩⟩
    exact gF _ (by have := ad_ge 3 k; simp [outerRegs] <;> omega) (fun j hj i => by
      simp at hj; rw [ne_eq, ad_eq_ad (by norm_num) (by omega)]; omega)

end SubsetSumPartialMatch.SubsetSum.PRE


