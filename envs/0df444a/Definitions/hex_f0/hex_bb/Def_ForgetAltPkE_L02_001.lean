-- Prove2me | Definitions.hex_f0.hex_bb.Def_ForgetAltPkE_L02_001
-- name    : ForgetAltPkE_L02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:18.893838+00:00
-- url     : https://prove2.me/theorems/f0bba311-6c75-5b28-ab93-0bc17e429adf
-- title:
--   Forgetting Alternation packaged proof, part 02_001
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkE_L02_001` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_52.hex_76.Def_ForgetAltPkE_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem stagedWords_getD (mm : ℕ) (μ : ℕ → ℤ) (n : ℕ) :
    (stagedWords mm μ).getD n 0 = if n < (μ 9).toNat then μ (cell mm rSTG n) else 0 := by
  unfold stagedWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with h <;> simp [h]
theorem mA0_val {W' : ℕ} (mm : ℕ) (μ : ℕ → ℤ) (a : ℤ) :
    loadWords W' (stagedWords mm μ) a =
      if 0 ≤ a ∧ a < (μ 9).toNat then wd W' (μ (cell mm rSTG a.toNat)) else 0 := by
  unfold loadWords
  by_cases ha : a < 0
  · rw [if_pos ha, if_neg (by omega)]
  · rw [if_neg ha, stagedWords_getD]
    by_cases hb : a.toNat < (μ 9).toNat
    · rw [if_pos hb, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg hb, if_neg (by omega)]; rfl
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_P2 {p : ℕ} (hc : CodeAt code p segP2) (m : ℤ → BitVec W)
    (h4 : m 4 = wd W (BASE mm)) (h67 : m 67 = wd W 32) :
    Steps code 5 ⟨p, m⟩ ⟨p + 5, eff segP2 m⟩ ∧ eff segP2 m 0 = 0 ∧ eff segP2 m 1 = 0 ∧
      eff segP2 m 72 = wd W 0 ∧ eff segP2 m 73 = wd W (BASE mm + 32) ∧ eff segP2 m 74 = wd W 0 ∧
      ∀ x, x ∉ [0, 1, 72, 73, 74] → eff segP2 m x = m x := by
  refine ⟨steps_list _ hc (by simp [segP2, isStraight]) m, ?_, ?_, ?_, ?_, ?_,
    fun x hx => eff_frame [0, 1, 72, 73, 74] _ (by simp [segP2, dstAmong]) m x hx⟩ <;>
  simp only [segP2, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self, wd_zero, h4, h67, wd_add]
omit C in
def LInv (K B : ℤ) (mA0 : ℤ → BitVec W') (m1 : ℤ → BitVec W) (i : ℕ) (m : ℤ → BitVec W) : Prop :=
  Cst K m ∧ m 72 = wd W i ∧ m 73 = wd W (B + 32 + 64 * i) ∧ m 74 = wd W (i * K) ∧
    (∀ a : ℤ, 0 ≤ a → a < i → RepCell K m a (mA0 a)) ∧
    (∀ a : ℤ, ¬ (0 ≤ a ∧ a < i) → m (a * K) = 0 ∧ m (a * K + 1) = 0) ∧
    ∀ x, Keep K x → m x = m1 x
omit C in
theorem keep_of {K x : ℤ} (hK : 256 ≤ K) (h1 : 2 ≤ x) (h2 : x < K) (h3 : ¬ (64 ≤ x ∧ x < 128)) :
    Keep K x := by
  refine ⟨by omega, by unfold isScr; omega, fun b => ⟨?_, ?_⟩⟩
  · intro h; subst h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith
    · subst hb; omega
    · nlinarith
  · intro h; subst h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith
    · subst hb; omega
    · nlinarith
end ForgetAlt.FA.EMU
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem run_test {W : ℕ} {code : List Instr} {p q : ℕ} {X Y : ℤ}
    (hc : CodeAt code p [.sub 71 X Y, .sub 71 71 64, .bltz 71 q]) (m : ℤ → BitVec W) {a b : ℤ}
    (hX : m X = wd W a) (hY : m Y = wd W b) (h64 : m 64 = wd W 1) (hW : 0 < W)
    (hR : InR W (a - b - 1)) :
    Steps code 3 ⟨p, m⟩ ⟨if a - b - 1 < 0 then q else p + 3, upd m 71 (wd W (a - b - 1))⟩ := by
  have c0 : CodeAt code p [.sub 71 X Y, .sub 71 71 64] := codeAt_sub hc 0 2
  have c2 : CodeAt code (p + 2) [.bltz 71 q] := codeAt_sub hc 2 1
  have s0 := steps_list _ c0 rfl m
  have he : eff [.sub 71 X Y, .sub 71 71 64] m = upd m 71 (wd W (a - b - 1)) := by
    simp only [eff, eff1]
    rw [upd_upd, upd_same, upd_ne _ _ (show (64 : ℤ) ≠ 71 by norm_num), hX, hY, h64, wd_sub, wd_sub]
  rw [he] at s0
  have s2 := steps_bltz c2 (upd m 71 (wd W (a - b - 1)))
  rw [upd_same, toInt_wd hW hR] at s2
  have := steps_trans s0 s2
  split_ifs at this ⊢ with h <;> exact this
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_LL_step {p : ℕ} (hc : CodeAt code p (segLL p)) (i : ℕ) (hi : (i : ℤ) < μ3 9)
    (m : ℤ → BitVec W) (hm : LInv (KK k) (BASE mm) (loadWords W' (stagedWords mm μ3)) m1 i m) :
    Reach code 12 p m p (LInv (KK k) (BASE mm) (loadWords W' (stagedWords mm μ3)) m1 (i + 1)) := by
  obtain ⟨hC, m72, m73, m74, hrep, hzero, hkeep⟩ := hm
  have hC' := hC
  obtain ⟨c64, c65, c66, c67, c68⟩ := hC'
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have h9le := C.h9
  have hμ9 := (C.hμ 9).1
  have hB : (BASE mm : ℤ) = 7 * mm + 200 := by simp [BASE]
  have hmm : (mm : ℤ) ≤ s := by have := C.hs; omega
  have hi0 : (0 : ℤ) ≤ i := by positivity
  have m9 : m 9 = wd W (μ3 9) := by
    rw [hkeep 9 (keep_of hK (by norm_num) (by linarith) (by norm_num))]
    exact C.cell 9 (by push_cast; nlinarith)
  have c0 : CodeAt code p [.sub 71 9 72, .sub 71 71 64, .bltz 71 (p + 12)] := codeAt_sub hc 0 3
  have s0 := run_test c0 m m9 m72 c64 hW (C.inR (by nlinarith) (by nlinarith))
  rw [if_neg (by omega)] at s0
  set u1 := upd m 71 (wd W (μ3 9 - i - 1)) with hu1
  have c3 : CodeAt code (p + 3) [.load 75 73, .mul 76 75 65, .store 74 76, .add 76 74 64,
      .store 76 75, .add 73 73 68, .add 74 74 65, .add 72 72 64] := codeAt_sub hc 3 8
  have c11 : CodeAt code (p + 11) [.bltz 66 p] := codeAt_sub hc 11 1
  have s3 := steps_list _ c3 rfl u1
  set a_s : ℤ := (BASE mm : ℤ) + 32 + 64 * i with has
  have has' : a_s = ((cell mm rSTG i : ℕ) : ℤ) := by simp [has, cell, rSTG]
  have has_lt : a_s ≤ 2 ^ 20 * (s : ℤ) := by rw [has, hB]; nlinarith
  set v := μ3 (cell mm rSTG i) with hv
  have hvb := C.hμ (cell mm rSTG i)
  have ms : m a_s = wd W v := by
    rw [hkeep a_s (keep_of hK (by rw [has, hB]; nlinarith) (by nlinarith) (by rw [has, hB]; omega)),
      has']
    exact C.cell _ (by rw [← has']; exact has_lt)
  have fi := E.img_far (i : ℤ)
  have tas : (wd W a_s).toInt = a_s := C.toInt (by nlinarith) (by nlinarith)
  have tiK : (wd W (i * KK k)).toInt = i * KK k := C.toInt (by nlinarith) (by nlinarith)
  have tiK1 : (wd W (i * KK k + 1)).toInt = i * KK k + 1 := C.toInt (by nlinarith) (by nlinarith)
  have hne : (i : ℤ) * KK k ≠ i * KK k + 1 := by omega
  have hw : eff [.load 75 73, .mul 76 75 65, .store 74 76, .add 76 74 64,
      .store 76 75, .add 73 73 68, .add 74 74 65, .add 72 72 64] u1 =
      upd (upd (upd (upd (upd (upd (upd (upd u1 75 (wd W v)) 76 (wd W (v * KK k))) (i * KK k)
        (wd W (v * KK k))) 76 (wd W (i * KK k + 1))) (i * KK k + 1) (wd W v)) 73
        (wd W (a_s + 64))) 74 (wd W ((i + 1) * KK k))) 72 (wd W (i + 1)) := by
    simp only [eff]
    have e1 : eff1 (.load 75 73) u1 = upd u1 75 (wd W v) := by
      simp (disch := omega) only [eff1, hu1, upd_ne, m73, tas, ms]
    have e2 : eff1 (.mul 76 75 65) (upd u1 75 (wd W v)) =
        upd (upd u1 75 (wd W v)) 76 (wd W (v * KK k)) := by
      simp (disch := omega) only [eff1, hu1, upd_ne, upd_same, c65, wd_mul]
    rw [e1, e2]
    have e3 : ∀ M : ℤ → BitVec W, M 74 = wd W (i * KK k) → M 76 = wd W (v * KK k) →
        eff1 (.store 74 76) M = upd M (i * KK k) (wd W (v * KK k)) := by
      intro M h1 h2; simp only [eff1, h1, h2, tiK]
    rw [e3 _ (by simp (disch := omega) only [hu1, upd_ne, m74]) (by simp only [upd_same])]
    have e4 : ∀ M : ℤ → BitVec W, M 74 = wd W (i * KK k) → M 64 = wd W 1 →
        eff1 (.add 76 74 64) M = upd M 76 (wd W (i * KK k + 1)) := by
      intro M h1 h2; simp only [eff1, h1, h2, wd_add]
    rw [e4 _ (by simp (disch := omega) only [hu1, upd_ne, m74])
      (by simp (disch := omega) only [hu1, upd_ne, c64])]
    have e5 : ∀ M : ℤ → BitVec W, M 76 = wd W (i * KK k + 1) → M 75 = wd W v →
        eff1 (.store 76 75) M = upd M (i * KK k + 1) (wd W v) := by
      intro M h1 h2; simp only [eff1, h1, h2, tiK1]
    rw [e5 _ (by simp only [upd_same]) (by simp (disch := omega) only [upd_ne, upd_same])]
    have e6 : ∀ M : ℤ → BitVec W, M 73 = wd W a_s → M 68 = wd W 64 →
        eff1 (.add 73 73 68) M = upd M 73 (wd W (a_s + 64)) := by
      intro M h1 h2; simp only [eff1, h1, h2, wd_add]
    rw [e6 _ (by simp (disch := omega) only [hu1, upd_ne, m73])
      (by simp (disch := omega) only [hu1, upd_ne, c68])]
    have e7 : ∀ M : ℤ → BitVec W, M 74 = wd W (i * KK k) → M 65 = wd W (KK k) →
        eff1 (.add 74 74 65) M = upd M 74 (wd W ((i + 1) * KK k)) := by
      intro M h1 h2; simp only [eff1, h1, h2, wd_add]; congr 2; ring
    rw [e7 _ (by simp (disch := omega) only [hu1, upd_ne, m74])
      (by simp (disch := omega) only [hu1, upd_ne, c65])]
    have e8 : ∀ M : ℤ → BitVec W, M 72 = wd W i → M 64 = wd W 1 →
        eff1 (.add 72 72 64) M = upd M 72 (wd W (i + 1)) := by
      intro M h1 h2; simp only [eff1, h1, h2, wd_add]
    rw [e8 _ (by simp (disch := omega) only [hu1, upd_ne, m72])
      (by simp (disch := omega) only [hu1, upd_ne, c64])]
  rw [hw] at s3
  set w := upd (upd (upd (upd (upd (upd (upd (upd u1 75 (wd W v)) 76 (wd W (v * KK k))) (i * KK k)
        (wd W (v * KK k))) 76 (wd W (i * KK k + 1))) (i * KK k + 1) (wd W v)) 73
        (wd W (a_s + 64))) 74 (wd W ((i + 1) * KK k))) 72 (wd W (i + 1)) with hwd
  have s11 := steps_bltz_t c11 w (by
    rw [show w 66 = wd W (-1) by simp (disch := omega) only [hwd, hu1, upd_ne, c66]]
    rw [C.toInt (by nlinarith) (by nlinarith)]; norm_num)
  refine reach_of_steps (steps_cast (steps_trans (steps_trans s0 s3) s11) rfl rfl) le_rfl ?_
  have wfr : ∀ x, (x < 71 ∨ 76 < x) → x ≠ i * KK k → x ≠ i * KK k + 1 → w x = m x := by
    intro x hx h1 h2
    simp (disch := omega) only [hwd, hu1, upd_ne]
  have hfar := fun (a : ℤ) => E.img_far a
  refine ⟨?_, ?_, ?_, ?_, fun a ha0 ha => ?_, fun a ha => ?_, fun x hx => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [wfr _ (by omega) (by omega) (by omega)] <;> assumption
  · simp (disch := omega) only [hwd, upd_same]; push_cast; try rfl
  · simp (disch := omega) only [hwd, upd_ne, upd_same]; push_cast; rw [has]; ring_nf
  · simp (disch := omega) only [hwd, upd_ne, upd_same]; push_cast; try rfl
  · by_cases hai : a = i
    · subst hai
      have hl0 : loadWords W' (stagedWords mm μ3) (i : ℤ) = wd W' v := by
        rw [mA0_val, if_pos ⟨hi0, by omega⟩]; simp [hv]
      refine ⟨?_, ?_⟩
      · rw [hl0]
        simp (disch := omega) only [hwd, upd_ne, upd_same]
        apply E.wd_shift
        have := toInt_dvd_sub (wd W' v) v rfl
        rw [← dvd_neg]; simpa using this
      · rw [hl0]
        simp (disch := omega) only [hwd, upd_ne, upd_same]
        exact E.lo_wd v
    · have hn := E.img_ne hai
      have hf := hfar a
      have := hrep a ha0 (by push_cast at ha; omega)
      unfold RepCell at this ⊢
      rw [wfr _ (by omega) hn.1 hn.2.1, wfr _ (by omega) hn.2.2.1 hn.2.2.2]
      exact this
  · have hai : a ≠ i := fun h => ha ⟨by omega, by push_cast; omega⟩
    have hn := E.img_ne hai
    have hf := hfar a
    rw [wfr _ (by omega) hn.1 hn.2.1, wfr _ (by omega) hn.2.2.1 hn.2.2.2]
    exact hzero a (fun h => ha ⟨h.1, by push_cast; omega⟩)
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    unfold isScr at hx2
    rw [wfr _ (by omega) (hx3 i).1 (hx3 i).2]
    exact hkeep x ⟨hx1, hx2, hx3⟩
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem blocks_length (A : List Instr) (E0 : ℕ) : (blocks A E0).length = A.length * blkL A := by
  unfold blocks
  have : ∀ l : List Instr, (∀ x ∈ l, bodyLen x ≤ blkL A) →
      (l.map (fun ins => padTo (blkL A) (body (tgtOf A E0) (haltOf A E0) ins))).flatten.length =
        l.length * blkL A := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
      rw [ih (fun y hy => hl y (by simp [hy])), padTo_length (by rw [body_length]; exact hl x (by simp))]
      ring
  exact this A (fun x hx => bodyLen_le hx)
theorem emu_parts {code A : List Instr} {E0 : ℕ} (h : CodeAt code E0 (emu A E0)) :
    CodeAt code E0 (segS E0) ∧ CodeAt code (E0 + 4) segP1 ∧ CodeAt code (E0 + 62) (segKL (E0 + 62)) ∧
    CodeAt code (E0 + 66) segP2 ∧ CodeAt code (E0 + 71) (segLL (E0 + 71)) ∧
    CodeAt code (bs0 E0) (blocks A E0) ∧ CodeAt code (haltOf A E0) segD1 ∧
    CodeAt code (haltOf A E0 + 5) (segHL (haltOf A E0 + 5)) ∧ CodeAt code (haltOf A E0 + 12) segD2 ∧
    CodeAt code (haltOf A E0 + 16) (segOL (haltOf A E0 + 16)) ∧
    CodeAt code (haltOf A E0 + 45) segFIN := by
  unfold emu at h
  simp only [List.append_assoc] at h
  have h1 := codeAt_right' h (q := E0 + 4) rfl
  have h2 := codeAt_right' h1 (q := E0 + 62) rfl
  have h3 := codeAt_right' h2 (q := E0 + 66) rfl
  have h4 := codeAt_right' h3 (q := E0 + 71) rfl
  have h5 := codeAt_right' h4 (q := bs0 E0) rfl
  have h6 := codeAt_right' h5 (q := haltOf A E0) (by rw [blocks_length]; rfl)
  have h7 := codeAt_right' h6 (q := haltOf A E0 + 5) rfl
  have h8 := codeAt_right' h7 (q := haltOf A E0 + 12) rfl
  have h9 := codeAt_right' h8 (q := haltOf A E0 + 16) rfl
  have h10 := codeAt_right' h9 (q := haltOf A E0 + 45) rfl
  exact ⟨codeAt_left h, codeAt_left h1, codeAt_left h2, codeAt_left h3, codeAt_left h4,
    codeAt_left h5, codeAt_left h6, codeAt_left h7, codeAt_left h8, codeAt_left h9, h10⟩
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
def PPost (K : ℤ) (mA : ℤ → BitVec W') (m1 m : ℤ → BitVec W) : Prop :=
  Rep K m mA ∧ Cst K m ∧ ∀ x, Keep K x → m x = m1 x
theorem run_LL {p : ℕ} (hc : CodeAt code p (segLL p)) (m : ℤ → BitVec W)
    (hm : LInv (KK k) (BASE mm) (loadWords W' (stagedWords mm μ3)) m1 0 m) :
    Reach code ((μ3 9).toNat * 12 + 3) p m (p + 12)
      (PPost (KK k) (loadWords W' (stagedWords mm μ3)) m1) := by
  have hμ9 := (C.hμ 9).1
  refine loop_rule (fun i hi m hm => run_LL_step C hc i (by omega) m hm) ?_ m hm
  intro m hm
  obtain ⟨hC, m72, m73, m74, hrep, hzero, hkeep⟩ := hm
  have hC' := hC
  obtain ⟨c64, c65, c66, c67, c68⟩ := hC'
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have h9le := C.h9
  have m9 : m 9 = wd W (μ3 9) := by
    rw [hkeep 9 (keep_of hK (by norm_num) (by linarith) (by norm_num))]
    exact C.cell 9 (by push_cast; nlinarith)
  have c0 : CodeAt code p [.sub 71 9 72, .sub 71 71 64, .bltz 71 (p + 12)] := codeAt_sub hc 0 3
  have hcast : (((μ3 9).toNat : ℕ) : ℤ) = μ3 9 := Int.toNat_of_nonneg hμ9
  have s0 := run_test c0 m m9 m72 c64 hW (C.inR (by rw [hcast]; nlinarith) (by rw [hcast]; nlinarith))
  rw [if_pos (by rw [hcast]; omega)] at s0
  refine reach_of_steps s0 le_rfl ⟨fun a => ?_, ?_, fun x hx => ?_⟩
  · have hf := E.img_far a
    unfold RepCell
    rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]
    by_cases ha : 0 ≤ a ∧ a < ((μ3 9).toNat : ℤ)
    · exact hrep a ha.1 ha.2
    · obtain ⟨z1, z2⟩ := hzero a ha
      have : loadWords W' (stagedWords mm μ3) a = 0 := by
        rw [mA0_val, if_neg (by omega)]
      rw [this, z1, z2]
      simp [wd]
  · obtain ⟨_, _, _, _, _⟩ := hC
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [upd_ne _ _ (by norm_num)] <;> assumption
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    unfold isScr at hx2
    rw [upd_ne _ _ (by omega)]
    exact hkeep x ⟨hx1, hx2, hx3⟩
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_pre {A : List Instr} {E0 : ℕ} (hcode : CodeAt code E0 (emu A E0)) (h8 : μ3 8 = 0) :
    Reach code (3 + 58 + (k * 4 + 2) + 5 + ((μ3 9).toNat * 12 + 3)) E0 m1 (bs0 E0)
      (PPost (KK k) (loadWords W' (stagedWords mm μ3)) m1) := by
  obtain ⟨hS, hP1, hKL, hP2, hLL, -⟩ := emu_parts hcode
  have E := C.E
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hmm : (mm : ℤ) ≤ s := by have := C.hs; omega
  have hnn : (nn : ℤ) ≤ s := by have := C.hs; omega
  have s0 := run_S0 C hS h8
  set mS := upd m1 (-3) (wd W (μ3 8 - 1)) with hmS
  have mS_fr : ∀ x, x ≠ -3 → mS x = m1 x := fun x hx => upd_ne _ _ hx
  have c2 : m1 2 = wd W nn := by
    have := C.cell 2 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; rw [this, C.h2]
  have c3 : m1 3 = wd W mm := by
    have := C.cell 3 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; rw [this, C.h3]
  have c4 : m1 4 = wd W (BASE mm) := by
    have := C.cell 4 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; rw [this, C.h4]
  obtain ⟨ma, s1, a64, a65, a66, a67, a68, a70, afr⟩ := run_P1 C hP1 mS
    (by rw [mS_fr 2 (by norm_num), c2]) (by rw [mS_fr 3 (by norm_num), c3])
  refine reach_mono (T := 3 + (58 + ((k * 4 + 2) + (5 + ((μ3 9).toNat * 12 + 3))))) ?_
    (by omega) (fun _ h => h)
  refine reach_seq s0 (reach_seq (steps_cast s1 rfl (show E0 + 4 + 58 = E0 + 62 by omega)) ?_)
  have hKL' := run_KL C hKL ma a65 a66 a70
  refine reach_bind hKL' (fun mb ⟨b65, bfr⟩ => ?_)
  have b4 : mb 4 = wd W (BASE mm) := by
    rw [bfr 4 (by norm_num) (by norm_num), afr 4 (by simp), mS_fr 4 (by norm_num), c4]
  have b67 : mb 67 = wd W 32 := by rw [bfr 67 (by norm_num) (by norm_num), a67]
  obtain ⟨s2, d0, d1, d72, d73, d74, dfr⟩ := run_P2 C hP2 mb b4 b67
  refine reach_seq (steps_cast s2 rfl (show E0 + 66 + 5 = E0 + 71 by omega)) ?_
  set mc := eff segP2 mb with hmc
  have cfr : ∀ x, x ≠ -3 → ¬ isScr x → x ≠ 0 → x ≠ 1 → mc x = m1 x := by
    intro x h1 h2 h3 h4
    unfold isScr at h2
    rw [dfr x (by simp; omega), bfr x (by omega) (by omega), afr x (by simp; omega), mS_fr x h1]
  have hLL' := run_LL C hLL mc ?_
  · exact reach_pos hLL' (by unfold bs0; omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [d72]; simp, by rw [d73]; simp, by rw [d74]; simp,
    fun a h0 h1 => by push_cast at h1; omega, fun a _ => ?_, fun x hx => ?_⟩
  · rw [dfr 64 (by simp), bfr 64 (by norm_num) (by norm_num), a64]
  · rw [dfr 65 (by simp), b65]
  · rw [dfr 66 (by simp), bfr 66 (by norm_num) (by norm_num), a66]
  · rw [dfr 67 (by simp), b67]
  · rw [dfr 68 (by simp), bfr 68 (by norm_num) (by norm_num), a68]
  · by_cases ha : a = 0
    · subst ha; simp [d0, d1]
    · have hf := E.img_far a
      have hz := C.hz
      have hKk : KK k = (2 : ℤ) ^ k := rfl
      rcases lt_or_gt_of_ne ha with ha | ha
      · have : a * KK k ≤ -KK k := by nlinarith
        rw [cfr _ (by omega) (by unfold isScr; omega) (by omega) (by omega),
          cfr _ (by omega) (by unfold isScr; omega) (by omega) (by omega)]
        exact ⟨hz _ (Or.inr (by rw [← hKk]; omega)), hz _ (Or.inr (by rw [← hKk]; omega))⟩
      · have : KK k ≤ a * KK k := by nlinarith
        rw [cfr _ (by omega) (by unfold isScr; omega) (by omega) (by omega),
          cfr _ (by omega) (by unfold isScr; omega) (by omega) (by omega)]
        exact ⟨hz _ (Or.inl (by rw [← hKk]; omega)), hz _ (Or.inl (by rw [← hKk]; omega))⟩
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    have h0 := hx3 0
    simp only [zero_mul, zero_add] at h0
    exact cfr x (by omega) hx2 h0.1 h0.2
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
variable {W : ℕ} {code : List Instr}
theorem run_D1 {p : ℕ} {K : ℤ} (hc : CodeAt code p segD1) (m : ℤ → BitVec W)
    (h64 : m 64 = wd W 1) (h65 : m 65 = wd W K) :
    Steps code 5 ⟨p, m⟩ ⟨p + 5, eff segD1 m⟩ ∧ eff segD1 m 84 = wd W K ∧
      eff segD1 m 85 = wd W 1 ∧ eff segD1 m 72 = wd W 0 ∧
      ∀ x, x ∉ [84, 85, 72] → eff segD1 m x = m x := by
  refine ⟨steps_list _ hc (by simp [segD1, isStraight]) m, ?_, ?_, ?_,
    fun x hx => eff_frame [84, 85, 72] _ (by simp [segD1, dstAmong]) m x hx⟩ <;>
  simp only [segD1, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self, wd_zero, h64, h65,
    wd_add, zero_add]
theorem run_D2 {p : ℕ} {K L B : ℤ} (hc : CodeAt code p segD2) (m : ℤ → BitVec W)
    (h9 : m 9 = wd W L) (h65 : m 65 = wd W K) (h4 : m 4 = wd W B) (h67 : m 67 = wd W 32)
    (h64 : m 64 = wd W 1) :
    Steps code 4 ⟨p, m⟩ ⟨p + 4, eff segD2 m⟩ ∧ eff segD2 m 73 = wd W (L * K) ∧
      eff segD2 m 86 = wd W (B + 33) ∧ eff segD2 m 87 = wd W 0 ∧
      ∀ x, x ∉ [73, 86, 87] → eff segD2 m x = m x := by
  refine ⟨steps_list _ hc (by simp [segD2, isStraight]) m, ?_, ?_, ?_,
    fun x hx => eff_frame [73, 86, 87] _ (by simp [segD2, dstAmong]) m x hx⟩ <;>
  simp only [segD2, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self, wd_zero, h64, h65,
    h9, h4, h67, wd_add, wd_mul, add_assoc, Int.reduceAdd]
variable {W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1)
include C
theorem run_HL {p J : ℕ} (hc : CodeAt code p (segHL p)) (hJ : 2 ^ J ≤ 8 * s) (mh : ℤ → BitVec W)
    (h11 : mh 11 = wd W J) (h64 : mh 64 = wd W 1) (h66 : mh 66 = wd W (-1))
    (h84 : mh 84 = wd W (KK k)) (h85 : mh 85 = wd W 1) (h72 : mh 72 = wd W 0) :
    Reach code (J * 7 + 3) p mh (p + 7) (fun m => m 84 = wd W (2 ^ J * KK k) ∧
      m 85 = wd W (2 ^ J) ∧ ∀ x, x ∉ [71, 72, 84, 85] → m x = mh x) := by
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hJ' : (J : ℤ) < 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self
  have hJs : (2 : ℤ) ^ J ≤ 8 * s := by exact_mod_cast hJ
  have c0 : CodeAt code p [.sub 71 11 72, .sub 71 71 64, .bltz 71 (p + 7)] := codeAt_sub hc 0 3
  have c3 : CodeAt code (p + 3) [.add 84 84 84, .add 85 85 85, .add 72 72 64] := codeAt_sub hc 3 3
  have c6 : CodeAt code (p + 6) [.bltz 66 p] := codeAt_sub hc 6 1
  let Inv : ℕ → (ℤ → BitVec W) → Prop := fun i m =>
    m 84 = wd W (2 ^ i * KK k) ∧ m 85 = wd W (2 ^ i) ∧ m 72 = wd W i ∧
      ∀ x, x ∉ [71, 72, 84, 85] → m x = mh x
  refine loop_rule (Inv := Inv) (c := 7) (c' := 3) ?_ ?_ mh
    ⟨by rw [h84]; simp, by rw [h85]; simp, by rw [h72]; simp, fun _ _ => rfl⟩
  · intro i hi m hm
    obtain ⟨m84, m85, m72, mfr⟩ := hm
    have hi' : (2 : ℤ) ^ i < 2 ^ J := pow_lt_pow_right₀ (by norm_num) hi
    have s0 := run_test c0 m (by rw [mfr 11 (by simp), h11]) m72 (by rw [mfr 64 (by simp), h64]) hW
      (C.inR (by push_cast; nlinarith) (by push_cast; nlinarith))
    rw [if_neg (by omega)] at s0
    set u := upd m 71 (wd W (J - i - 1)) with hu
    have s3 := steps_list _ c3 rfl u
    set u2 := eff [.add 84 84 84, .add 85 85 85, .add 72 72 64] u with hu2
    have u66 : u2 66 = wd W (-1) := by
      simp only [hu2, hu, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [mfr 66 (by simp), h66]
    have s6 := steps_bltz_t c6 u2 (by rw [u66, C.toInt (by nlinarith) (by nlinarith)]; norm_num)
    refine reach_of_steps (steps_cast (steps_trans (steps_trans s0 s3) s6) rfl rfl) le_rfl
      ⟨?_, ?_, ?_, fun x hx => ?_⟩
    · simp only [hu2, hu, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, m84, wd_add]
      congr 1; rw [pow_succ]; ring
    · simp only [hu2, hu, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, m85, wd_add]
      congr 1; rw [pow_succ]; ring
    · simp only [hu2, hu, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, m72, wd_add]
      rw [mfr 64 (by simp), h64, wd_add]; push_cast; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [hu2, hu, eff, eff1, upd_apply, if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2.1,
        if_neg hx.2.2.2]
      exact mfr x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
  · intro m hm
    obtain ⟨m84, m85, m72, mfr⟩ := hm
    have s0 := run_test c0 m (by rw [mfr 11 (by simp), h11]) m72 (by rw [mfr 64 (by simp), h64]) hW
      (C.inR (by push_cast; nlinarith) (by push_cast; nlinarith))
    rw [if_pos (by omega)] at s0
    refine reach_of_steps s0 le_rfl ⟨?_, ?_, fun x hx => ?_⟩
    · rw [upd_ne _ _ (by norm_num), m84]
    · rw [upd_ne _ _ (by norm_num), m85]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [upd_ne _ _ hx.1]
      exact mfr x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
end ForgetAlt.FA.EMU
end


