-- Prove2me | Definitions.hex_6d.hex_c7.Def_ForgetAltPkE_L04_003
-- name    : ForgetAltPkE_L04_003
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:26:01.578185+00:00
-- url     : https://prove2.me/theorems/6dc797e1-5ca9-44b3-aaef-aa29791efecd
-- title:
--   Forgetting Alternation packaged proof, part 04_003
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkE_L04_003` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_75.hex_1d.Def_ForgetAltPkE_L03_002
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
def OInv {W W' : ℕ} (K : ℤ) (Lin J : ℕ) (B : ℤ) (mA : ℤ → BitVec W') (m1 : ℤ → BitVec W) (kk : ℕ)
    (m : ℤ → BitVec W) : Prop :=
  Rep K m mA ∧ Cst K m ∧ m 73 = wd W (((Lin + kk : ℕ) : ℤ) * K) ∧ m 86 = wd W (B + 33 + 64 * kk) ∧
    m 87 = wd W kk ∧ m 84 = wd W (2 ^ J * K) ∧ m 85 = wd W (2 ^ J) ∧
    (∀ j : ℕ, j < kk → m (B + 33 + 64 * j) =
      wd W (clampDec (2 ^ J) (mA ((Lin + j : ℕ) : ℤ)).toInt)) ∧
    ∀ x, Keep K x → (∀ j : ℕ, j < kk → x ≠ B + 33 + 64 * j) → m x = m1 x
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_OL_step {p : ℕ} (hc : CodeAt code p (segOL p)) (mA : ℤ → BitVec W') (kk : ℕ)
    (hkk : (kk : ℤ) < μ3 10) (m : ℤ → BitVec W)
    (hm : OInv (KK k) (μ3 9).toNat (μ3 11).toNat (BASE mm) mA m1 kk m) :
    Reach code ((μ3 11).toNat * 11 + 30) p m p
      (OInv (KK k) (μ3 9).toNat (μ3 11).toNat (BASE mm) mA m1 (kk + 1)) := by
  obtain ⟨hR, hC, m73, m86, m87, m84, m85, mdec, mfr⟩ := hm
  have hC' := hC
  obtain ⟨c64, c65, c66, c67, c68⟩ := hC'
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hmm : (mm : ℤ) ≤ s := by have := C.hs; omega
  have hB : (BASE mm : ℤ) = 7 * mm + 200 := by simp [BASE]
  have h9 := C.h9
  have h10 := C.h10
  have h11 := C.h11
  have hμ9 := (C.hμ 9).1
  have hμ10 := (C.hμ 10).1
  have hμ11 := (C.hμ 11).1
  set J := (μ3 11).toNat with hJd
  set Lin := (μ3 9).toNat with hLin
  have hJ' : (J : ℤ) = μ3 11 := Int.toNat_of_nonneg hμ11
  have hLin' : (Lin : ℤ) = μ3 9 := Int.toNat_of_nonneg hμ9
  have hJs : (2 : ℤ) ^ J ≤ 8 * s := by exact_mod_cast h11
  have hJ1 : (J : ℤ) < 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self
  have hdec_ne : ∀ (x : ℤ), 2 ≤ x → x < 128 → ∀ j : ℕ, j < kk → x ≠ (BASE mm : ℤ) + 33 + 64 * j :=
    fun x _ h2 j _ => by rw [hB]; omega
  have m10 : m 10 = wd W (μ3 10) := by
    rw [mfr 10 (keep_of hK (by norm_num) (by linarith) (by norm_num)) (hdec_ne 10 (by norm_num)
      (by norm_num))]
    have := C.cell 10 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; exact this
  have m11 : m 11 = wd W J := by
    rw [mfr 11 (keep_of hK (by norm_num) (by linarith) (by norm_num)) (hdec_ne 11 (by norm_num)
      (by norm_num)), hJ']
    have := C.cell 11 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; exact this
  have c0 : CodeAt code p [.sub 71 10 87, .sub 71 71 64, .bltz 71 (p + 29)] := codeAt_sub hc 0 3
  have s0 := run_test c0 m m10 m87 c64 hW (C.inR (by nlinarith) (by nlinarith))
  rw [if_neg (by omega)] at s0
  set u0 := upd m 71 (wd W (μ3 10 - kk - 1)) with hu0
  have u0fr : ∀ z, z ≠ 71 → u0 z = m z := fun z hz => upd_ne _ _ hz
  set a : ℤ := ((Lin + kk : ℕ) : ℤ) with ha
  set d : ℤ := (BASE mm : ℤ) + 33 + 64 * kk with hd
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 16 * s := by rw [ha]; push_cast; omega
  have hd0 : 128 ≤ d := by rw [hd, hB]; omega
  have hd1 : d ≤ 2 ^ 20 * s := by rw [hd, hB]; nlinarith
  have hfa := E.img_far a
  have hword := run_word C hc h11 (E.inR_x (mA a)).1 ha0 ha1 hd0 hd1 u0
    (by rw [u0fr 73 (by norm_num), m73]) (by rw [u0fr _ (by omega), (hR a).1])
    (by rw [u0fr 11 (by norm_num), m11]) (by rw [u0fr 64 (by norm_num), c64])
    (by rw [u0fr 66 (by norm_num), c66]) (by rw [u0fr 84 (by norm_num), m84])
    (by rw [u0fr 85 (by norm_num), m85]) (by rw [u0fr 86 (by norm_num), m86])
  refine reach_mono (reach_seq s0 (reach_bind (T₂ := 4) hword (fun un ⟨und, unfr⟩ => ?_)))
    (by omega) (fun _ h => h)
  have c25 : CodeAt code (p + 25) [.add 73 73 65, .add 86 86 68, .add 87 87 64] := codeAt_sub hc 25 3
  have c28 : CodeAt code (p + 28) [.bltz 66 p] := codeAt_sub hc 28 1
  have s25 := steps_list _ c25 rfl un
  set w := eff [.add 73 73 65, .add 86 86 68, .add 87 87 64] un with hw
  have wfr : ∀ z, z ∉ [73, 86, 87] → w z = un z := fun z hz =>
    eff_frame [73, 86, 87] _ (by simp [dstAmong]) un z hz
  have hunm : ∀ z, z ∉ [71, 88, 89, 90, 91] → z ≠ d → un z = m z := fun z hz hzd => by
    rw [unfr z hz hzd, u0fr z (by simp at hz; omega)]
  have hwm : ∀ z, (z < 71 ∨ 91 < z) → z ≠ d → w z = m z := fun z hz hzd => by
    rw [wfr z (by simp; omega), hunm z (by simp; omega) hzd]
  have w66 : (w 66).toInt = -1 := by
    rw [hwm 66 (by norm_num) (by omega), c66]; exact C.toInt (by nlinarith) (by nlinarith)
  have s28 := steps_bltz_t c28 w (by rw [w66]; norm_num)
  refine reach_of_steps (steps_cast (steps_trans s25 s28) rfl rfl) le_rfl ?_
  have hdK : Keep (KK k) d := keep_of hK (by omega) (by nlinarith) (by omega)
  refine ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun x hx hxj => ?_⟩
  · have hf := E.img_far b
    unfold RepCell
    rw [hwm _ (by omega) (hdK.2.2 b).1.symm, hwm _ (by omega) (hdK.2.2 b).2.symm]
    exact hR b
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hwm _ (by norm_num) (by omega)] <;> assumption
  · simp only [hw, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
    rw [hunm 73 (by simp) (by omega), m73, hunm 65 (by simp) (by omega), c65, wd_add]
    congr 1; simp only [ha]; push_cast; ring
  · simp only [hw, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
    rw [hunm 86 (by simp) (by omega), m86, hunm 68 (by simp) (by omega), c68, wd_add]
    first | (congr 1; done) | (congr 1; push_cast; ring)
  · simp only [hw, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
    rw [hunm 87 (by simp) (by omega), m87, hunm 64 (by simp) (by omega), c64, wd_add]
    push_cast; rfl
  · rw [wfr 84 (by simp), hunm 84 (by simp) (by omega), m84]
  · rw [wfr 85 (by simp), hunm 85 (by simp) (by omega), m85]
  · by_cases hjk : j = kk
    · subst hjk
      rw [wfr _ (by simp; omega), und]
    · have hjd : (BASE mm : ℤ) + 33 + 64 * j ≠ d := by rw [hd]; push_cast; omega
      rw [hwm _ (by omega) hjd]
      exact mdec j (by omega)
  · have hxd : x ≠ d := hxj kk (by omega)
    obtain ⟨hx1, hx2, hx3⟩ := hx
    unfold isScr at hx2
    rw [hwm x (by omega) hxd]
    exact mfr x ⟨hx1, hx2, hx3⟩ (fun j hj => hxj j (by omega))
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
def zeroL (n : ℕ) : List Instr :=
  (List.range n).map (fun i : ℕ => Instr.sub ((i : ℤ) + 64) ((i : ℤ) + 64) ((i : ℤ) + 64))
theorem zeroScr_eq : zeroScr = zeroL 64 := by
  unfold zeroScr zeroL
  simp
  generalize List.range 64 = l
  induction l with
  | nil => rfl
  | cons a l ih => simp_all
theorem eff_zeroGen {W : ℕ} (n : ℕ) (m : ℤ → BitVec W) (x : ℤ) :
    eff (zeroL n) m x = if 64 ≤ x ∧ x < 64 + n then 0 else m x := by
  induction n generalizing m with
  | zero => simp [eff, zeroL]
  | succ n ih =>
    rw [zeroL, List.range_succ, List.map_append, eff_append, ← zeroL]
    simp only [List.map_cons, List.map_nil, eff, eff1, upd_apply, sub_self]
    rw [ih]
    by_cases h1 : x = (n : ℤ) + 64
    · rw [if_pos h1, if_pos ⟨by omega, by push_cast; omega⟩]
    · rw [if_neg h1]
      by_cases h2 : 64 ≤ x ∧ x < 64 + n
      · rw [if_pos h2, if_pos ⟨h2.1, by push_cast; omega⟩]
      · rw [if_neg h2, if_neg (by push_cast; omega)]
theorem zeroScr_straight : zeroScr.all isStraight = true := by
  simp [zeroScr, List.all_eq_true, isStraight]
def finL : List Instr :=
  ([.sub 0 0 0, .sub 1 1 1] ++ zeroScr) ++ [.sub (-3) (-3) (-3), .one (-4), .sub (-3) (-3) (-4), .one (-1)]
theorem segFIN_eq : segFIN = finL ++ [.bltz (-3) 0] := by simp [segFIN, finL]
theorem eff_finL {W : ℕ} (m : ℤ → BitVec W) (x : ℤ) :
    eff finL m x = if x = -1 then wd W 1 else if x = -3 then wd W (-1) else
      if x = -4 then wd W 1 else if x = 0 ∨ x = 1 ∨ (64 ≤ x ∧ x < 128) then 0 else m x := by
  unfold finL
  rw [eff_append, eff_append, zeroScr_eq]
  simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self]
  by_cases h1 : x = -1
  · subst h1; simp [wd]
  by_cases h3 : x = -3
  · subst h3; simp only [Int.reduceEq, ↓reduceIte, wd_zero, wd_one, wd_sub, Int.reduceSub]
  by_cases h4 : x = -4
  · subst h4; simp [wd]
  simp only [h1, h3, h4, if_false]
  rw [eff_zeroGen]
  simp only [upd_apply]
  by_cases h0 : x = 0
  · subst h0; simp
  by_cases h01 : x = 1
  · subst h01; simp
  simp only [h0, h01, if_false, false_or]
  norm_num
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_FIN {p : ℕ} (hc : CodeAt code p segFIN) (m : ℤ → BitVec W) :
    Steps code 71 ⟨p, m⟩ ⟨0, eff finL m⟩ := by
  rw [segFIN_eq] at hc
  have s0 := steps_list _ (codeAt_left hc) (by
    simp only [finL, List.all_append, zeroScr_straight]; rfl) m
  have c1 := codeAt_right hc
  have hW := C.E.W_pos
  have hK := C.E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have s1 := steps_bltz_t c1 (eff finL m) (by
    rw [eff_finL]; simp only [Int.reduceEq, ↓reduceIte]
    rw [C.toInt (by nlinarith) (by nlinarith)]; norm_num)
  exact steps_cast (steps_trans s0 s1) rfl rfl
theorem run_OL {p : ℕ} (hc : CodeAt code p (segOL p)) (mA : ℤ → BitVec W') (m : ℤ → BitVec W)
    (hm : OInv (KK k) (μ3 9).toNat (μ3 11).toNat (BASE mm) mA m1 0 m) :
    Reach code ((μ3 10).toNat * ((μ3 11).toNat * 11 + 30) + 3) p m (p + 29)
      (OInv (KK k) (μ3 9).toNat (μ3 11).toNat (BASE mm) mA m1 (μ3 10).toNat) := by
  have hμ10 := (C.hμ 10).1
  refine loop_rule (fun i hi m hm => run_OL_step C hc mA i (by omega) m hm) ?_ m hm
  intro m hm
  obtain ⟨hR, hC, m73, m86, m87, m84, m85, mdec, mfr⟩ := hm
  have hC' := hC
  obtain ⟨c64, c65, c66, c67, c68⟩ := hC'
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hB : (BASE mm : ℤ) = 7 * mm + 200 := by simp [BASE]
  have h10 := C.h10
  have m10 : m 10 = wd W (μ3 10) := by
    rw [mfr 10 (keep_of hK (by norm_num) (by linarith) (by norm_num)) (fun j _ => by rw [hB]; omega)]
    have := C.cell 10 (by push_cast; nlinarith); rw [Nat.cast_ofNat] at this; exact this
  have c0 : CodeAt code p [.sub 71 10 87, .sub 71 71 64, .bltz 71 (p + 29)] := codeAt_sub hc 0 3
  have hcast : (((μ3 10).toNat : ℕ) : ℤ) = μ3 10 := Int.toNat_of_nonneg hμ10
  have s0 := run_test c0 m m10 m87 c64 hW (C.inR (by rw [hcast]; nlinarith) (by rw [hcast]; nlinarith))
  rw [if_pos (by rw [hcast]; omega)] at s0
  refine reach_of_steps s0 le_rfl ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun x hx hxj => ?_⟩
  · have hf := E.img_far b
    unfold RepCell; rw [upd_ne _ _ (by omega), upd_ne _ _ (by omega)]; exact hR b
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [upd_ne _ _ (by norm_num)] <;> assumption
  · rw [upd_ne _ _ (by norm_num), m73]
  · rw [upd_ne _ _ (by norm_num), m86]
  · rw [upd_ne _ _ (by norm_num), m87]
  · rw [upd_ne _ _ (by norm_num), m84]
  · rw [upd_ne _ _ (by norm_num), m85]
  · rw [upd_ne _ _ (by rw [hB]; omega)]; exact mdec j hj
  · obtain ⟨hx1, hx2, hx3⟩ := hx
    unfold isScr at hx2
    rw [upd_ne _ _ (by omega)]; exact mfr x ⟨hx1, hx2, hx3⟩ hxj
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem keep_neg2 {K : ℤ} (hK : 256 ≤ K) : Keep K (-2) := by
  refine ⟨le_rfl, by unfold isScr; omega, fun b => ⟨?_, ?_⟩⟩
  · intro h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith
    · subst hb; omega
    · nlinarith
  · intro h
    rcases lt_trichotomy b 0 with hb | hb | hb
    · nlinarith
    · subst hb; omega
    · nlinarith
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_dec {A : List Instr} {E0 : ℕ} (hcode : CodeAt code E0 (emu A E0))
    (mA : ℤ → BitVec W') (m : ℤ → BitVec W) (hm : PPost (KK k) mA m1 m) :
    Reach code (5 + ((μ3 11).toNat * 7 + 3) + 4 +
        ((μ3 10).toNat * ((μ3 11).toNat * 11 + 30) + 3) + 71) (haltOf A E0) m 0
      (fun m2 => (∀ a : ℕ, a < 2 ^ k →
          m2 a = wd W (mu4 mm μ3 (fun j => (mA ((μ3 9).toNat + j : ℕ)).toInt) a)) ∧
        m2 (-1) = wd W 1 ∧ m2 (-2) = m1 (-2)) := by
  obtain ⟨-, -, -, -, -, -, hD1, hHL, hD2, hOL, hFIN⟩ := emu_parts hcode
  obtain ⟨hR, hC, hkeep⟩ := hm
  have hC' := hC
  obtain ⟨c64, c65, c66, c67, c68⟩ := hC'
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hmm : (mm : ℤ) ≤ s := by have := C.hs; omega
  have hB : (BASE mm : ℤ) = 7 * mm + 200 := by simp [BASE]
  have hμ9 := (C.hμ 9).1
  have hμ11 := (C.hμ 11).1
  have hJ' : (((μ3 11).toNat : ℕ) : ℤ) = μ3 11 := Int.toNat_of_nonneg hμ11
  have hLin' : (((μ3 9).toNat : ℕ) : ℤ) = μ3 9 := Int.toNat_of_nonneg hμ9
  have hcellK : ∀ a : ℕ, 2 ≤ a → a < 64 → m a = wd W (μ3 a) := fun a h1 h2 => by
    rw [hkeep a (keep_of hK (by exact_mod_cast h1) (by push_cast; nlinarith) (by push_cast; omega))]
    exact C.cell a (by push_cast; nlinarith)
  have m4 : m 4 = wd W (BASE mm) := by
    have := hcellK 4 (by norm_num) (by norm_num); rw [Nat.cast_ofNat] at this; rw [this, C.h4]
  have m9 : m 9 = wd W (μ3 9) := by
    have := hcellK 9 (by norm_num) (by norm_num); rw [Nat.cast_ofNat] at this; exact this
  have m11 : m 11 = wd W (μ3 11) := by
    have := hcellK 11 (by norm_num) (by norm_num); rw [Nat.cast_ofNat] at this; exact this
  obtain ⟨s1, a84, a85, a72, afr⟩ := run_D1 hD1 m c64 c65
  set ma := eff segD1 m with hma
  have hHL' := run_HL C hHL C.h11 ma (by rw [afr 11 (by simp), m11, hJ'])
    (by rw [afr 64 (by simp), c64]) (by rw [afr 66 (by simp), c66]) a84 a85 a72
  refine reach_mono (T := 5 + (((μ3 11).toNat * 7 + 3) + (4 +
    (((μ3 10).toNat * ((μ3 11).toNat * 11 + 30) + 3) + 71)))) ?_ (by omega) (fun _ h => h)
  refine reach_seq s1 (reach_bind hHL' (fun mb ⟨b84, b85, bfr⟩ => ?_))
  have bma : ∀ z, z ∉ [71, 72, 84, 85] → mb z = m z := fun z hz => by
    rw [bfr z hz, afr z (by simp at hz ⊢; omega)]
  obtain ⟨s2, d73, d86, d87, dfr⟩ := run_D2 (hD2 : CodeAt code (haltOf A E0 + 12) segD2) mb
    (by rw [bma 9 (by simp), m9, ← hLin']) (by rw [bma 65 (by simp), c65])
    (by rw [bma 4 (by simp), m4]) (by rw [bma 67 (by simp), c67]) (by rw [bma 64 (by simp), c64])
  refine reach_seq (steps_cast s2 rfl (show haltOf A E0 + 5 + 7 + 4 = haltOf A E0 + 16 by omega)) ?_
  set mc := eff segD2 mb with hmc
  have cm : ∀ z, (z < 71 ∨ 91 < z) → mc z = m z := fun z hz => by
    rw [dfr z (by simp; omega), bma z (by simp; omega)]
  have hOL' := run_OL C hOL mA mc ?_
  swap
  · refine ⟨fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun x hx _ => ?_⟩
    · have hf := E.img_far b
      unfold RepCell; rw [cm _ (by omega), cm _ (by omega)]; exact hR b
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [cm _ (by norm_num)] <;> assumption
    · rw [d73]; simp
    · rw [d86]; simp
    · rw [d87]; simp
    · rw [dfr 84 (by simp), b84]
    · rw [dfr 85 (by simp), b85]
    · obtain ⟨hx1, hx2, hx3⟩ := hx
      unfold isScr at hx2
      rw [cm x (by omega)]; exact hkeep x ⟨hx1, hx2, hx3⟩
  refine reach_bind (T₂ := 71) hOL' (fun md hmd => ?_)
  have sF := run_FIN C (hFIN : CodeAt code (haltOf A E0 + 16 + 29) segFIN) md
  refine reach_of_steps sF le_rfl ⟨fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, mdec, mfr⟩ := hmd
    rw [eff_finL]
    have ha0 : (0 : ℤ) ≤ a := by positivity
    simp only [show (a : ℤ) ≠ -1 by omega, show (a : ℤ) ≠ -3 by omega, show (a : ℤ) ≠ -4 by omega,
      if_false]
    unfold mu4
    by_cases hz : a = 0 ∨ a = 1 ∨ (64 ≤ a ∧ a < 128)
    · rw [if_pos (by omega), if_pos hz]; simp [wd]
    · rw [if_neg (by omega), if_neg hz]
      by_cases hd : ∃ j, j < (μ3 10).toNat ∧ a = cell mm rDEC j
      · rw [dif_pos hd]
        obtain ⟨j, hj, haj⟩ := id hd
        have hch := Classical.choose_spec hd
        have hcj : Classical.choose hd = j := by
          have e : cell mm rDEC (Classical.choose hd) = cell mm rDEC j := hch.2.symm.trans haj
          simp only [cell, rDEC] at e; exact Nat.eq_of_mul_eq_mul_left (by norm_num) (Nat.add_left_cancel e)
        rw [hcj, haj]
        have := mdec j hj
        simp only [cell, rDEC] at this ⊢
        push_cast
        rw [show ((BASE mm : ℤ) + 33 + 64 * (j : ℤ)) = (BASE mm : ℤ) + 33 + 64 * j from rfl] at this
        convert this using 2
        all_goals simp only [Nat.cast_add]
      · rw [dif_neg hd]
        have hak : (a : ℤ) < KK k := by unfold KK; exact_mod_cast ha
        rw [mfr a (keep_of hK (by omega) hak (by omega)) (fun j hj h => hd ⟨j, hj, by
          simp only [cell, rDEC]; push_cast at h ⊢; omega⟩)]
        exact C.hm a ha
  · rw [eff_finL]; simp
  · obtain ⟨-, -, -, -, -, -, -, mdec, mfr⟩ := hmd
    rw [eff_finL]
    simp only [Int.reduceEq, if_false, false_or, Int.reduceLE, false_and]
    exact mfr (-2) (keep_neg2 hK) (fun j _ => by rw [hB]; omega)
end ForgetAlt.FA.EMU
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
def litM : Instr → ℕ
  | .one i => i.natAbs
  | .add i j k => i.natAbs + j.natAbs + k.natAbs
  | .sub i j k => i.natAbs + j.natAbs + k.natAbs
  | .mul i j k => i.natAbs + j.natAbs + k.natAbs
  | .load i j => i.natAbs + j.natAbs
  | .store i j => i.natAbs + j.natAbs
  | .bltz i _ => i.natAbs
  | _ => 0
def litMax : List Instr → ℕ
  | [] => 0
  | x :: r => litM x + litMax r
theorem litM_le_litMax {A : List Instr} {ins : Instr} (h : ins ∈ A) : litM ins ≤ litMax A := by
  induction A with
  | nil => simp at h
  | cons x r ih =>
    simp only [litMax]
    rcases List.mem_cons.1 h with h | h
    · subst h; omega
    · have := ih h; omega
theorem litOK_of_le {M : ℕ} (ins : Instr) (h : litM ins ≤ M) : litOK M ins := by
  cases ins <;> simp only [litM, litOK] at h ⊢ <;> omega
theorem litOK_A (A : List Instr) : ∀ ins ∈ A, litOK (litMax A) ins :=
  fun ins h => litOK_of_le ins (litM_le_litMax h)
theorem kof_ge {s : ℕ} (hs : 1 ≤ s) : 43 ≤ kof s := by
  unfold kof
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 ^ 42 * s ^ 3)
  · have h2 : 2 ^ 42 ≤ 2 ^ 42 * s ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
    have h3 : 2 ^ 42 < 2 ^ (Nat.log 2 (2 ^ 42 * s ^ 3) + 1) := lt_of_le_of_lt h2 h1
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
theorem kof_le {s : ℕ} (hs : 2 ≤ s) : kof s ≤ 3 * Nat.log 2 s + 45 := by
  rw [kof]
  have h1 : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ 42 * s ^ 3 < 2 ^ (42 + 3 * (Nat.log 2 s + 1)) := by
    have h3 : s ^ 3 < (2 ^ (Nat.log 2 s + 1)) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [show 2 ^ (42 + 3 * (Nat.log 2 s + 1)) = 2 ^ 42 * (2 ^ (Nat.log 2 s + 1)) ^ 3 by
      rw [pow_add, ← pow_mul, mul_comm 3]]
    exact (Nat.mul_lt_mul_left (by positivity)).2 h3
  have := Nat.log_lt_of_lt_pow (by positivity) h2
  omega
theorem env_of {W M s : ℕ} (hs : 2 ≤ s) (hW : (M + 400) * (Nat.log 2 s + 1) ≤ W) :
    Env W (W - kof s) (kof s) M ∧ 64 * (s + M + 1) ≤ 2 ^ (W - kof s - 1) := by
  have hk1 := kof_ge (by omega : 1 ≤ s)
  have hk2 := kof_le hs
  set L := Nat.log 2 s with hL
  have e : (M + 400) * (L + 1) = M * L + M + 400 * L + 400 := by ring
  have hsL : s < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hM : M < 2 ^ M := Nat.lt_two_pow_self
  have hbig : 64 * (s + M + 1) ≤ 2 ^ (W - kof s - 1) := by
    have hp : 2 ^ (L + 1 + M + 7) ≤ 2 ^ (W - kof s - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ (L + 1 + M + 7) = 2 ^ (L + 1) * 2 ^ M * 128 := by
      rw [pow_add, pow_add]; norm_num
    rw [e2] at hp
    have ha : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    generalize 2 ^ (L + 1) = a at *
    generalize 2 ^ M = b at *
    nlinarith
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, hbig⟩
theorem time_lin {k Lin J L Q P R T : ℕ} (hk : k ≤ 3 * L + 45) (hJ : J ≤ L + 3)
    (h1 : Q ≤ 30 * P) (h2 : 400 * (Lin + P + L + 1) ≤ R) :
    3 + 58 + (k * 4 + 2) + 5 + (Lin * 12 + 3) + T + (5 + (J * 7 + 3) + 4 + (Q + 3) + 71) ≤ T + R := by
  omega
theorem time_ok (Ce tA k Lin Lout J L M : ℕ) (hk : k ≤ 3 * L + 45) (hJ : J ≤ L + 3) :
    3 + 58 + (k * 4 + 2) + 5 + (Lin * 12 + 3) + Ce * tA +
      (5 + (J * 7 + 3) + 4 + (Lout * (J * 11 + 30) + 3) + 71) ≤
    Ce * tA + (M + 400) * (Lin + Lout * (J + 1) + L + 1) := by
  have h1 : Lout * (J * 11 + 30) ≤ 30 * (Lout * (J + 1)) := by nlinarith
  have h2 : 400 * (Lin + Lout * (J + 1) + L + 1) ≤ (M + 400) * (Lin + Lout * (J + 1) + L + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact time_lin hk hJ h1 h2
theorem ok : S_EMU emu := by
  intro A
  refine ⟨blkL A, litMax A + 400, ?_⟩
  intro E0 code hcode W nn mm μ3 m1 hW hμ h2 h3 h4 h8 h9 h10 h11 hm hz _
  rw [Nat.log2_eq_log_two]
  rw [Nat.log2_eq_log_two] at hW
  set s := nn + mm + 2 with hs
  set k := kof s with hk
  have hs2 : 2 ≤ s := by omega
  obtain ⟨E, hbig⟩ := env_of (M := litMax A) hs2 hW
  have C : Ctx0 W (W - k) k (litMax A) nn mm s μ3 m1 :=
    ⟨E, rfl, rfl, hbig, hμ, h2, h3, h4, h9, h10, h11, hm, hz⟩
  obtain ⟨hS, -, -, -, -, hB, -⟩ := emu_parts hcode
  refine ⟨fun h81 => ?_, fun h80 tA vA mA hexec => ?_⟩
  · 
    have s0 := run_S2 C hS
    have c2 : CodeAt code (E0 + 2) [.bltz (-3) (E0 + 4)] := codeAt_sub hS 2 1
    have c3 : CodeAt code (E0 + 3) [.accept] := codeAt_sub hS 3 1
    have s1 := steps_bltz_f c2 (upd m1 (-3) (wd W (μ3 8 - 1)))
      (by rw [upd_same, toInt_S C h8, h81]; norm_num)
    have hx := exec_of_steps' (steps_trans s0 s1) (step_accept' c3 _)
    refine ⟨2 + 1 + 1, by omega, upd m1 (-3) (wd W (μ3 8 - 1)), hx, fun a _ => ?_⟩
    exact upd_ne _ _ (show (a : ℤ) ≠ -3 by omega)
  · 
    obtain ⟨t1, ht1, m', s1, hR, hC, hkp⟩ := run_pre C hcode h80
    obtain ⟨t2, ht2, m'', s2, hb⟩ := sim E hB (litOK_A A) tA 0 _ m' vA mA hR hC hexec
    have htg : tgtOf A E0 0 = bs0 E0 := by simp [tgtOf]
    rw [htg] at s2
    obtain ⟨t3, ht3, m2, s3, hq⟩ := run_dec C hcode mA m''
      ⟨hb.1, hb.2.1, fun x hx => (hb.2.2 x hx).trans (hkp x hx)⟩
    refine ⟨t1 + t2 + t3, ?_, m2, steps_trans (steps_trans s1 s2) s3, hq⟩
    have hJ : (μ3 11).toNat ≤ Nat.log 2 s + 3 := by
      have hsL : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have h3 : 2 ^ (μ3 11).toNat < 2 ^ (Nat.log 2 s + 4) := by
        rw [pow_add]; rw [pow_add] at hsL; omega
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
      omega
    have := time_ok (blkL A) tA k (μ3 9).toNat (μ3 10).toNat (μ3 11).toNat (Nat.log 2 s) (litMax A)
      (kof_le hs2) hJ
    omega
end ForgetAlt.FA.EMU
end
section

end


