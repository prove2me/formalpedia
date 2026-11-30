-- Prove2me | Definitions.hex_75.hex_1d.Def_ForgetAltPkE_L03_002
-- name    : ForgetAltPkE_L03_002
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T11:15:44.896224+00:00
-- url     : https://prove2.me/theorems/751d79b9-3965-5810-85d1-ba186ff513ae
-- title:
--   Forgetting Alternation packaged proof, part 03_002
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkE_L03_002` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Definitions.hex_f0.hex_bb.Def_ForgetAltPkE_L02_001
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.EMU
open EndStatement ThreeSumApsp.WordRam ForgetAlt.FA
theorem div_exact {x y R H : ℤ} (hH : 0 < H) (h : y * H + R = x * H) (h0 : 0 ≤ R) (h1 : R < H) :
    y = x := by
  have e : (x - y) * H = R := by linarith
  rcases lt_trichotomy (x - y) 0 with hc | hc | hc
  · nlinarith
  · linarith
  · nlinarith
variable {W W' k M nn mm s : ℕ} {μ3 : ℕ → ℤ} {m1 : ℤ → BitVec W}
  (C : Ctx0 W W' k M nn mm s μ3 m1) {code : List Instr}
include C
theorem run_IL {p J : ℕ} (hc : CodeAt code p (segOL p)) (hJ : 2 ^ J ≤ 8 * s) {x : ℤ}
    (hx0 : 0 ≤ x) (hxJ : x < 2 ^ J) (m : ℤ → BitVec W)
    (h11 : m 11 = wd W J) (h64 : m 64 = wd W 1) (h66 : m 66 = wd W (-1))
    (h84 : m 84 = wd W (2 ^ J * KK k)) (h89 : m 89 = wd W (x * KK k)) (h90 : m 90 = wd W 0)
    (h91 : m 91 = wd W 0) :
    Reach code (J * 11 + 3) (p + 13) m (p + 24)
      (fun m' => m' 90 = wd W x ∧ ∀ z, z ∉ [71, 89, 90, 91] → m' z = m z) := by
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hJ' : (J : ℤ) < 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self
  have hJs : (2 : ℤ) ^ J ≤ 8 * s := by exact_mod_cast hJ
  set H : ℤ := 2 ^ J * KK k with hH
  have hHpos : KK k ≤ H := by rw [hH]; nlinarith [one_le_pow₀ (M₀ := ℤ) (a := 2) (n := J) (by norm_num)]
  have hHle : H ≤ 8 * s * KK k := by rw [hH]; nlinarith
  have c0 : CodeAt code (p + 13) [.sub 71 11 91, .sub 71 71 64, .bltz 71 (p + 24)] :=
    codeAt_sub hc 13 3
  have c3 : CodeAt code (p + 13 + 3) [.add 89 89 89, .add 90 90 90, .sub 71 89 84] := codeAt_sub hc 16 3
  have c6 : CodeAt code (p + 19) [.bltz 71 (p + 22)] := codeAt_sub hc 19 1
  have c7 : CodeAt code (p + 20) [.sub 89 89 84, .add 90 90 64] := codeAt_sub hc 20 2
  have c9 : CodeAt code (p + 22) [.add 91 91 64] := codeAt_sub hc 22 1
  have c10 : CodeAt code (p + 23) [.bltz 66 (p + 13)] := codeAt_sub hc 23 1
  let Inv : ℕ → (ℤ → BitVec W) → Prop := fun t m' =>
    m' 91 = wd W t ∧ (∃ R y : ℤ, m' 89 = wd W R ∧ m' 90 = wd W y ∧ y * H + R = x * KK k * 2 ^ t ∧
      0 ≤ R ∧ R < H ∧ 0 ≤ y ∧ y < 2 ^ t) ∧ ∀ z, z ∉ [71, 89, 90, 91] → m' z = m z
  refine loop_rule (Inv := Inv) (c := 11) (c' := 3) ?_ ?_ m
    ⟨by rw [h91]; simp, ⟨x * KK k, 0, h89, h90, by ring, by nlinarith, by rw [hH]; nlinarith,
      le_rfl, by norm_num⟩, fun _ _ => rfl⟩
  · intro t ht m' hm
    obtain ⟨m91, ⟨R, y, m89, m90, heq, hR0, hRH, hy0, hyt⟩, mfr⟩ := hm
    have htJ : (2 : ℤ) ^ t < 2 ^ J := pow_lt_pow_right₀ (by norm_num) ht
    have s0 := run_test c0 m' (by rw [mfr 11 (by simp), h11]) m91 (by rw [mfr 64 (by simp), h64])
      hW (C.inR (by push_cast; nlinarith) (by push_cast; nlinarith))
    rw [if_neg (by omega)] at s0
    set u := upd m' 71 (wd W (J - t - 1)) with hu
    have s3 := steps_list _ c3 rfl u
    set u2 := eff [.add 89 89 89, .add 90 90 90, .sub 71 89 84] u with hu2
    have u84 : u 84 = wd W H := by rw [hu, upd_ne _ _ (by norm_num), mfr 84 (by simp), h84]
    have u2_71 : u2 71 = wd W (2 * R - H) := by
      simp only [hu2, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [u84, hu, upd_ne _ _ (by norm_num), m89, wd_add, wd_sub]; congr 1; ring
    have u2fr : ∀ z, z ∉ [71, 89, 90] → u2 z = u z := fun z hz =>
      eff_frame [71, 89, 90] _ (by simp [dstAmong]) u z hz
    have u2_89 : u2 89 = wd W (2 * R) := by
      simp only [hu2, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [hu, upd_ne _ _ (by norm_num), m89, wd_add]; congr 1; ring
    have u2_90 : u2 90 = wd W (2 * y) := by
      simp only [hu2, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [hu, upd_ne _ _ (by norm_num), m90, wd_add]; congr 1; ring
    have t71 : (u2 71).toInt = 2 * R - H := by
      rw [u2_71]; exact C.toInt (by nlinarith) (by nlinarith)
    have hmid : ∃ t1 ≤ 3, ∃ u3 : ℤ → BitVec W,
        Steps code t1 ⟨p + 19, u2⟩ ⟨p + 22, u3⟩ ∧ (∃ R' y' : ℤ, u3 89 = wd W R' ∧ u3 90 = wd W y' ∧
          y' * H + R' = 2 * (y * H + R) ∧ 0 ≤ R' ∧ R' < H ∧ 0 ≤ y' ∧ y' < 2 ^ (t + 1)) ∧
        ∀ z, z ∉ [89, 90] → u3 z = u2 z := by
      by_cases hneg : 2 * R - H < 0
      · have s6 := steps_bltz_t c6 u2 (by rw [t71]; exact hneg)
        refine ⟨1, by norm_num, u2, s6, ⟨2 * R, 2 * y, u2_89, u2_90, by ring, by omega, by omega,
          by omega, by rw [pow_succ]; omega⟩, fun _ _ => rfl⟩
      · have s6 := steps_bltz_f c6 u2 (by rw [t71]; omega)
        have s7 := steps_list _ c7 rfl u2
        refine ⟨3, le_rfl, _, steps_cast (steps_trans s6 s7) rfl rfl, ⟨2 * R - H, 2 * y + 1, ?_, ?_,
          by ring, by omega, by omega, by omega, by rw [pow_succ]; omega⟩, fun z hz => ?_⟩
        · simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
          rw [u2_89, u2fr 84 (by simp), u84, wd_sub]
        · simp only [eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
          rw [u2_90, u2fr 64 (by simp), hu, upd_ne _ _ (by norm_num), mfr 64 (by simp), h64, wd_add]
        · exact eff_frame [89, 90] _ (by simp [dstAmong]) u2 z hz
    obtain ⟨t1, ht1, u3, s6, ⟨R', y', u3_89, u3_90, heq', hR0', hRH', hy0', hyt'⟩, u3fr⟩ := hmid
    have s9 := steps_list _ c9 rfl u3
    set u4 := eff [.add 91 91 64] u3 with hu4
    have u4_66 : (u4 66).toInt = -1 := by
      simp only [hu4, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [u3fr 66 (by simp), u2fr 66 (by simp), hu, upd_ne _ _ (by norm_num), mfr 66 (by simp), h66]
      exact C.toInt (by nlinarith) (by nlinarith)
    have s10 := steps_bltz_t c10 u4 (by rw [u4_66]; norm_num)
    refine ⟨3 + 3 + t1 + 1 + 1, by omega, u4,
      steps_cast (steps_trans (steps_trans (steps_trans (steps_trans s0 s3) s6) s9) s10) rfl rfl,
      ?_, ⟨R', y', ?_, ?_, ?_, hR0', hRH', hy0', hyt'⟩, fun z hz => ?_⟩
    · simp only [hu4, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]
      rw [u3fr 91 (by simp), u2fr 91 (by simp), hu, upd_ne _ _ (by norm_num), m91,
        u3fr 64 (by simp), u2fr 64 (by simp), hu, upd_ne _ _ (by norm_num), mfr 64 (by simp), h64,
        wd_add]
      push_cast; rfl
    · simp only [hu4, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]; exact u3_89
    · simp only [hu4, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte]; exact u3_90
    · rw [heq', heq, pow_succ]; ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp only [hu4, eff, eff1, upd_apply, if_neg hz.2.2.2]
      rw [u3fr z (by simp [hz.2.1, hz.2.2.1]), u2fr z (by simp [hz.1, hz.2.1, hz.2.2.1]), hu,
        upd_ne _ _ hz.1]
      exact mfr z (by simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
  · intro m' hm
    obtain ⟨m91, ⟨R, y, m89, m90, heq, hR0, hRH, hy0, hyt⟩, mfr⟩ := hm
    have s0 := run_test c0 m' (by rw [mfr 11 (by simp), h11]) m91 (by rw [mfr 64 (by simp), h64])
      hW (C.inR (by push_cast; nlinarith) (by push_cast; nlinarith))
    rw [if_pos (by omega)] at s0
    have hyx : y = x := div_exact (by omega) (by rw [heq, hH]; ring) hR0 hRH
    refine reach_of_steps s0 le_rfl ⟨?_, fun z hz => ?_⟩
    · rw [upd_ne _ _ (by norm_num), m90, hyx]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      rw [upd_ne _ _ hz.1]
      exact mfr z (by simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2])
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
theorem run_word {p J : ℕ} (hc : CodeAt code p (segOL p)) (hJ : 2 ^ J ≤ 8 * s) {a x d : ℤ}
    (hxR : InR W (x * KK k)) (ha : 0 ≤ a) (ha' : a ≤ 16 * s) (hd : 128 ≤ d) (hd' : d ≤ 2 ^ 20 * s)
    (u0 : ℤ → BitVec W) (h73 : u0 73 = wd W (a * KK k)) (hx : u0 (a * KK k) = wd W (x * KK k))
    (h11 : u0 11 = wd W J) (h64 : u0 64 = wd W 1) (h66 : u0 66 = wd W (-1))
    (h84 : u0 84 = wd W (2 ^ J * KK k)) (h85 : u0 85 = wd W (2 ^ J)) (h86 : u0 86 = wd W d) :
    Reach code (J * 11 + 20) (p + 3) u0 (p + 25) (fun un => un d = wd W (clampDec (2 ^ J) x) ∧
      ∀ z, z ∉ [71, 88, 89, 90, 91] → z ≠ d → un z = u0 z) := by
  have E := C.E
  have hW := E.W_pos
  have hK := E.K_ge
  have hKs := C.s_lt_K
  have hs2 : (2 : ℤ) ≤ s := by exact_mod_cast C.s_ge
  have hJs : (2 : ℤ) ^ J ≤ 8 * s := by exact_mod_cast hJ
  have hJ1 : (1 : ℤ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
  have hcl : ((2 ^ J : ℕ) : ℤ) = (2 : ℤ) ^ J := by push_cast; rfl
  have c3 : CodeAt code (p + 3) [.load 88 73] := codeAt_sub hc 3 1
  have c4 : CodeAt code (p + 4) [.bltz 88 (p + 7)] := codeAt_sub hc 4 1
  have c5 : CodeAt code (p + 5) [.sub 71 88 84] := codeAt_sub hc 5 1
  have c6 : CodeAt code (p + 6) [.bltz 71 (p + 9)] := codeAt_sub hc 6 1
  have c7 : CodeAt code (p + 7) [.store 86 85] := codeAt_sub hc 7 1
  have c8 : CodeAt code (p + 8) [.bltz 66 (p + 25)] := codeAt_sub hc 8 1
  have c9 : CodeAt code (p + 9) [.sub 89 89 89, .add 89 89 88, .sub 90 90 90, .sub 91 91 91] :=
    codeAt_sub hc 9 4
  have c24 : CodeAt code (p + 24) [.store 86 90] := codeAt_sub hc 24 1
  have tA : (wd W (a * KK k)).toInt = a * KK k := C.toInt (by nlinarith) (by nlinarith)
  have tD : (wd W d).toInt = d := C.toInt (by nlinarith) (by nlinarith)
  have t66 : (wd W (-1)).toInt = -1 := C.toInt (by nlinarith) (by nlinarith)
  have s3 := steps_list _ c3 rfl u0
  set u1 := upd u0 88 (wd W (x * KK k)) with hu1
  have e1 : eff [.load 88 73] u0 = u1 := by
    rw [hu1]; simp only [eff, eff1, h73, tA, hx]
  rw [e1] at s3
  have u1fr : ∀ z, z ≠ 88 → u1 z = u0 z := fun z hz => upd_ne _ _ hz
  have t88 : (u1 88).toInt = x * KK k := by rw [hu1, upd_same]; exact toInt_wd hW hxR
  have clampPath : ∀ uc : ℤ → BitVec W, (∀ z, z ≠ 71 → z ≠ 88 → uc z = u0 z) →
      Steps code 2 ⟨p + 7, uc⟩ ⟨p + 25, upd uc d (wd W (2 ^ J))⟩ := by
    intro uc hfr
    have s7 := steps_list _ c7 rfl uc
    have e7 : eff [.store 86 85] uc = upd uc d (wd W (2 ^ J)) := by
      simp only [eff, eff1]
      rw [hfr 86 (by norm_num) (by norm_num), h86, tD, hfr 85 (by norm_num) (by norm_num), h85]
    rw [e7] at s7
    have s8 := steps_bltz_t c8 (upd uc d (wd W (2 ^ J))) (by
      rw [upd_ne _ _ (by omega), hfr 66 (by norm_num) (by norm_num), h66, t66]; norm_num)
    exact steps_trans s7 s8
  by_cases hneg : x < 0
  · 
    have hxK : x * KK k < 0 := by nlinarith
    have s4 := steps_bltz_t c4 u1 (by rw [t88]; exact hxK)
    have sc := clampPath u1 (fun z _ h => u1fr z h)
    refine reach_of_steps (steps_trans (steps_trans s3 s4) sc) (by simp only [List.length_cons, List.length_nil]; omega) ⟨?_, fun z hz hzd => ?_⟩
    · rw [upd_same]; unfold clampDec; rw [if_neg (by omega), hcl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      rw [upd_ne _ _ hzd, u1fr z hz.2.1]
  · have hxK : 0 ≤ x * KK k := by nlinarith
    have s4 := steps_bltz_f c4 u1 (by rw [t88]; exact hxK)
    have s5 := steps_list _ c5 rfl u1
    set u2 := upd u1 71 (wd W (x * KK k - 2 ^ J * KK k)) with hu2
    have e5 : eff [.sub 71 88 84] u1 = u2 := by
      rw [hu2]; simp only [eff, eff1]
      rw [hu1, upd_same, upd_ne _ _ (by norm_num), h84, wd_sub]
    rw [e5] at s5
    have u2fr : ∀ z, z ≠ 71 → z ≠ 88 → u2 z = u0 z := fun z h1 h2 => by
      rw [hu2, upd_ne _ _ h1, u1fr z h2]
    have hR2 : InR W (x * KK k - 2 ^ J * KK k) := by
      obtain ⟨h1, h2⟩ := hxR
      have := C.big
      constructor <;> nlinarith
    have t71 : (u2 71).toInt = x * KK k - 2 ^ J * KK k := by
      rw [hu2, upd_same]; exact toInt_wd hW hR2
    by_cases hbig : (2 : ℤ) ^ J ≤ x
    · 
      have s6 := steps_bltz_f c6 u2 (by rw [t71]; nlinarith)
      have sc := clampPath u2 u2fr
      refine reach_of_steps (steps_trans (steps_trans (steps_trans (steps_trans s3 s4) s5) s6) sc)
        (by simp only [List.length_cons, List.length_nil]; omega) ⟨?_, fun z hz hzd => ?_⟩
      · rw [upd_same]; unfold clampDec; rw [if_neg (by omega), hcl]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        rw [upd_ne _ _ hzd, u2fr z hz.1 hz.2.1]
    · 
      push Not at hbig
      have s6 := steps_bltz_t c6 u2 (by rw [t71]; nlinarith)
      have s9 := steps_list _ c9 rfl u2
      set u3 := eff [.sub 89 89 89, .add 89 89 88, .sub 90 90 90, .sub 91 91 91] u2 with hu3
      have u3fr : ∀ z, z ∉ [89, 90, 91] → u3 z = u2 z := fun z hz =>
        eff_frame [89, 90, 91] _ (by simp [dstAmong]) u2 z hz
      have u3_89 : u3 89 = wd W (x * KK k) := by
        simp only [hu3, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self]
        rw [hu2, upd_ne _ _ (by norm_num), hu1, upd_same, wd_zero, wd_add, zero_add]
      have u3_90 : u3 90 = wd W 0 := by
        simp only [hu3, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self, wd_zero]
      have u3_91 : u3 91 = wd W 0 := by
        simp only [hu3, eff, eff1, upd_apply, Int.reduceEq, ↓reduceIte, sub_self, wd_zero]
      have u3u0 : ∀ z, z ∉ [71, 88, 89, 90, 91] → u3 z = u0 z := fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        rw [u3fr z (by simp [hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]), u2fr z hz.1 hz.2.1]
      have hIL := run_IL C hc hJ (by omega) hbig u3 (by rw [u3u0 11 (by simp), h11])
        (by rw [u3u0 64 (by simp), h64]) (by rw [u3u0 66 (by simp), h66])
        (by rw [u3u0 84 (by simp), h84]) u3_89 u3_90 u3_91
      have pre := steps_trans (steps_trans (steps_trans (steps_trans s3 s4) s5) s6) s9
      refine reach_mono (reach_seq pre (reach_bind (T₂ := 1) hIL (fun u4 ⟨u4_90, u4fr⟩ => ?_)))
        (by simp only [List.length_cons, List.length_nil]; omega) (fun _ h => h)
      have s24 := steps_list _ c24 rfl u4
      have e24 : eff [.store 86 90] u4 = upd u4 d (wd W x) := by
        simp only [eff, eff1]
        rw [u4fr 86 (by simp), u3u0 86 (by simp), h86, tD, u4_90]
      rw [e24] at s24
      refine reach_of_steps s24 le_rfl ⟨?_, fun z hz hzd => ?_⟩
      · rw [upd_same]; unfold clampDec; rw [if_pos ⟨by omega, by rw [hcl]; exact hbig⟩]
      · rw [upd_ne _ _ hzd]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
        rw [u4fr z (by simp [hz.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]), u3u0 z (by simp [hz.1, hz.2.1,
          hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2])]
end ForgetAlt.FA.EMU
end


