-- Prove2me | Definitions.hex_e9.hex_fe.Def_LAMCERT
-- name    : LAMCERT
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T12:31:09.757453+00:00
-- url     : https://prove2.me/theorems/e9fe528c-5a37-56f7-94ab-b2a6b6232f4b
-- title:
--   RSBounds mobius003 port LAMCERT
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: LAMCERT
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c
import Definitions.hex_3c.hex_64.Def_LCERTDEFS
import Definitions.hex_e2.hex_ff.Def_LCERTSTATES
import Definitions.hex_06.hex_c7.Def_LCSEGA
import Definitions.hex_47.hex_5e.Def_LCSEGB
import Definitions.hex_6a.hex_2f.Def_LCERTLOG
import Definitions.hex_bd.hex_78.Def_LCERTTAB
import Definitions.hex_cd.hex_88.Def_LCERTMASK
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

-- ==== RSBounds.LambdaInputs ====
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# The von Mangoldt computations (L) of `mobius003.tex`

Statements only; Mathlib-only. With `a_k = |Λ(k) − 1|`:

* `WeightSumBound`: `A(n) = ∑_{2 ≤ k ≤ n} a_k ≤ 2(n − 1)` for `1 ≤ n ≤ 2²⁰`
  (Lemma 6(a) of the note on that range). For `n ≥ 2` the relative margin is at least `7.8%`.
* `GHBounds`: enclosures of `G(N) = ∑_{2 ≤ k ≤ N} a_k / k` and `H(N) = ∑_{2 ≤ k ≤ N} a_k / √k` at
  the 45 checkpoints of `ghTable`: `N = 2^s` (`1 ≤ s ≤ 20`) and `N = ⌊10^(s/8)⌋` (`24 ≤ s ≤ 48`).
  Each bound is a multiple of `10⁻⁶` lying at least `10⁻⁶` from the value, as computed in floating
  point (exactly rounded summation); the induction of the note uses these values only.
-/

open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.RSBounds.LambdaInputs

/-- `A(n) ≤ 2(n − 1)` for `1 ≤ n ≤ 2²⁰`. -/
def WeightSumBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 → ∑ k ∈ Finset.Icc 2 n, |Λ k - 1| ≤ 2 * ((n : ℝ) - 1)

/-- `G(N) = ∑_{2 ≤ k ≤ N} |Λ(k) − 1| / k`. -/
noncomputable def G (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / k

/-- `H(N) = ∑_{2 ≤ k ≤ N} |Λ(k) − 1| / √k`. -/
noncomputable def H (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / Real.sqrt k

/-- A checkpoint `N` with enclosures `gLo/10⁶ ≤ G(N) ≤ gHi/10⁶` and `hLo/10⁶ ≤ H(N) ≤ hHi/10⁶`. -/
structure GHRow where
  N : ℕ
  gLo : ℕ
  gHi : ℕ
  hLo : ℕ
  hHi : ℕ

/-- The 45 checkpoints. -/
def ghTable : List GHRow := [
  ⟨2, 153425, 153428, 216976, 216979⟩,
  ⟨4, 263009, 263012, 427336, 427339⟩,
  ⟨8, 725050, 725053, 1574143, 1574146⟩,
  ⟨16, 1324076, 1324079, 3669610, 3669613⟩,
  ⟨32, 2172669, 2172672, 7739983, 7739986⟩,
  ⟨64, 3118778, 3118781, 14188447, 14188450⟩,
  ⟨128, 4149121, 4149124, 24045638, 24045641⟩,
  ⟨256, 5238840, 5238843, 38780708, 38780711⟩,
  ⟨512, 6389670, 6389673, 60808676, 60808679⟩,
  ⟨1000, 7507601, 7507604, 90909167, 90909170⟩,
  ⟨1024, 7550021, 7550024, 92259731, 92259734⟩,
  ⟨1333, 8007966, 8007969, 107938956, 107938959⟩,
  ⟨1778, 8497603, 8497606, 127197814, 127197817⟩,
  ⟨2048, 8738324, 8738327, 137718575, 137718578⟩,
  ⟨2371, 8993873, 8993876, 149720420, 149720423⟩,
  ⟨3162, 9487995, 9487998, 175568650, 175568653⟩,
  ⟨4096, 9950515, 9950518, 203325610, 203325613⟩,
  ⟨4216, 9997696, 9997699, 206366300, 206366303⟩,
  ⟨5623, 10504193, 10504196, 241729197, 241729200⟩,
  ⟨7498, 11012091, 11012094, 282656723, 282656726⟩,
  ⟨8192, 11171202, 11171205, 296735705, 296735708⟩,
  ⟨10000, 11528567, 11528570, 330751461, 330751464⟩,
  ⟨13335, 12042119, 12042122, 386007655, 386007658⟩,
  ⟨16384, 12410780, 12410783, 430861784, 430861787⟩,
  ⟨17782, 12555859, 12555862, 449819226, 449819229⟩,
  ⟨23713, 13074384, 13074387, 524199820, 524199823⟩,
  ⟨31622, 13591481, 13591484, 609838851, 609838854⟩,
  ⟨32768, 13656141, 13656144, 621440932, 621440935⟩,
  ⟨42169, 14113583, 14113586, 709686470, 709686473⟩,
  ⟨56234, 14635127, 14635130, 824882839, 824882842⟩,
  ⟨65536, 14912994, 14912997, 893339724, 893339727⟩,
  ⟨74989, 15159062, 15159065, 958503775, 958503778⟩,
  ⟨100000, 15684394, 15684397, 1113239457, 1113239460⟩,
  ⟨131072, 16178630, 16178633, 1280618735, 1280618738⟩,
  ⟨133352, 16210387, 16210390, 1292166914, 1292166917⟩,
  ⟨177827, 16736609, 16736612, 1498830996, 1498830999⟩,
  ⟨237137, 17265676, 17265679, 1738754846, 1738754849⟩,
  ⟨262144, 17449982, 17449985, 1830786392, 1830786395⟩,
  ⟨316227, 17795079, 17795082, 2016018541, 2016018544⟩,
  ⟨421696, 18325924, 18325927, 2337046887, 2337046890⟩,
  ⟨524288, 18728660, 18728663, 2613350870, 2613350873⟩,
  ⟨562341, 18857629, 18857632, 2708387053, 2708387056⟩,
  ⟨749894, 19390128, 19390131, 3137845019, 3137845022⟩,
  ⟨1000000, 19923643, 19923646, 3634705402, 3634705405⟩,
  ⟨1048576, 20011880, 20011883, 3723992674, 3723992677⟩]

/-- The enclosures of `ghTable` hold. -/
def GHBounds : Prop :=
  ∀ r ∈ ghTable, (r.gLo : ℝ) / 10 ^ 6 ≤ G r.N ∧ G r.N ≤ (r.gHi : ℝ) / 10 ^ 6 ∧
    (r.hLo : ℝ) / 10 ^ 6 ≤ H r.N ∧ H r.N ≤ (r.hHi : ℝ) / 10 ^ 6

end TernaryGoldbach.RSBounds.LambdaInputs

-- ==== RSBounds.LambdaCert.Sound ====
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/

/-!
# Soundness of the checker

`Inv s` says what a state means: bounds, at scale `S`, for `log q`, `A(n)`, `G(n)`, `H(n)`, and
`A(m) ≤ 2 (m - 1)` for all `1 ≤ m ≤ n`.  It holds for `init` and is preserved by `checkSeg`.
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

open scoped ArithmeticFunction.vonMangoldt
open Real

/-- `A(n) = ∑_{2 ≤ k ≤ n} |Λ(k) - 1|`. -/
noncomputable def Asum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, |Λ k - 1|

/-- The meaning of a state. -/
structure Inv (s : State) : Prop where
  n_pos : 1 ≤ s.n
  n_le : s.n ≤ TOP
  q_pos : 1 ≤ s.q
  q_le : s.q ≤ s.n
  llo : (s.llo : ℝ) ≤ S * log s.q
  lhi : (S : ℝ) * log s.q ≤ s.lhi
  ahi : (S : ℝ) * Asum s.n ≤ s.ahi
  hist : ∀ m, 1 ≤ m → m ≤ s.n → Asum m ≤ 2 * ((m : ℝ) - 1)
  glo : (s.glo : ℝ) ≤ S * G s.n
  ghi : (S : ℝ) * G s.n ≤ s.ghi
  hlo : (s.hlo : ℝ) ≤ S * H s.n
  hhi : (S : ℝ) * H s.n ≤ s.hhi

theorem div_raw (x y : ℕ) : Nat.div x y = x / y := rfl

theorem mod_raw (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem S_eq : S = 10 ^ 24 := by norm_num [S]

theorem R_eq : R = 10 ^ 15 := by norm_num [R]

theorem RR_eq : RR = R * R := by norm_num [R, RR]

theorem SR_eq : SR = S * R := by norm_num [S, R, SR]

/-! ## The sums -/

theorem Asum_succ (n : ℕ) (hn : 1 ≤ n) : Asum (n + 1) = Asum n + |Λ (n + 1) - 1| :=
  Finset.sum_Icc_succ_top (by omega) _

theorem G_succ (n : ℕ) (hn : 1 ≤ n) :
    G (n + 1) = G n + |Λ (n + 1) - 1| / ((n + 1 : ℕ) : ℝ) :=
  Finset.sum_Icc_succ_top (by omega) _

theorem H_succ (n : ℕ) (hn : 1 ≤ n) :
    H (n + 1) = H n + |Λ (n + 1) - 1| / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
  Finset.sum_Icc_succ_top (by omega) _

/-! ## Square roots -/

theorem sqrt_bounds (k x : ℕ) (hx : 1 ≤ x) (h1 : x * x ≤ k * RR) (h2 : k * RR ≤ (x + 1) * (x + 1)) :
    (R : ℝ) / (x + 1) ≤ 1 / Real.sqrt k ∧ 1 / Real.sqrt k ≤ (R : ℝ) / x := by
  have hR : (0 : ℝ) < R := by norm_num [R]
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1' : (x : ℝ) ^ 2 ≤ k * (R : ℝ) ^ 2 := by
    have : ((x * x : ℕ) : ℝ) ≤ ((k * (R * R) : ℕ) : ℝ) := by rw [← RR_eq]; exact_mod_cast h1
    push_cast at this; nlinarith
  have h2' : (k : ℝ) * (R : ℝ) ^ 2 ≤ ((x : ℝ) + 1) ^ 2 := by
    have : ((k * (R * R) : ℕ) : ℝ) ≤ (((x + 1) * (x + 1) : ℕ) : ℝ) := by
      rw [← RR_eq]; exact_mod_cast h2
    push_cast at this; nlinarith
  have e : Real.sqrt ((k : ℝ) * (R : ℝ) ^ 2) = R * Real.sqrt k := by
    rw [Real.sqrt_mul hk0, Real.sqrt_sq hR.le]; ring
  have hA : (x : ℝ) ≤ R * Real.sqrt k := by
    rw [← e]; exact (Real.le_sqrt' (by linarith)).2 h1'
  have hB : (R : ℝ) * Real.sqrt k ≤ x + 1 := by
    rw [← e]; exact Real.sqrt_le_iff.2 ⟨by positivity, h2'⟩
  have hk1 : (1 : ℝ) ≤ k := by
    by_contra hc
    rw [not_le] at hc
    have hk00 : k = 0 := by
      have : (k : ℝ) < 1 := hc
      exact_mod_cast (show k < 1 by exact_mod_cast this) |> Nat.lt_one_iff.1
    subst hk00
    simp at h1'
    nlinarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  constructor
  · rw [div_le_div_iff₀ (by linarith) hsk]; linarith
  · rw [div_le_div_iff₀ hsk (by linarith)]; linarith

/-! ## Generic update of the sums -/

theorem update_sums (s : State) (k x al ah : ℕ) (hs : Inv s) (hk : k = s.n + 1)
    (hαl : (al : ℝ) ≤ S * |Λ k - 1|) (hαh : (S : ℝ) * |Λ k - 1| ≤ ah)
    (hx1 : 1 ≤ x) (hxx : x * x ≤ k * RR) (hxk : k * RR ≤ (x + 1) * (x + 1))
    (hA : s.ahi + ah ≤ 2 * s.n * S) :
    (S : ℝ) * Asum k ≤ ((s.ahi + ah : ℕ) : ℝ) ∧
      (∀ m, 1 ≤ m → m ≤ k → Asum m ≤ 2 * ((m : ℝ) - 1)) ∧
      ((s.glo + al / k : ℕ) : ℝ) ≤ S * G k ∧ (S : ℝ) * G k ≤ ((s.ghi + (ah / k + 1) : ℕ) : ℝ) ∧
      ((s.hlo + al * R / (x + 1) : ℕ) : ℝ) ≤ S * H k ∧
      (S : ℝ) * H k ≤ ((s.hhi + (ah * R / x + 1) : ℕ) : ℝ) := by
  have hn := hs.n_pos
  subst hk
  have hS := S_pos
  have hk0 : (0 : ℝ) < ((s.n + 1 : ℕ) : ℝ) := by positivity
  have hα0 : (0 : ℝ) ≤ |Λ (s.n + 1) - 1| := abs_nonneg _
  set α := |Λ (s.n + 1) - 1| with hα
  obtain ⟨hsl, hsh⟩ := sqrt_bounds (s.n + 1) x hx1 hxx hxk
  have hsq0 : 0 < Real.sqrt ((s.n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hk0
  have hAk : (S : ℝ) * Asum (s.n + 1) ≤ ((s.ahi + ah : ℕ) : ℝ) := by
    rw [Asum_succ s.n hn]; push_cast; nlinarith [hs.ahi]
  refine ⟨hAk, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm
    rcases Nat.lt_or_ge m (s.n + 1) with hlt | hge
    · exact hs.hist m hm1 (by omega)
    · have hm' : m = s.n + 1 := by omega
      subst hm'
      have hA' : ((s.ahi + ah : ℕ) : ℝ) ≤ ((2 * s.n * S : ℕ) : ℝ) := by exact_mod_cast hA
      push_cast at hA' ⊢
      have : (S : ℝ) * Asum (s.n + 1) ≤ 2 * s.n * S := by push_cast at hAk; linarith
      have : Asum (s.n + 1) ≤ 2 * s.n := by
        by_contra hc; rw [not_le] at hc; nlinarith
      linarith
  · rw [G_succ s.n hn]
    have h1 := cast_div_le' al (s.n + 1)
    have h2 : (al : ℝ) / ((s.n + 1 : ℕ) : ℝ) ≤ S * α / ((s.n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hαl hk0.le
    have hg := hs.glo
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [G_succ s.n hn]
    have h1 := le_cast_div_add_one ah (s.n + 1) (by omega)
    have h2 : S * α / ((s.n + 1 : ℕ) : ℝ) ≤ (ah : ℝ) / ((s.n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hαh hk0.le
    have hg := hs.ghi
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [H_succ s.n hn]
    have h1 := cast_div_le' (al * R) (x + 1)
    have hal0 : (0 : ℝ) ≤ al := Nat.cast_nonneg al
    have h2 : ((al * R : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) ≤ S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) := by
      have e1 : ((al * R : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) = al * ((R : ℝ) / (x + 1)) := by
        push_cast; ring
      have e2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) = (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) := by
        ring
      rw [e1, e2]
      have hR0 : (0 : ℝ) ≤ (R : ℝ) / (x + 1) := by positivity
      calc (al : ℝ) * ((R : ℝ) / (x + 1)) ≤ (S * α) * ((R : ℝ) / (x + 1)) :=
            mul_le_mul_of_nonneg_right hαl hR0
        _ ≤ (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsl (by positivity)
    have hh := hs.hlo
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [H_succ s.n hn]
    have hx0 : 0 < x := by omega
    have h1 := le_cast_div_add_one (ah * R) x hx0
    have h2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) ≤ ((ah * R : ℕ) : ℝ) / (x : ℝ) := by
      have e1 : ((ah * R : ℕ) : ℝ) / (x : ℝ) = ah * ((R : ℝ) / x) := by push_cast; ring
      have e2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) = (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) := by
        ring
      rw [e1, e2]
      have hsq0' : (0 : ℝ) ≤ 1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ) := by positivity
      calc (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) ≤ ah * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hαh hsq0'
        _ ≤ ah * ((R : ℝ) / x) := mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg _)
    have hh := hs.hhi
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith


/-! ## The step -/

theorem State.eq_of_beq {a b : State} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [State.beq, Bool.and_eq_true, Nat.beq_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl

theorem commonOK_spec {s t : State} {k x : ℕ} (h : commonOK s t k x = true) :
    1 ≤ x ∧ x * x ≤ k * RR ∧ k * RR ≤ (x + 1) * (x + 1) ∧ k ≤ TOP ∧ t.ahi ≤ 2 * s.n * S := by
  simp only [commonOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem aBounds_spec {lo hi al ah : ℕ} (h : aBounds lo hi = (true, al, ah)) {lam : ℝ}
    (hlo : (lo : ℝ) ≤ S * lam) (hhi : (S : ℝ) * lam ≤ hi) :
    (al : ℝ) ≤ S * |lam - 1| ∧ (S : ℝ) * |lam - 1| ≤ ah := by
  have hS := S_pos
  unfold aBounds at h
  cases h1 : Nat.ble hi S with
  | true =>
    rw [h1] at h
    simp only [Bool.cond_true, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle : hi ≤ S := by simpa using h1
    have hle' : (hi : ℝ) ≤ S := by exact_mod_cast hle
    have hloS : lo ≤ S := by
      have : (lo : ℝ) ≤ S := by linarith
      exact_mod_cast this
    have hlam : lam ≤ 1 := by
      by_contra hc
      have : (S : ℝ) * 1 < S * lam := mul_lt_mul_of_pos_left (by linarith) hS
      linarith
    rw [abs_of_nonpos (by linarith)]
    simp only [Nat.sub_eq]
    push_cast [hle, hloS]
    constructor <;> nlinarith
  | false =>
    rw [h1] at h
    simp only [Bool.cond_false] at h
    cases h2 : Nat.ble S lo with
    | true =>
      rw [h2] at h
      simp only [Bool.cond_true, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      have hle : S ≤ lo := by simpa using h2
      have hle' : (S : ℝ) ≤ lo := by exact_mod_cast hle
      have hhiS : S ≤ hi := by
        have : (S : ℝ) ≤ hi := by linarith
        exact_mod_cast this
      have hlam : 1 ≤ lam := by
        by_contra hc
        have : (S : ℝ) * lam < S * 1 := mul_lt_mul_of_pos_left (by linarith) hS
        linarith
      rw [abs_of_nonneg (by linarith)]
      simp only [Nat.sub_eq]
      push_cast [hle, hhiS]
      constructor <;> nlinarith
    | false =>
      rw [h2] at h
      simp at h

theorem ppFinish_some {s t : State} {k x l1 l2 : ℕ} {a : Bool × ℕ × ℕ}
    (h : ppFinish s k x l1 l2 a = some t) :
    a.1 = true ∧ s.q < k ∧ 3 * (k - s.q) ≤ k + s.q ∧ commonOK s t k x = true ∧
      t = nextPP s k x l1 l2 a.2.1 a.2.2 := by
  unfold ppFinish at h
  beta_reduce at h
  by_cases hc : (a.1 && Nat.blt s.q k && Nat.ble (Nat.mul 3 (Nat.sub k s.q)) (Nat.add k s.q) &&
      commonOK s (nextPP s k x l1 l2 a.2.1 a.2.2) k x) = true
  · rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
      and_assoc] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨h1, h2, h3, h4, rfl⟩
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h

theorem stepPP_some {s t : State} {k x j : ℕ} (h : stepPP s k x j = some t) :
    (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
        ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).1 = true ∧
      s.q < k ∧ 3 * (k - s.q) ≤ k + s.q ∧ commonOK s t k x = true ∧
      t = nextPP s k x (s.llo + (logRatio (k - s.q) (k + s.q)).1)
        (s.lhi + (logRatio (k - s.q) (k + s.q)).2)
        (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
          ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).2.1
        (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
          ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).2.2 :=
  ppFinish_some h

theorem nextPP_eq (s : State) (k x l1 l2 al ah : ℕ) :
    nextPP s k x l1 l2 al ah = ⟨k, k, l1, l2, s.ahi + ah, s.glo + al / k, s.ghi + (ah / k + 1),
      s.hlo + al * R / (x + 1), s.hhi + (ah * R / x + 1), x⟩ := rfl

theorem nextNP_eq (s : State) (k x : ℕ) :
    nextNP s k x = ⟨k, s.q, s.llo, s.lhi, s.ahi + S, s.glo + S / k, s.ghi + (S / k + 1),
      s.hlo + S * R / (x + 1), s.hhi + (S * R / x + 1), x⟩ := by
  rw [← SR_eq]; rfl

theorem inv_stepPP {s t : State} {k x j : ℕ} (hs : Inv s) (hk : k = s.n + 1) (hj : 1 ≤ j)
    (hpp : ∃ p, p.Prime ∧ p ^ j = k) (h : stepPP s k x j = some t) : Inv t ∧ t.n = k := by
  obtain ⟨ha, hqk, h3, hok, rfl⟩ := stepPP_some h
  have hk1 : 1 ≤ k := by omega
  generalize hd : logRatio (k - s.q) (k + s.q) = d at ha hok ⊢
  generalize hab : aBounds ((s.llo + d.1) / j) ((s.lhi + d.2) / j + 1) = a at ha hok ⊢
  obtain ⟨b, al, ah⟩ := a
  simp only at ha
  subst ha
  rw [nextPP_eq] at hok ⊢
  obtain ⟨hx1, hxx, hxk, hkT, hA⟩ := commonOK_spec hok
  simp only at hA
  have hS := S_pos
  -- logarithm of `k`
  have hq0 := hs.q_pos
  have hlog := logRatio_sound k s.q (by omega) hqk h3
  rw [hd] at hlog
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl1 : ((s.llo + d.1 : ℕ) : ℝ) ≤ S * log k := by
    push_cast; nlinarith [hs.llo, hlog.1]
  have hl2 : (S : ℝ) * log k ≤ ((s.lhi + d.2 : ℕ) : ℝ) := by
    push_cast; nlinarith [hs.lhi, hlog.2]
  -- `Λ k = log p` and `log k = j log p`
  obtain ⟨p, hp, hpk⟩ := hpp
  have hΛ : Λ k = log p := by
    rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlogk : log k = j * log p := by
    rw [← hpk]; push_cast; rw [Real.log_pow]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hlamlo : (((s.llo + d.1) / j : ℕ) : ℝ) ≤ S * Λ k := by
    have := cast_div_le' (s.llo + d.1) j
    rw [hΛ]
    calc (((s.llo + d.1) / j : ℕ) : ℝ) ≤ ((s.llo + d.1 : ℕ) : ℝ) / j := this
      _ ≤ S * log k / j := div_le_div_of_nonneg_right hl1 hj0.le
      _ = S * log p := by rw [hlogk]; field_simp
  have hlamhi : (S : ℝ) * Λ k ≤ (((s.lhi + d.2) / j + 1 : ℕ) : ℝ) := by
    have := le_cast_div_add_one (s.lhi + d.2) j hj
    rw [hΛ]
    calc (S : ℝ) * log p = S * log k / j := by rw [hlogk]; field_simp
      _ ≤ ((s.lhi + d.2 : ℕ) : ℝ) / j := div_le_div_of_nonneg_right hl2 hj0.le
      _ ≤ _ := this
  obtain ⟨hal, hah⟩ := aBounds_spec hab hlamlo hlamhi
  obtain ⟨hAk, hhist, hglo, hghi, hhlo, hhhi⟩ :=
    update_sums s k x al ah hs hk hal hah hx1 hxx hxk hA
  refine ⟨⟨hk1, hkT, hk1, le_rfl, hl1, hl2, hAk, hhist, hglo, hghi, hhlo, hhhi⟩, rfl⟩

theorem inv_stepNP {s t : State} {k x : ℕ} (hs : Inv s) (hk : k = s.n + 1)
    (hnpp : ¬ IsPrimePow k) (h : stepNP s k x = some t) : Inv t ∧ t.n = k := by
  unfold stepNP at h
  beta_reduce at h
  by_cases hc : commonOK s (nextNP s k x) k x = true
  · rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    rw [nextNP_eq] at hc ⊢
    obtain ⟨hx1, hxx, hxk, hkT, hA⟩ := commonOK_spec hc
    simp only at hA
    have hΛ : Λ k = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hnpp
    have hα : |Λ k - 1| = 1 := by rw [hΛ]; norm_num
    have hal : ((S : ℕ) : ℝ) ≤ S * |Λ k - 1| := by rw [hα, mul_one]
    have hah : (S : ℝ) * |Λ k - 1| ≤ ((S : ℕ) : ℝ) := by rw [hα, mul_one]
    obtain ⟨hAk, hhist, hglo, hghi, hhlo, hhhi⟩ :=
      update_sums s k x S S hs hk hal hah hx1 hxx hxk hA
    have hq := hs.q_le
    exact ⟨⟨show 1 ≤ k by omega, hkT, hs.q_pos, show s.q ≤ k by omega, hs.llo, hs.lhi, hAk, hhist,
      hglo, hghi, hhlo, hhhi⟩, rfl⟩
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h

theorem hpLookup_spec (k : ℕ) :
    ∀ l : List (ℕ × ℕ × ℕ), hpLookup k l ≠ 0 → ∃ e ∈ l, e.1 = k ∧ e.2.2 = hpLookup k l := by
  intro l
  induction l with
  | nil => intro h; simp [hpLookup] at h
  | cons e l ih =>
    intro h
    have he : hpLookup k (e :: l) = cond (Nat.beq e.1 k) e.2.2 (hpLookup k l) := rfl
    cases hb : Nat.beq e.1 k with
    | true =>
      rw [he, hb, Bool.cond_true]
      exact ⟨e, List.mem_cons_self, by simpa using hb, rfl⟩
    | false =>
      rw [he, hb, Bool.cond_false] at h ⊢
      obtain ⟨e', he', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

theorem stepPP_n {s t : State} {k x j : ℕ} (h : stepPP s k x j = some t) : k ≤ TOP := by
  obtain ⟨-, -, -, hok, -⟩ := stepPP_some h
  exact (commonOK_spec hok).2.2.2.1

theorem stepNP_n {s t : State} {k x : ℕ} (h : stepNP s k x = some t) : k ≤ TOP := by
  unfold stepNP at h
  beta_reduce at h
  by_cases hc : commonOK s (nextNP s k x) k x = true
  · exact (commonOK_spec hc).2.2.2.1
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h

theorem inv_advance {s t : State} {cm hm : ℕ} (hs : Inv s) (hmf : MaskFacts cm hm (s.n + 1))
    (h : advance s (cm % 2) (hm % 2) = some t) : Inv t ∧ t.n = s.n + 1 := by
  unfold advance advanceX at h
  generalize newton _ _ _ = x at h
  have hk : Nat.add s.n 1 = s.n + 1 := rfl
  rw [hk] at h
  cases hhb : Nat.beq (hm % 2) 1 with
  | true =>
    rw [hhb, Bool.cond_true] at h
    unfold stepHP at h
    cases hj : Nat.beq (hpLookup (s.n + 1) hpList) 0 with
    | true =>
      rw [hj] at h
      simp at h
    | false =>
      rw [hj, Bool.cond_false] at h
      have hj0 : hpLookup (s.n + 1) hpList ≠ 0 := Nat.ne_of_beq_eq_false hj
      obtain ⟨e, he, he1, he2⟩ := hpLookup_spec (s.n + 1) hpList hj0
      obtain ⟨hp, hpe, hj1⟩ := hpList_sound he
      refine inv_stepPP hs rfl (by omega) ⟨e.2.1, hp, ?_⟩ h
      rw [← he2, hpe, he1]
  | false =>
    rw [hhb, Bool.cond_false] at h
    have hhb' : hm % 2 ≠ 1 := Nat.ne_of_beq_eq_false hhb
    cases hcb : Nat.beq (cm % 2) 0 with
    | true =>
      rw [hcb, Bool.cond_true] at h
      have hcb' : cm % 2 = 0 := Nat.eq_of_beq_eq_true hcb
      have hkT := stepPP_n h
      have hprime := (hmf hkT).1 hcb'
      exact inv_stepPP hs rfl le_rfl ⟨s.n + 1, hprime, pow_one _⟩ h
    | false =>
      rw [hcb, Bool.cond_false] at h
      have hcb' : cm % 2 ≠ 0 := Nat.ne_of_beq_eq_false hcb
      have hkT := stepNP_n h
      exact inv_stepNP hs rfl ((hmf hkT).2 hcb' hhb') h

/-! ## Segments -/

theorem runSeg_succ (f : ℕ) (s : State) (cm hm : ℕ) :
    runSeg (f + 1) s cm hm = (advance s (cm % 2) (hm % 2)).bind (fun t => runSeg f t (cm / 2) (hm / 2)) :=
  rfl

theorem inv_runSeg : ∀ (fuel : ℕ) (s : State) (cm hm : ℕ) (t : State), Inv s →
    (∀ i < fuel, MaskFacts (cm / 2 ^ i) (hm / 2 ^ i) (s.n + 1 + i)) →
    runSeg fuel s cm hm = some t → Inv t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s cm hm t hs _ h
    have : runSeg 0 s cm hm = some s := rfl
    rw [this] at h
    cases h
    exact hs
  | succ f ih =>
    intro s cm hm t hs hmf h
    rw [runSeg_succ] at h
    cases hadv : advance s (cm % 2) (hm % 2) with
    | none => rw [hadv] at h; simp at h
    | some u =>
      rw [hadv] at h
      simp only [Option.bind_some] at h
      have h0 := hmf 0 (by omega)
      simp only [pow_zero, Nat.div_one, add_zero] at h0
      obtain ⟨hu, hun⟩ := inv_advance hs h0 hadv
      refine ih u (cm / 2) (hm / 2) t hu ?_ h
      intro i hi
      have := hmf (i + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hun]
      rw [pow_succ, mul_comm] at this
      rw [show s.n + 1 + 1 + i = s.n + 1 + (i + 1) by omega]
      exact this

theorem inv_checkSeg {a b : State} (h : checkSeg a b = true) (ha : Inv a) : Inv b := by
  unfold checkSeg at h
  split at h
  · rename_i c hc
    have hcb := State.eq_of_beq h
    subst hcb
    refine inv_runSeg _ a _ _ c ha ?_ hc
    intro i hi
    have := maskFacts_seg (a.n + 1) (c.n - a.n) i (by have := ha.n_pos; omega) hi
    exact this
  · simp at h

theorem inv_init : Inv init where
  n_pos := le_rfl
  n_le := by norm_num [init, TOP]
  q_pos := le_rfl
  q_le := le_rfl
  llo := by simp [init]
  lhi := by simp [init]
  ahi := by simp [init, Asum]
  hist := by
    intro m hm1 hm
    have : m = 1 := by simp [init] at hm; omega
    subst this
    simp [Asum]
  glo := by simp [init, G]
  ghi := by simp [init, G]
  hlo := by simp [init, H]
  hhi := by simp [init, H]

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

-- ==== RSBounds.LambdaInputsProof ====
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# The von Mangoldt computations (L): proofs

`weightSumBound` and `ghBounds`, the two statements of `RSBounds.LambdaInputs`.

The invariant `Cert.Inv` holds for `Cert.init` and is carried along the chain of states
`st0, st1, …` by the kernel checks `seg1, seg2, …` (via `Cert.inv_checkSeg`).  The last state has
`n = 2^20`; the states at the checkpoints of `ghTable` give the enclosures of `G` and `H`.
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs

namespace Cert

theorem inv0 : Inv st0 := inv_init


theorem inv1 : Inv st1 := inv_checkSeg seg1 inv0
theorem inv2 : Inv st2 := inv_checkSeg seg2 inv1
theorem inv3 : Inv st3 := inv_checkSeg seg3 inv2
theorem inv4 : Inv st4 := inv_checkSeg seg4 inv3
theorem inv5 : Inv st5 := inv_checkSeg seg5 inv4
theorem inv6 : Inv st6 := inv_checkSeg seg6 inv5
theorem inv7 : Inv st7 := inv_checkSeg seg7 inv6
theorem inv8 : Inv st8 := inv_checkSeg seg8 inv7
theorem inv9 : Inv st9 := inv_checkSeg seg9 inv8
theorem inv10 : Inv st10 := inv_checkSeg seg10 inv9
theorem inv11 : Inv st11 := inv_checkSeg seg11 inv10
theorem inv12 : Inv st12 := inv_checkSeg seg12 inv11
theorem inv13 : Inv st13 := inv_checkSeg seg13 inv12
theorem inv14 : Inv st14 := inv_checkSeg seg14 inv13
theorem inv15 : Inv st15 := inv_checkSeg seg15 inv14
theorem inv16 : Inv st16 := inv_checkSeg seg16 inv15
theorem inv17 : Inv st17 := inv_checkSeg seg17 inv16
theorem inv18 : Inv st18 := inv_checkSeg seg18 inv17
theorem inv19 : Inv st19 := inv_checkSeg seg19 inv18
theorem inv20 : Inv st20 := inv_checkSeg seg20 inv19
theorem inv21 : Inv st21 := inv_checkSeg seg21 inv20
theorem inv22 : Inv st22 := inv_checkSeg seg22 inv21
theorem inv23 : Inv st23 := inv_checkSeg seg23 inv22
theorem inv24 : Inv st24 := inv_checkSeg seg24 inv23
theorem inv25 : Inv st25 := inv_checkSeg seg25 inv24
theorem inv26 : Inv st26 := inv_checkSeg seg26 inv25
theorem inv27 : Inv st27 := inv_checkSeg seg27 inv26
theorem inv28 : Inv st28 := inv_checkSeg seg28 inv27
theorem inv29 : Inv st29 := inv_checkSeg seg29 inv28
theorem inv30 : Inv st30 := inv_checkSeg seg30 inv29
theorem inv31 : Inv st31 := inv_checkSeg seg31 inv30
theorem inv32 : Inv st32 := inv_checkSeg seg32 inv31
theorem inv33 : Inv st33 := inv_checkSeg seg33 inv32
theorem inv34 : Inv st34 := inv_checkSeg seg34 inv33
theorem inv35 : Inv st35 := inv_checkSeg seg35 inv34
theorem inv36 : Inv st36 := inv_checkSeg seg36 inv35
theorem inv37 : Inv st37 := inv_checkSeg seg37 inv36
theorem inv38 : Inv st38 := inv_checkSeg seg38 inv37
theorem inv39 : Inv st39 := inv_checkSeg seg39 inv38
theorem inv40 : Inv st40 := inv_checkSeg seg40 inv39
theorem inv41 : Inv st41 := inv_checkSeg seg41 inv40
theorem inv42 : Inv st42 := inv_checkSeg seg42 inv41
theorem inv43 : Inv st43 := inv_checkSeg seg43 inv42
theorem inv44 : Inv st44 := inv_checkSeg seg44 inv43
theorem inv45 : Inv st45 := inv_checkSeg seg45 inv44
theorem inv46 : Inv st46 := inv_checkSeg seg46 inv45
theorem inv47 : Inv st47 := inv_checkSeg seg47 inv46
theorem inv48 : Inv st48 := inv_checkSeg seg48 inv47
theorem inv49 : Inv st49 := inv_checkSeg seg49 inv48
theorem inv50 : Inv st50 := inv_checkSeg seg50 inv49
theorem inv51 : Inv st51 := inv_checkSeg seg51 inv50
theorem inv52 : Inv st52 := inv_checkSeg seg52 inv51
theorem inv53 : Inv st53 := inv_checkSeg seg53 inv52
theorem inv54 : Inv st54 := inv_checkSeg seg54 inv53
theorem inv55 : Inv st55 := inv_checkSeg seg55 inv54
theorem inv56 : Inv st56 := inv_checkSeg seg56 inv55
theorem inv57 : Inv st57 := inv_checkSeg seg57 inv56
theorem inv58 : Inv st58 := inv_checkSeg seg58 inv57
theorem inv59 : Inv st59 := inv_checkSeg seg59 inv58
theorem inv60 : Inv st60 := inv_checkSeg seg60 inv59
theorem inv61 : Inv st61 := inv_checkSeg seg61 inv60
theorem inv62 : Inv st62 := inv_checkSeg seg62 inv61
theorem inv63 : Inv st63 := inv_checkSeg seg63 inv62
theorem inv64 : Inv st64 := inv_checkSeg seg64 inv63
theorem inv65 : Inv st65 := inv_checkSeg seg65 inv64
theorem inv66 : Inv st66 := inv_checkSeg seg66 inv65
theorem inv67 : Inv st67 := inv_checkSeg seg67 inv66
theorem inv68 : Inv st68 := inv_checkSeg seg68 inv67
theorem inv69 : Inv st69 := inv_checkSeg seg69 inv68
theorem inv70 : Inv st70 := inv_checkSeg seg70 inv69
theorem inv71 : Inv st71 := inv_checkSeg seg71 inv70
theorem inv72 : Inv st72 := inv_checkSeg seg72 inv71
theorem inv73 : Inv st73 := inv_checkSeg seg73 inv72
theorem inv74 : Inv st74 := inv_checkSeg seg74 inv73
theorem inv75 : Inv st75 := inv_checkSeg seg75 inv74
theorem inv76 : Inv st76 := inv_checkSeg seg76 inv75
theorem inv77 : Inv st77 := inv_checkSeg seg77 inv76
theorem inv78 : Inv st78 := inv_checkSeg seg78 inv77
theorem inv79 : Inv st79 := inv_checkSeg seg79 inv78
theorem inv80 : Inv st80 := inv_checkSeg seg80 inv79
theorem inv81 : Inv st81 := inv_checkSeg seg81 inv80
theorem inv82 : Inv st82 := inv_checkSeg seg82 inv81
theorem inv83 : Inv st83 := inv_checkSeg seg83 inv82
theorem inv84 : Inv st84 := inv_checkSeg seg84 inv83
theorem inv85 : Inv st85 := inv_checkSeg seg85 inv84
theorem inv86 : Inv st86 := inv_checkSeg seg86 inv85
theorem inv87 : Inv st87 := inv_checkSeg seg87 inv86
theorem inv88 : Inv st88 := inv_checkSeg seg88 inv87
theorem inv89 : Inv st89 := inv_checkSeg seg89 inv88
theorem inv90 : Inv st90 := inv_checkSeg seg90 inv89
theorem inv91 : Inv st91 := inv_checkSeg seg91 inv90
theorem inv92 : Inv st92 := inv_checkSeg seg92 inv91
theorem inv93 : Inv st93 := inv_checkSeg seg93 inv92
theorem inv94 : Inv st94 := inv_checkSeg seg94 inv93
theorem inv95 : Inv st95 := inv_checkSeg seg95 inv94
theorem inv96 : Inv st96 := inv_checkSeg seg96 inv95
theorem inv97 : Inv st97 := inv_checkSeg seg97 inv96
theorem inv98 : Inv st98 := inv_checkSeg seg98 inv97
theorem inv99 : Inv st99 := inv_checkSeg seg99 inv98
theorem inv100 : Inv st100 := inv_checkSeg seg100 inv99
theorem inv101 : Inv st101 := inv_checkSeg seg101 inv100
theorem inv102 : Inv st102 := inv_checkSeg seg102 inv101
theorem inv103 : Inv st103 := inv_checkSeg seg103 inv102
theorem inv104 : Inv st104 := inv_checkSeg seg104 inv103
theorem inv105 : Inv st105 := inv_checkSeg seg105 inv104
theorem inv106 : Inv st106 := inv_checkSeg seg106 inv105
theorem inv107 : Inv st107 := inv_checkSeg seg107 inv106
theorem inv108 : Inv st108 := inv_checkSeg seg108 inv107
theorem inv109 : Inv st109 := inv_checkSeg seg109 inv108
theorem inv110 : Inv st110 := inv_checkSeg seg110 inv109
theorem inv111 : Inv st111 := inv_checkSeg seg111 inv110
theorem inv112 : Inv st112 := inv_checkSeg seg112 inv111
theorem inv113 : Inv st113 := inv_checkSeg seg113 inv112
theorem inv114 : Inv st114 := inv_checkSeg seg114 inv113
theorem inv115 : Inv st115 := inv_checkSeg seg115 inv114
theorem inv116 : Inv st116 := inv_checkSeg seg116 inv115
theorem inv117 : Inv st117 := inv_checkSeg seg117 inv116
theorem inv118 : Inv st118 := inv_checkSeg seg118 inv117
theorem inv119 : Inv st119 := inv_checkSeg seg119 inv118
theorem inv120 : Inv st120 := inv_checkSeg seg120 inv119
theorem inv121 : Inv st121 := inv_checkSeg seg121 inv120
theorem inv122 : Inv st122 := inv_checkSeg seg122 inv121
theorem inv123 : Inv st123 := inv_checkSeg seg123 inv122
theorem inv124 : Inv st124 := inv_checkSeg seg124 inv123
theorem inv125 : Inv st125 := inv_checkSeg seg125 inv124
theorem inv126 : Inv st126 := inv_checkSeg seg126 inv125
theorem inv127 : Inv st127 := inv_checkSeg seg127 inv126
theorem inv128 : Inv st128 := inv_checkSeg seg128 inv127
theorem inv129 : Inv st129 := inv_checkSeg seg129 inv128
theorem inv130 : Inv st130 := inv_checkSeg seg130 inv129
theorem inv131 : Inv st131 := inv_checkSeg seg131 inv130
theorem inv132 : Inv st132 := inv_checkSeg seg132 inv131
theorem inv133 : Inv st133 := inv_checkSeg seg133 inv132
theorem inv134 : Inv st134 := inv_checkSeg seg134 inv133
theorem inv135 : Inv st135 := inv_checkSeg seg135 inv134
theorem inv136 : Inv st136 := inv_checkSeg seg136 inv135
theorem inv137 : Inv st137 := inv_checkSeg seg137 inv136
theorem inv138 : Inv st138 := inv_checkSeg seg138 inv137
theorem inv139 : Inv st139 := inv_checkSeg seg139 inv138
theorem inv140 : Inv st140 := inv_checkSeg seg140 inv139
theorem inv141 : Inv st141 := inv_checkSeg seg141 inv140
theorem inv142 : Inv st142 := inv_checkSeg seg142 inv141
theorem inv143 : Inv st143 := inv_checkSeg seg143 inv142
theorem inv144 : Inv st144 := inv_checkSeg seg144 inv143
theorem inv145 : Inv st145 := inv_checkSeg seg145 inv144
theorem inv146 : Inv st146 := inv_checkSeg seg146 inv145
theorem inv147 : Inv st147 := inv_checkSeg seg147 inv146
theorem inv148 : Inv st148 := inv_checkSeg seg148 inv147
theorem inv149 : Inv st149 := inv_checkSeg seg149 inv148
theorem inv150 : Inv st150 := inv_checkSeg seg150 inv149
theorem inv151 : Inv st151 := inv_checkSeg seg151 inv150
theorem inv152 : Inv st152 := inv_checkSeg seg152 inv151
theorem inv153 : Inv st153 := inv_checkSeg seg153 inv152
theorem inv154 : Inv st154 := inv_checkSeg seg154 inv153
theorem inv155 : Inv st155 := inv_checkSeg seg155 inv154
theorem inv156 : Inv st156 := inv_checkSeg seg156 inv155
theorem inv157 : Inv st157 := inv_checkSeg seg157 inv156
theorem inv158 : Inv st158 := inv_checkSeg seg158 inv157
theorem inv159 : Inv st159 := inv_checkSeg seg159 inv158
theorem inv160 : Inv st160 := inv_checkSeg seg160 inv159
theorem inv161 : Inv st161 := inv_checkSeg seg161 inv160
theorem inv162 : Inv st162 := inv_checkSeg seg162 inv161
theorem inv163 : Inv st163 := inv_checkSeg seg163 inv162
theorem inv164 : Inv st164 := inv_checkSeg seg164 inv163
theorem inv165 : Inv st165 := inv_checkSeg seg165 inv164
theorem inv166 : Inv st166 := inv_checkSeg seg166 inv165
theorem inv167 : Inv st167 := inv_checkSeg seg167 inv166
theorem inv168 : Inv st168 := inv_checkSeg seg168 inv167
theorem inv169 : Inv st169 := inv_checkSeg seg169 inv168
theorem inv170 : Inv st170 := inv_checkSeg seg170 inv169
theorem inv171 : Inv st171 := inv_checkSeg seg171 inv170
theorem inv172 : Inv st172 := inv_checkSeg seg172 inv171
theorem inv173 : Inv st173 := inv_checkSeg seg173 inv172
theorem inv174 : Inv st174 := inv_checkSeg seg174 inv173
theorem inv175 : Inv st175 := inv_checkSeg seg175 inv174
theorem inv176 : Inv st176 := inv_checkSeg seg176 inv175
theorem inv177 : Inv st177 := inv_checkSeg seg177 inv176
theorem inv178 : Inv st178 := inv_checkSeg seg178 inv177
theorem inv179 : Inv st179 := inv_checkSeg seg179 inv178
theorem inv180 : Inv st180 := inv_checkSeg seg180 inv179
theorem inv181 : Inv st181 := inv_checkSeg seg181 inv180
theorem inv182 : Inv st182 := inv_checkSeg seg182 inv181
theorem inv183 : Inv st183 := inv_checkSeg seg183 inv182
theorem inv184 : Inv st184 := inv_checkSeg seg184 inv183
theorem inv185 : Inv st185 := inv_checkSeg seg185 inv184
theorem inv186 : Inv st186 := inv_checkSeg seg186 inv185
theorem inv187 : Inv st187 := inv_checkSeg seg187 inv186
theorem inv188 : Inv st188 := inv_checkSeg seg188 inv187
theorem inv189 : Inv st189 := inv_checkSeg seg189 inv188
theorem inv190 : Inv st190 := inv_checkSeg seg190 inv189
theorem inv191 : Inv st191 := inv_checkSeg seg191 inv190
theorem inv192 : Inv st192 := inv_checkSeg seg192 inv191
theorem inv193 : Inv st193 := inv_checkSeg seg193 inv192
theorem inv194 : Inv st194 := inv_checkSeg seg194 inv193
theorem inv195 : Inv st195 := inv_checkSeg seg195 inv194
theorem inv196 : Inv st196 := inv_checkSeg seg196 inv195
theorem inv197 : Inv st197 := inv_checkSeg seg197 inv196
theorem inv198 : Inv st198 := inv_checkSeg seg198 inv197
theorem inv199 : Inv st199 := inv_checkSeg seg199 inv198
theorem inv200 : Inv st200 := inv_checkSeg seg200 inv199
theorem inv201 : Inv st201 := inv_checkSeg seg201 inv200
theorem inv202 : Inv st202 := inv_checkSeg seg202 inv201
theorem inv203 : Inv st203 := inv_checkSeg seg203 inv202
theorem inv204 : Inv st204 := inv_checkSeg seg204 inv203
theorem inv205 : Inv st205 := inv_checkSeg seg205 inv204
theorem inv206 : Inv st206 := inv_checkSeg seg206 inv205
theorem inv207 : Inv st207 := inv_checkSeg seg207 inv206
theorem inv208 : Inv st208 := inv_checkSeg seg208 inv207
theorem inv209 : Inv st209 := inv_checkSeg seg209 inv208
theorem inv210 : Inv st210 := inv_checkSeg seg210 inv209
theorem inv211 : Inv st211 := inv_checkSeg seg211 inv210
theorem inv212 : Inv st212 := inv_checkSeg seg212 inv211
theorem inv213 : Inv st213 := inv_checkSeg seg213 inv212
theorem inv214 : Inv st214 := inv_checkSeg seg214 inv213
theorem inv215 : Inv st215 := inv_checkSeg seg215 inv214
theorem inv216 : Inv st216 := inv_checkSeg seg216 inv215
theorem inv217 : Inv st217 := inv_checkSeg seg217 inv216
theorem inv218 : Inv st218 := inv_checkSeg seg218 inv217
theorem inv219 : Inv st219 := inv_checkSeg seg219 inv218
theorem inv220 : Inv st220 := inv_checkSeg seg220 inv219
theorem inv221 : Inv st221 := inv_checkSeg seg221 inv220
theorem inv222 : Inv st222 := inv_checkSeg seg222 inv221
theorem inv223 : Inv st223 := inv_checkSeg seg223 inv222
theorem inv224 : Inv st224 := inv_checkSeg seg224 inv223
theorem inv225 : Inv st225 := inv_checkSeg seg225 inv224
theorem inv226 : Inv st226 := inv_checkSeg seg226 inv225
theorem inv227 : Inv st227 := inv_checkSeg seg227 inv226
theorem inv228 : Inv st228 := inv_checkSeg seg228 inv227
theorem inv229 : Inv st229 := inv_checkSeg seg229 inv228
theorem inv230 : Inv st230 := inv_checkSeg seg230 inv229
theorem inv231 : Inv st231 := inv_checkSeg seg231 inv230
theorem inv232 : Inv st232 := inv_checkSeg seg232 inv231
theorem inv233 : Inv st233 := inv_checkSeg seg233 inv232
theorem inv234 : Inv st234 := inv_checkSeg seg234 inv233
theorem inv235 : Inv st235 := inv_checkSeg seg235 inv234
theorem inv236 : Inv st236 := inv_checkSeg seg236 inv235
theorem inv237 : Inv st237 := inv_checkSeg seg237 inv236
theorem inv238 : Inv st238 := inv_checkSeg seg238 inv237
theorem inv239 : Inv st239 := inv_checkSeg seg239 inv238
theorem inv240 : Inv st240 := inv_checkSeg seg240 inv239
theorem inv241 : Inv st241 := inv_checkSeg seg241 inv240
theorem inv242 : Inv st242 := inv_checkSeg seg242 inv241
theorem inv243 : Inv st243 := inv_checkSeg seg243 inv242
theorem inv244 : Inv st244 := inv_checkSeg seg244 inv243
theorem inv245 : Inv st245 := inv_checkSeg seg245 inv244
theorem inv246 : Inv st246 := inv_checkSeg seg246 inv245
theorem inv247 : Inv st247 := inv_checkSeg seg247 inv246
theorem inv248 : Inv st248 := inv_checkSeg seg248 inv247
theorem inv249 : Inv st249 := inv_checkSeg seg249 inv248
theorem inv250 : Inv st250 := inv_checkSeg seg250 inv249
theorem inv251 : Inv st251 := inv_checkSeg seg251 inv250
theorem inv252 : Inv st252 := inv_checkSeg seg252 inv251
theorem inv253 : Inv st253 := inv_checkSeg seg253 inv252
theorem inv254 : Inv st254 := inv_checkSeg seg254 inv253
theorem inv255 : Inv st255 := inv_checkSeg seg255 inv254
theorem inv256 : Inv st256 := inv_checkSeg seg256 inv255
theorem inv257 : Inv st257 := inv_checkSeg seg257 inv256
theorem inv258 : Inv st258 := inv_checkSeg seg258 inv257
theorem inv259 : Inv st259 := inv_checkSeg seg259 inv258
theorem inv260 : Inv st260 := inv_checkSeg seg260 inv259
theorem inv261 : Inv st261 := inv_checkSeg seg261 inv260
theorem inv262 : Inv st262 := inv_checkSeg seg262 inv261
theorem inv263 : Inv st263 := inv_checkSeg seg263 inv262
theorem inv264 : Inv st264 := inv_checkSeg seg264 inv263
theorem inv265 : Inv st265 := inv_checkSeg seg265 inv264
theorem inv266 : Inv st266 := inv_checkSeg seg266 inv265
theorem inv267 : Inv st267 := inv_checkSeg seg267 inv266
theorem inv268 : Inv st268 := inv_checkSeg seg268 inv267
theorem inv269 : Inv st269 := inv_checkSeg seg269 inv268
theorem inv270 : Inv st270 := inv_checkSeg seg270 inv269
theorem inv271 : Inv st271 := inv_checkSeg seg271 inv270
theorem inv272 : Inv st272 := inv_checkSeg seg272 inv271
theorem inv273 : Inv st273 := inv_checkSeg seg273 inv272
theorem inv274 : Inv st274 := inv_checkSeg seg274 inv273
theorem inv275 : Inv st275 := inv_checkSeg seg275 inv274
theorem inv276 : Inv st276 := inv_checkSeg seg276 inv275
theorem inv277 : Inv st277 := inv_checkSeg seg277 inv276
theorem inv278 : Inv st278 := inv_checkSeg seg278 inv277
theorem inv279 : Inv st279 := inv_checkSeg seg279 inv278
theorem inv280 : Inv st280 := inv_checkSeg seg280 inv279
theorem inv281 : Inv st281 := inv_checkSeg seg281 inv280
theorem inv282 : Inv st282 := inv_checkSeg seg282 inv281
theorem inv283 : Inv st283 := inv_checkSeg seg283 inv282
theorem inv284 : Inv st284 := inv_checkSeg seg284 inv283
theorem inv285 : Inv st285 := inv_checkSeg seg285 inv284
theorem inv286 : Inv st286 := inv_checkSeg seg286 inv285
theorem inv287 : Inv st287 := inv_checkSeg seg287 inv286
theorem inv288 : Inv st288 := inv_checkSeg seg288 inv287
theorem inv289 : Inv st289 := inv_checkSeg seg289 inv288
theorem inv290 : Inv st290 := inv_checkSeg seg290 inv289
theorem inv291 : Inv st291 := inv_checkSeg seg291 inv290
theorem inv292 : Inv st292 := inv_checkSeg seg292 inv291

theorem row_of_inv {s : State} (hs : Inv s) (r : GHRow) (hN : s.n = r.N)
    (h : r.gLo * 10 ^ 18 ≤ s.glo ∧ s.ghi ≤ r.gHi * 10 ^ 18 ∧ r.hLo * 10 ^ 18 ≤ s.hlo ∧
      s.hhi ≤ r.hHi * 10 ^ 18) :
    (r.gLo : ℝ) / 10 ^ 6 ≤ G r.N ∧ G r.N ≤ (r.gHi : ℝ) / 10 ^ 6 ∧
      (r.hLo : ℝ) / 10 ^ 6 ≤ H r.N ∧ H r.N ≤ (r.hHi : ℝ) / 10 ^ 6 := by
  rw [← hN]
  have hS : ((S : ℕ) : ℝ) = 10 ^ 24 := by norm_num [S]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c1 : ((r.gLo * 10 ^ 18 : ℕ) : ℝ) ≤ s.glo := by exact_mod_cast h1
  have c2 : (s.ghi : ℝ) ≤ ((r.gHi * 10 ^ 18 : ℕ) : ℝ) := by exact_mod_cast h2
  have c3 : ((r.hLo * 10 ^ 18 : ℕ) : ℝ) ≤ s.hlo := by exact_mod_cast h3
  have c4 : (s.hhi : ℝ) ≤ ((r.hHi * 10 ^ 18 : ℕ) : ℝ) := by exact_mod_cast h4
  have i1 := hs.glo
  have i2 := hs.ghi
  have i3 := hs.hlo
  have i4 := hs.hhi
  rw [hS] at i1 i2 i3 i4
  push_cast at c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith

end Cert

open Cert

/-- `A(n) ≤ 2(n − 1)` for `1 ≤ n ≤ 2²⁰`. -/
theorem weightSumBound : WeightSumBound := by
  intro n hn1 hn
  have hlast : st292.n = 2 ^ 20 := rfl
  exact inv292.hist n hn1 (by rw [hlast]; exact hn)

/-- The enclosures of `ghTable`. -/
theorem ghBounds : GHBounds := by
  intro r hr
  simp only [ghTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl


  · exact row_of_inv inv1 _ rfl (by decide +kernel)
  · exact row_of_inv inv2 _ rfl (by decide +kernel)
  · exact row_of_inv inv3 _ rfl (by decide +kernel)
  · exact row_of_inv inv4 _ rfl (by decide +kernel)
  · exact row_of_inv inv5 _ rfl (by decide +kernel)
  · exact row_of_inv inv6 _ rfl (by decide +kernel)
  · exact row_of_inv inv7 _ rfl (by decide +kernel)
  · exact row_of_inv inv8 _ rfl (by decide +kernel)
  · exact row_of_inv inv9 _ rfl (by decide +kernel)
  · exact row_of_inv inv10 _ rfl (by decide +kernel)
  · exact row_of_inv inv11 _ rfl (by decide +kernel)
  · exact row_of_inv inv12 _ rfl (by decide +kernel)
  · exact row_of_inv inv13 _ rfl (by decide +kernel)
  · exact row_of_inv inv14 _ rfl (by decide +kernel)
  · exact row_of_inv inv15 _ rfl (by decide +kernel)
  · exact row_of_inv inv16 _ rfl (by decide +kernel)
  · exact row_of_inv inv17 _ rfl (by decide +kernel)
  · exact row_of_inv inv18 _ rfl (by decide +kernel)
  · exact row_of_inv inv19 _ rfl (by decide +kernel)
  · exact row_of_inv inv20 _ rfl (by decide +kernel)
  · exact row_of_inv inv21 _ rfl (by decide +kernel)
  · exact row_of_inv inv22 _ rfl (by decide +kernel)
  · exact row_of_inv inv24 _ rfl (by decide +kernel)
  · exact row_of_inv inv25 _ rfl (by decide +kernel)
  · exact row_of_inv inv26 _ rfl (by decide +kernel)
  · exact row_of_inv inv28 _ rfl (by decide +kernel)
  · exact row_of_inv inv31 _ rfl (by decide +kernel)
  · exact row_of_inv inv32 _ rfl (by decide +kernel)
  · exact row_of_inv inv35 _ rfl (by decide +kernel)
  · exact row_of_inv inv39 _ rfl (by decide +kernel)
  · exact row_of_inv inv42 _ rfl (by decide +kernel)
  · exact row_of_inv inv45 _ rfl (by decide +kernel)
  · exact row_of_inv inv52 _ rfl (by decide +kernel)
  · exact row_of_inv inv60 _ rfl (by decide +kernel)
  · exact row_of_inv inv61 _ rfl (by decide +kernel)
  · exact row_of_inv inv73 _ rfl (by decide +kernel)
  · exact row_of_inv inv88 _ rfl (by decide +kernel)
  · exact row_of_inv inv95 _ rfl (by decide +kernel)
  · exact row_of_inv inv109 _ rfl (by decide +kernel)
  · exact row_of_inv inv135 _ rfl (by decide +kernel)
  · exact row_of_inv inv161 _ rfl (by decide +kernel)
  · exact row_of_inv inv171 _ rfl (by decide +kernel)
  · exact row_of_inv inv218 _ rfl (by decide +kernel)
  · exact row_of_inv inv280 _ rfl (by decide +kernel)
  · exact row_of_inv inv292 _ rfl (by decide +kernel)

end TernaryGoldbach.RSBounds.LambdaInputs


