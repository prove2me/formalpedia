-- Prove2me | Definitions.hex_91.hex_4d.Def_TFIMPhaseDiagram_Classical_M11L_G_CHMR
-- name    : TFIMPhaseDiagram_Classical_M11L_G_CHMR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:08:37.528158+00:00
-- url     : https://prove2.me/theorems/914d5a54-5c51-57b4-ace3-caabf584cdec
-- title:
--   Theorem 11 program verification, module G_CHMR
-- statement:
--   Library module `G_CHMR` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_95.hex_31.Def_TFIMPhaseDiagram_Classical_M11L_G_CH34
section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_CH4 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma Spec.of_point {P : RAMProgram} {ω : Tape} {t a T b : ℕ} {pre post : Regs → Prop}
    (Q : Regs → Regs → Prop) (h : ∀ x, pre x → Spec P ω t a (fun y => y = x) T b (Q x))
    (hq : ∀ x y, pre x → Q x y → post y) : Spec P ω t a pre T b post := by
  intro R N hp
  obtain ⟨R', N', e, hQ⟩ := h (R, N) hp R N rfl
  exact ⟨R', N', e, hq _ _ hp hQ⟩

lemma row_inj {a k s kk M : ℕ} (hk : k < M) (hkk : kk < M) (h : a * M + k = s * M + kk) : a = s ∧ k = kk := by
  have h1 : (a * M + k) / M = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (s * M + kk) / M = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hkk, Nat.zero_add]
  have ha : a = s := by rw [← h1, ← h2, h]
  subst ha; constructor <;> omega

lemma spv_eq (d : ℝ) : ((⌊d / (d * d + 1)⌋ : ℤ) : ℝ) + ((⌊d / (d * d + 1)⌋ : ℤ) : ℝ) + 1 = spv d := by
  have h := ltz_eq d
  unfold spv
  split_ifs at h ⊢ <;> linarith

lemma min_form (a b : ℝ) : (a + b - |a - b|) / 2 = min a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

section CH4
variable (n : ℕ) (inpf : ℕ → ℝ)

def siteR (ω : Tape) (tb j : ℕ) : ℕ :=
  if j < n then j else ⌊min ((ω tb).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊

lemma siteR_eq (hn : 0 < n) (ω : Tape) (tb j : ℕ) :
    ⌊((if j < n then (j : ℝ) else (ω tb).2 * n) + ((n : ℝ) - 1) -
      |(if j < n then (j : ℝ) else (ω tb).2 * n) - ((n : ℝ) - 1)|) / 2⌋₊ = siteR n ω tb j := by
  rw [min_form]; unfold siteR
  split_ifs with h
  · have : (j : ℝ) ≤ (n : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
    rw [min_eq_left this, Nat.floor_natCast]
  · rfl

lemma siteR_lt (hn : 0 < n) (ω : Tape) (tb j : ℕ) : siteR n ω tb j < n := by
  unfold siteR
  split_ifs with h
  · exact h
  · have h1 : min ((ω tb).2 * (n : ℝ)) ((n : ℝ) - 1) ≤ (n : ℝ) - 1 := min_le_right _ _
    rcases le_or_gt 0 (min ((ω tb).2 * (n : ℝ)) ((n : ℝ) - 1)) with h0 | h0
    · have h2 := (Nat.floor_le h0).trans h1
      have : (⌊min ((ω tb).2 * (n : ℝ)) ((n : ℝ) - 1)⌋₊ : ℝ) < n := by linarith
      exact_mod_cast this
    · rw [Nat.floor_of_nonpos h0.le]; exact hn

def SPost (x0 : Regs) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) (y : Regs) : Prop :=
  FrCh n inpf x0 y ∧ y.2 57 = j ∧ y.2 2 = 1 ∧ y.2 3 = 0 ∧ y.2 73 = XB n + s * Mv n inpf ∧
    (∀ k < Mv n inpf, y.1 (XB n + n * Mv n inpf + k) = d k) ∧ RowsEq n inpf X y

def CVst (x0 : Regs) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) (kk : ℕ) (y : Regs) : Prop :=
  FrCh n inpf x0 y ∧ y.2 57 = j ∧ y.2 2 = 1 ∧ y.2 3 = 0 ∧ y.2 73 = XB n + s * Mv n inpf ∧ y.2 59 = kk ∧
    (∀ k < Mv n inpf, y.1 (XB n + n * Mv n inpf + k) = d k) ∧
    RowsEq n inpf (fun a k => if a = s ∧ k < kk then spv (d k) else X a k) y

set_option maxHeartbeats 4000000 in

lemma spec_samp {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (su : ℝ) (hsn : s < n) :
    Spec prog ω tb 2
      (fun x => FLst n inpf x0 cfp X j s su (Mv n inpf) x ∧ x.2 24 = HBv n inpf ∧
        x.2 25 = XB n + n * Mv n inpf) (T9 (Mv n inpf)) 433
      (SPost n inpf x0 X j s (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s) (wv n inpf X s su)
        (uOf ω tb (Mv n inpf)))) := by
  have hM := Mv_ge n inpf
  have hv : ValidCycle (cyc n inpf (fun i => x0.1 (cfp + i)) s) (wv n inpf X s su) :=
    valid_parity (ef n inpf s) _ (fun k => fld n inpf X s k.val su) (by omega)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH4 n
  have hHB := HBv_eq n inpf
  refine Spec.of_point _ (fun x hx => spec_S _ _ hM hv ω tb (HBv n inpf) (XB n + n * Mv n inpf) x hx.2.1 hx.2.2
    ?_ (by omega) (by rw [hHB]; omega)) ?_
  · obtain ⟨⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩, h24, h25⟩ := hx
    intro i hi
    have hi' : i < 2 * Mv n inpf + 4 := hi
    rw [show cyc n inpf (fun i => x0.1 (cfp + i)) s = .parity |ef n inpf s| (decide (x0.1 (cfp + s) = 1)) from rfl,
      show wv n inpf X s su = fun k => Field.finite (fld n inpf X s k.val su) from rfl,
      cin_parity _ _ _ i hi]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with h | h | h | h | h
    · subst h; simpa using fH0
    · subst h; simpa using fH1
    · subst h; simpa using fH2
    · subst h
      rw [fH3]
      rcases hx0.cf01 s hsn with hc | hc <;> simp [hc]
    · have hk : (i - 4) / 2 < Mv n inpf := by omega
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos hk]
      obtain ⟨e0, e1⟩ := fst ((i - 4) / 2) hk
      split_ifs with h2
      · rw [show HBv n inpf + i = HBv n inpf + 4 + 2 * ((i - 4) / 2) by omega]; exact e0
      · rw [show HBv n inpf + i = HBv n inpf + 4 + 2 * ((i - 4) / 2) + 1 by omega]; exact e1
  · rintro x y ⟨⟨⟨hfr, h57, h2, h3, hrows⟩, f58, f72, f73, f59, f64, fH0, fH1, fH2, fH3, f9, f8, fst⟩, h24, h25⟩
      ⟨hout, hfrR, hN, y2, y3⟩
    have hL : Lof (cyc n inpf (fun i => x0.1 (cfp + i)) s) = 2 * Mv n inpf + 4 := by simp only [cyc, Lof]
    rw [hL] at hfrR
    refine ⟨FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩, ?_, y2, y3, ?_, hout, ?_⟩
    · unfold chModN at hr; exact hN r (by omega)
    · unfold chModR at hr; rw [hHB] at *; exact hfrR r (by omega) (by omega) (by omega)
    · rw [hN 57 (by omega)]; exact h57
    · rw [hN 73 (by omega)]; exact f73
    · intro a ha k hk
      have := row_lt ha hk
      have e1 : XB n + a * Mv n inpf + k < XB n + n * Mv n inpf := by omega
      have e2 : 10 ≤ XB n + a * Mv n inpf + k := by omega
      have e3 : XB n + a * Mv n inpf + k < HBv n inpf + (2 * Mv n inpf + 4) := by rw [hHB]; omega
      rw [hfrR (XB n + a * Mv n inpf + k) e2 e3 (Or.inl e1)]
      exact hrows a ha k hk

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_after {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) :
    Spec prog ω tb 433 (SPost n inpf x0 X j s d) 1 434 (CVst n inpf x0 X j s d 0) := by
  refine blk split_after0 str_after0 prelen_after0 len_after0 _ _ _ ?_
  rintro R N ⟨hfr, h57, h2, h3, h73, hout, hrows⟩
  simp only [b_after0, runList, stepI]
  refine ⟨FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r _ => rfl⟩, ?_, ?_, ?_, ?_, ?_, hout, ?_⟩
  · unfold chModN at hr; dsimp only; rw [Function.update_of_ne (by omega)]
  all_goals try (dsimp only; rw [Function.update_of_ne (by omega)]; assumption)
  · simp
  · intro a ha k hk; simp only [Nat.not_lt_zero, and_false, if_false]; exact hrows a ha k hk

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_cvb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) (hsn : s < n) (kk : ℕ) (hkk : kk < Mv n inpf) :
    Spec prog ω tb 436 (CVst n inpf x0 X j s d kk) 12 448 (CVst n inpf x0 X j s d (kk + 1)) := by
  refine blk split_CVb0 str_CVb0 prelen_CVb0 len_CVb0 _ _ _ ?_
  rintro R N ⟨hfr, h57, h2, h3, h73, h59, hout, hrows⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28,
    jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH4 n
  have hHB := HBv_eq n inpf
  have hsk := row_lt hsn hkk
  have hd : R (XB n + n * Mv n inpf + kk) = d kk := hout kk hkk
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [b_CVb0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, h2, h3, h59, h73, g41, hd, spv_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [Function.update_of_ne]
    · unfold chModR at hr; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [Function.update_of_ne]
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, h57, h2, h3, h73, h59]; done)
  · intro k hk; dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [Function.update_of_ne]; exact hout k hk
  · intro a ha k hk
    dsimp only
    by_cases hak : a = s ∧ k = kk
    · obtain ⟨rfl, rfl⟩ := hak
      simp only [Function.update_self, true_and, Nat.lt_succ_self, if_true]
    · have hne : XB n + a * Mv n inpf + k ≠ XB n + s * Mv n inpf + kk := by
        intro he; exact hak (row_inj hk hkk (by omega))
      rw [Function.update_of_ne hne]
      simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hsn hkk hHB hsk hd ha hk this; omega) | omega) only [Function.update_of_ne]
      have hr := hrows a ha k hk
      dsimp only at hr
      rw [hr]
      by_cases has : a = s
      · subst has
        have hk' : k ≠ kk := fun h => hak ⟨rfl, h⟩
        simp only [true_and]
        by_cases h1 : k < kk
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
      · simp [has]

lemma spec_cv {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) (hsn : s < n) :
    Spec prog ω tb 434 (CVst n inpf x0 X j s d 0) (2 + Mv n inpf * (1 + 13)) 449
      (CVst n inpf x0 X j s d (Mv n inpf)) := by
  have hinv : ∀ k ≤ Mv n inpf, ∀ x, CVst n inpf x0 X j s d k x →
      x.2 59 = k ∧ x.2 27 = Mv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun k _ x hx => ⟨hx.2.2.2.2.2.1, (gf_of n inpf hx0 hx.1).n27, hx.2.2.2.1, hx.2.2.1⟩
  have hbody : ∀ k < Mv n inpf, Spec prog ω (tau tb (fun _ => 13) k + 1) 436 (CVst n inpf x0 X j s d k) 13 434
      (CVst n inpf x0 X j s d (k + 1)) := by
    intro k hk
    have hjm : Spec prog ω (tau tb (fun _ => 13) k + 1 + 12) 448 (CVst n inpf x0 X j s d (k + 1)) 1 434
        (CVst n inpf x0 X j s d (k + 1)) :=
      Spec.jmp _ 448 434 get_CVb1 _ (fun x hx => ⟨hx.2.2.2.1, hx.2.2.1⟩)
    exact Spec.seq' (spec_cvb n inpf hx0 ω _ X j s d hsn k hk) hjm (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 434 449 59 27 436 get_CVh0 get_CVh1 (Mv n inpf) tb (fun _ => 13)
    (CVst n inpf x0 X j s d) hinv hbody
  rwa [loopTime_const] at this

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_cva {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (X : ℕ → ℕ → ℝ) (j s : ℕ) (d : ℕ → ℝ) :
    Spec prog ω tb 449 (CVst n inpf x0 X j s d (Mv n inpf)) 1 450
      (Cpre n inpf x0 (fun a k => if a = s then spv (d k) else X a k) (j + 1)) := by
  refine blk split_CVa0 str_CVa0 prelen_CVa0 len_CVa0 _ _ _ ?_
  rintro R N ⟨hfr, h57, h2, h3, h73, h59, hout, hrows⟩
  dsimp only at h57 h2 h3 h73 h59
  simp only [b_CVa0, runList, stepI]
  refine ⟨FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · unfold chModN at hr; dsimp only; rw [Function.update_of_ne (by omega)]
  · dsimp only; rw [Function.update_self, h57, h2]
  all_goals try (dsimp only; rw [Function.update_of_ne (by omega)]; assumption)
  · intro a ha k hk
    have := hrows a ha k hk
    dsimp only at this ⊢
    rw [this]
    by_cases has : a = s
    · simp [has, hk]
    · simp [has]

end CH4
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

private lemma hlbL_CH5 (n : ℕ) : 3 ≤ QB0 n ∧ 4 ≤ T2 n ∧ 64 ≤ INB n ∧ 67 ≤ JB n ∧ 67 ≤ HBS n ∧ 67 ≤ EBS n ∧ 67 ≤ QB n ∧ 68 ≤ AE n ∧ 68 ≤ FLF n ∧ 68 ≤ FL0 n ∧ 68 ≤ ZF n ∧ 68 ≤ HM n ∧ 68 ≤ XB n := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section CH5
variable (n : ℕ) (inpf : ℕ → ℝ)

def Sk (Xf : ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ := ∑ k' ∈ Finset.range k, Xf i k' * Xf j k'
def Sj (Xf : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ j' ∈ Finset.range j, Jf n inpf i j' * Sk Xf i j' (Mv n inpf)
def Si (Xf : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ i' ∈ Finset.range i, Sj n inpf Xf i' n

def E0 (x0 : Regs) (Xf : ℕ → ℕ → ℝ) (x : Regs) : Prop :=
  FrCh n inpf x0 x ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧ RowsEq n inpf Xf x
def WIst (x0 : Regs) (Xf : ℕ → ℕ → ℝ) (i : ℕ) (x : Regs) : Prop :=
  E0 n inpf x0 Xf x ∧ x.2 60 = i ∧ x.1 55 = Si n inpf Xf i
def WJst (x0 : Regs) (Xf : ℕ → ℕ → ℝ) (i j : ℕ) (x : Regs) : Prop :=
  E0 n inpf x0 Xf x ∧ x.2 60 = i ∧ x.2 74 = JB n + i * n ∧ x.2 75 = XB n + i * Mv n inpf ∧ x.2 61 = j ∧
    x.1 55 = Si n inpf Xf i + Sj n inpf Xf i j
def WKst (x0 : Regs) (Xf : ℕ → ℕ → ℝ) (i j k : ℕ) (x : Regs) : Prop :=
  WJst n inpf x0 Xf i j x ∧ x.2 76 = XB n + j * Mv n inpf ∧ x.2 59 = k ∧ x.1 4 = Sk Xf i j k
def MSst (x0 : Regs) (Xf : ℕ → ℕ → ℝ) (i : ℕ) (x : Regs) : Prop :=
  E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.2 60 = i ∧
    x.1 55 = ∏ i' ∈ Finset.range i, ((Xf i' 0 - 1) * zv n inpf i' + 1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_che0 {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1461 (E0 n inpf x0 Xf) 4 1465
      (WIst n inpf x0 Xf 0) := by
  refine blk split_che0 str_che0 prelen_che0 len_che0 _ _ _ ?_
  rintro R N ⟨hfr, h2, h3, hrows⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [b_che0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp [Si])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wib {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i : ℕ) (hi : i < n) :
    Spec prog ω tb 1467 (WIst n inpf x0 Xf i) 5 1472
      (WJst n inpf x0 Xf i 0) := by
  refine blk split_WIb0 str_WIb0 prelen_WIb0 len_WIb0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w60, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hrj : N (100 + n + i) = JB n + i * n := rowj i hi
  have hrx : N (100 + i) = XB n + i * Mv n inpf := rowx i hi
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha hk this; omega) | omega) only [b_WIb0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w55, hrj, hrx]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w55, hrj, hrx]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrj hrx ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp [Sj, w55])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wjb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i j : ℕ) (hj : j < n) :
    Spec prog ω tb 1474 (WJst n inpf x0 Xf i j) 4 1478
      (WKst n inpf x0 Xf i j 0) := by
  refine blk split_WJb0 str_WJb0 prelen_WJb0 len_WJb0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w60, w74, w75, w61, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hrx : N (100 + j) = XB n + j * Mv n inpf := rowx j hj
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha hk this; omega) | omega) only [b_WJb0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, hrx]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, hrx]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hj hHB hcp hcg hrx ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp [Sk])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wkb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i j k : ℕ) (hi : i < n) (hj : j < n) (hk : k < Mv n inpf) :
    Spec prog ω tb 1480 (WKst n inpf x0 Xf i j k) 7 1487
      (WKst n inpf x0 Xf i j (k + 1)) := by
  refine blk split_WKb0 str_WKb0 prelen_WKb0 len_WKb0 _ _ _ ?_
  rintro R N ⟨⟨⟨hfr, h2, h3, hrows⟩, w60, w74, w75, w61, w55⟩, w76, w59, w4⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hxi : R (XB n + i * Mv n inpf + k) = Xf i k := hrows i hi k hk
  have hxj : R (XB n + j * Mv n inpf + k) = Xf j k := hrows j hj k hk
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [b_WKb0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, w76, w59, w4, hxi, hxj]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, w76, w59, w4, hxi, hxj]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hk hHB hcp hcg hxi hxj ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, Sk, Finset.sum_range_succ])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wka {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    Spec prog ω tb 1488 (WKst n inpf x0 Xf i j (Mv n inpf)) 9 1497
      (WJst n inpf x0 Xf i (j + 1)) := by
  refine blk split_WKa0 str_WKa0 prelen_WKa0 len_WKa0 _ _ _ ?_
  rintro R N ⟨⟨⟨hfr, h2, h3, hrows⟩, w60, w74, w75, w61, w55⟩, w76, w59, w4⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hjf : R (JB n + i * n + j) = Jf n inpf i j := jf i hi j hj
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [b_WKa0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, w76, w59, w4, hjf]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55, w76, w59, w4, hjf]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hj hHB hcp hcg hjf ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, Sj, Finset.sum_range_succ]; ring)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wja {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i : ℕ) :
    Spec prog ω tb 1498 (WJst n inpf x0 Xf i n) 1 1499
      (WIst n inpf x0 Xf (i + 1)) := by
  refine blk split_WJa0 str_WJa0 prelen_WJa0 len_WJa0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w60, w74, w75, w61, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [b_WJa0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w74, w75, w61, w55]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp only [Si, Finset.sum_range_succ, w55])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_wia {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1500 (WIst n inpf x0 Xf n) 13 1513
      (MSst n inpf x0 Xf 0) := by
  refine blk split_WIa0 str_WIa0 prelen_WIa0 len_WIa0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w60, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [b_WIa0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w55]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w60, w55]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp only [Finset.prod_range_zero]; try rfl)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_msb {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i : ℕ) (hi : i < n) :
    Spec prog ω tb 1515 (MSst n inpf x0 Xf i) 15 1530
      (MSst n inpf x0 Xf (i + 1)) := by
  refine blk split_MS_b0 str_MS_b0 prelen_MS_b0 len_MS_b0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w18, w60, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  have hrx : N (100 + i) = XB n + i * Mv n inpf := rowx i hi
  have hx : R (XB n + i * Mv n inpf) = Xf i 0 := by
    have := hrows i hi 0 (by have := Mv_ge n inpf; omega); simpa using this
  have hz : R (ZF n + i) = zv n inpf i := zf i hi
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [b_MS_b0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w18, w60, w55, hrx, hx, hz]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w18, w60, w55, hrx, hx, hz]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hi hHB hcp hcg hrx hx hz ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, Finset.prod_range_succ])

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
lemma spec_msa {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1531 (MSst n inpf x0 Xf n) 4 1535
      (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) := by
  refine blk split_MS_a0 str_MS_a0 prelen_MS_a0 len_MS_a0 _ _ _ ?_
  rintro R N ⟨⟨hfr, h2, h3, hrows⟩, w18, w60, w55⟩
  obtain ⟨g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, rowx, rowj, g14, g28, jf, ae, hm, zf, cf⟩ := gf_of n inpf hx0 hfr
  dsimp only at *
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := lay n
  have hlb := hlbL_CH5 n
  have hHB := HBv_eq n inpf
  have hcp := hx0.cfp_lt
  have hcg := hx0.cfp_ge
  simp (config := {maxSteps := 4000000}) (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [b_MS_a0, List.cons_append, List.nil_append,
    runList, stepI, Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w18, w60, w55]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine FrCh.trans n inpf hfr ⟨fun r hr => ?_, fun r hr => ?_⟩
    · unfold chModN at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
    · unfold chModR at hr; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne])
  all_goals try trivial
  all_goals try (dsimp only; simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_self, Function.update_of_ne, g26, g27, g35, g38, g39, g40, g41, g42, g49, g67, g68, g70, g71, g79, g80, g81, g14, g28, h2, h3, w18, w60, w55]; done)
  all_goals try (intro a ha k hk; have := row_lt ha hk; dsimp only; (try simp (disch := first | (clear * - hlb; omega) | (clear * - hlb hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hk; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hi; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg hr; omega) | (clear * - l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 hx0 hHB hcp hcg ha hk this; omega) | omega) only [Function.update_of_ne]); exact hrows a ha k hk)
  all_goals (dsimp only; simp only [w55]; rfl)

lemma spec_wk {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    Spec prog ω tb 1478 (WKst n inpf x0 Xf i j 0) (2 + Mv n inpf * (1 + 8)) 1488
      (WKst n inpf x0 Xf i j (Mv n inpf)) := by
  have hinv : ∀ k ≤ Mv n inpf, ∀ x, WKst n inpf x0 Xf i j k x →
      x.2 59 = k ∧ x.2 27 = Mv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun k _ x hx => ⟨hx.2.2.1, (gf_of n inpf hx0 hx.1.1.1).n27, hx.1.1.2.2.1, hx.1.1.2.1⟩
  have hbody : ∀ k < Mv n inpf, Spec prog ω (tau tb (fun _ => 8) k + 1) 1480 (WKst n inpf x0 Xf i j k) 8 1478
      (WKst n inpf x0 Xf i j (k + 1)) := by
    intro k hk
    have hjm : Spec prog ω (tau tb (fun _ => 8) k + 1 + 7) 1487 (WKst n inpf x0 Xf i j (k + 1)) 1 1478
        (WKst n inpf x0 Xf i j (k + 1)) :=
      Spec.jmp _ 1487 1478 get_WKb1 _ (fun x hx => ⟨hx.1.1.2.2.1, hx.1.1.2.1⟩)
    exact Spec.seq' (spec_wkb n inpf hx0 ω _ Xf i j k hi hj hk) hjm (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1478 1488 59 27 1480 get_WKh0 get_WKh1 (Mv n inpf) tb (fun _ => 8)
    (WKst n inpf x0 Xf i j) hinv hbody
  rwa [loopTime_const] at this

lemma spec_wj {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) (i : ℕ) (hi : i < n) :
    Spec prog ω tb 1472 (WJst n inpf x0 Xf i 0) (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) 1498
      (WJst n inpf x0 Xf i n) := by
  have hinv : ∀ j ≤ n, ∀ x, WJst n inpf x0 Xf i j x → x.2 61 = j ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun j _ x hx => ⟨hx.2.2.2.2.1, (gf_of n inpf hx0 hx.1.1).n26, hx.1.2.2.1, hx.1.2.1⟩
  have hbody : ∀ j < n, Spec prog ω (tau tb (fun _ => 4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1) j + 1) 1474
      (WJst n inpf x0 Xf i j) (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1) 1472 (WJst n inpf x0 Xf i (j + 1)) := by
    intro j hj
    set t0 := tau tb (fun _ => 4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1) j + 1
    have h1 := spec_wjb n inpf hx0 ω t0 Xf i j hj
    have h2 := spec_wk n inpf hx0 ω (t0 + 4) Xf i j hi hj
    have h3 := spec_wka n inpf hx0 ω (t0 + 4 + (2 + Mv n inpf * (1 + 8))) Xf i j hi hj
    have h4 : Spec prog ω (t0 + 4 + (2 + Mv n inpf * (1 + 8)) + 9) 1497 (WJst n inpf x0 Xf i (j + 1)) 1 1472
        (WJst n inpf x0 Xf i (j + 1)) :=
      Spec.jmp _ 1497 1472 get_WKa1 _ (fun x hx => ⟨hx.1.2.2.1, hx.1.2.1⟩)
    exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by ring)
  have := loop_gen (P := prog) (ω := ω) 1472 1498 61 26 1474 get_WJh0 get_WJh1 n tb
    (fun _ => 4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1) (WJst n inpf x0 Xf i) hinv hbody
  rwa [loopTime_const] at this

lemma spec_wi {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1465 (WIst n inpf x0 Xf 0) (2 + n * (10 + n * (17 + 9 * Mv n inpf))) 1500
      (WIst n inpf x0 Xf n) := by
  have hinv : ∀ i ≤ n, ∀ x, WIst n inpf x0 Xf i x → x.2 60 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.1, (gf_of n inpf hx0 hx.1.1).n26, hx.1.2.2.1, hx.1.2.1⟩
  have hbody : ∀ i < n, Spec prog ω (tau tb (fun _ => 5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) + 1 + 1) i + 1) 1467
      (WIst n inpf x0 Xf i) (5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) + 1 + 1) 1465
      (WIst n inpf x0 Xf (i + 1)) := by
    intro i hi
    set t0 := tau tb (fun _ => 5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) + 1 + 1) i + 1
    have h1 := spec_wib n inpf hx0 ω t0 Xf i hi
    have h2 := spec_wj n inpf hx0 ω (t0 + 5) Xf i hi
    have h3 := spec_wja n inpf hx0 ω (t0 + 5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1)))) Xf i
    have h4 : Spec prog ω (t0 + 5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) + 1) 1499
        (WIst n inpf x0 Xf (i + 1)) 1 1465 (WIst n inpf x0 Xf (i + 1)) :=
      Spec.jmp _ 1499 1465 get_WJa1 _ (fun x hx => ⟨hx.1.2.2.1, hx.1.2.1⟩)
    exact (h1.seq (h2.seq (h3.seq h4))).cast rfl (by ring)
  have := loop_gen (P := prog) (ω := ω) 1465 1500 60 26 1467 get_WIh0 get_WIh1 n tb
    (fun _ => 5 + (2 + n * (1 + (4 + (2 + Mv n inpf * (1 + 8)) + 9 + 1))) + 1 + 1) (WIst n inpf x0 Xf) hinv hbody
  rw [loopTime_const] at this
  exact this.cast rfl (by ring)

lemma spec_ms {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1513 (MSst n inpf x0 Xf 0) (2 + n * (1 + 16)) 1531 (MSst n inpf x0 Xf n) := by
  have hinv : ∀ i ≤ n, ∀ x, MSst n inpf x0 Xf i x → x.2 60 = i ∧ x.2 26 = n ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun i _ x hx => ⟨hx.2.2.1, (gf_of n inpf hx0 hx.1.1).n26, hx.1.2.2.1, hx.1.2.1⟩
  have hbody : ∀ i < n, Spec prog ω (tau tb (fun _ => 16) i + 1) 1515 (MSst n inpf x0 Xf i) 16 1513
      (MSst n inpf x0 Xf (i + 1)) := by
    intro i hi
    have hjm : Spec prog ω (tau tb (fun _ => 16) i + 1 + 15) 1530 (MSst n inpf x0 Xf (i + 1)) 1 1513
        (MSst n inpf x0 Xf (i + 1)) :=
      Spec.jmp _ 1530 1513 get_MS_b1 _ (fun x hx => ⟨hx.1.2.2.1, hx.1.2.1⟩)
    exact Spec.seq' (spec_msb n inpf hx0 ω _ Xf i hi) hjm (by norm_num)
  have := loop_gen (P := prog) (ω := ω) 1513 1531 60 26 1515 get_MS_h0 get_MS_h1 n tb (fun _ => 16)
    (MSst n inpf x0 Xf) hinv hbody
  rwa [loopTime_const] at this

lemma spec_che {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (ω : Tape) (tb : ℕ) (Xf : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1461 (E0 n inpf x0 Xf) (Tche n inpf + ret) (if ret = 0 then 1151 else 1295)
      (fun x => FrCh n inpf x0 x ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) := by
  have h1 := spec_che0 n inpf hx0 ω tb Xf
  have h2 := spec_wi n inpf hx0 ω (tb + 4) Xf
  have h3 := spec_wia n inpf hx0 ω (tb + 4 + (2 + n * (10 + n * (17 + 9 * Mv n inpf)))) Xf
  have h4 := spec_ms n inpf hx0 ω (tb + 4 + (2 + n * (10 + n * (17 + 9 * Mv n inpf))) + 13) Xf
  have h5 := spec_msa n inpf hx0 ω (tb + 4 + (2 + n * (10 + n * (17 + 9 * Mv n inpf))) + 13 + (2 + n * (1 + 16))) Xf
  have hA := h1.seq (h2.seq (h3.seq (h4.seq h5)))
  set t5 := tb + (4 + ((2 + n * (10 + n * (17 + 9 * Mv n inpf))) + (13 + ((2 + n * (1 + 16)) + 4))))
  have hpost : ∀ x, (E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) →
      FrCh n inpf x0 x ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf :=
    fun x hx => ⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hx.2.1, hx.2.2⟩
  rcases hx0.ret01 with hr | hr
  · subst hr
    rw [if_pos rfl]
    have hb : Spec prog ω t5 1535 (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) 1 1151
        (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) :=
      Spec.nblt_true _ 1535 68 2 1151 get_MS_a1 _ (fun x hx => by
        rw [(gf_of n inpf hx0 hx.1.1).n68, hx.1.2.1]; omega)
    exact ((hA.seq hb).mono (fun x hx => hx) hpost).cast rfl (by unfold Tche; ring)
  · subst hr
    rw [if_neg (by norm_num)]
    have hb : Spec prog ω t5 1535 (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) 1 1536
        (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) :=
      Spec.nblt_false _ 1535 68 2 1151 get_MS_a1 _ (fun x hx => by
        rw [(gf_of n inpf hx0 hx.1.1).n68, hx.1.2.1]; omega)
    have hj : Spec prog ω (t5 + 1) 1536 (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) 1 1295
        (fun x => E0 n inpf x0 Xf x ∧ x.1 18 = Wv n inpf Xf ∧ x.1 19 = MSGv n inpf Xf) :=
      Spec.jmp _ 1536 1295 get_chd0 _ (fun x hx => ⟨hx.1.2.2.1, hx.1.2.1⟩)
    exact ((hA.seq (hb.seq hj)).mono (fun x hx => hx) hpost).cast rfl (by unfold Tche; ring)

end CH5
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section CH6
variable (n : ℕ) (inpf : ℕ → ℝ)

lemma spec_step {len cfp : ℕ} {sc : ℝ} {ret : ℕ} {x0 : Regs} (hx0 : ChainPre n inpf len cfp sc ret x0)
    (hn : 0 < n) (ω : Tape) (tb j : ℕ) (X : ℕ → ℕ → ℝ) :
    Spec prog ω tb 1356 (Cpre n inpf x0 X j) (Tbody n inpf) 1354
      (Cpre n inpf x0 (fun a k => if a = siteR n ω tb j then
          spv (dU (cyc n inpf (fun i => x0.1 (cfp + i)) (siteR n ω tb j))
            (wv n inpf X (siteR n ω tb j) (suv n sc j))
            (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf)) k) else X a k) (j + 1)) := by
  have hs := siteR_lt n hn ω tb j
  set s := siteR n ω tb j
  have h0 := spec_c0 n inpf hx0 ω tb j X
  have h1 := spec_c1 n inpf hx0 ω (tb + 40) j X (if j < n then (j : ℝ) else (ω tb).2 * n) ((n : ℝ) - 1)
    (suv n sc j) s (siteR_eq n hn ω tb j) hs
  have h2 := spec_fl n inpf hx0 ω (tb + 40 + 31) X j s (suv n sc j) hs
  have h3 := spec_fla n inpf hx0 ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n)))) X j s (suv n sc j) hs
  have h4 : Spec prog ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2) 1460
      (fun x => FLst n inpf x0 cfp X j s (suv n sc j) (Mv n inpf) x ∧ x.2 24 = HBv n inpf ∧
        x.2 25 = XB n + n * Mv n inpf) 1 2
      (fun x => FLst n inpf x0 cfp X j s (suv n sc j) (Mv n inpf) x ∧ x.2 24 = HBv n inpf ∧
        x.2 25 = XB n + n * Mv n inpf) :=
    Spec.jmp _ 1460 2 get_FL_a1 _ (fun x hx => ⟨hx.1.1.2.2.2.1, hx.1.1.2.2.1⟩)
  have h5 := (spec_samp n inpf hx0 ω (tb + 76 + Mv n inpf * (20 + 11 * n)) X j s (suv n sc j) hs).cast
    (show tb + 76 + Mv n inpf * (20 + 11 * n) =
      tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2 + 1 by ring) rfl
  have h6 := spec_after n inpf hx0 ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2 + 1 +
    T9 (Mv n inpf)) X j s (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s) (wv n inpf X s (suv n sc j))
      (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf)))
  have h7 := spec_cv n inpf hx0 ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2 + 1 +
    T9 (Mv n inpf) + 1) X j s (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s) (wv n inpf X s (suv n sc j))
      (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf))) hs
  have h8 := spec_cva n inpf hx0 ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2 + 1 +
    T9 (Mv n inpf) + 1 + (2 + Mv n inpf * (1 + 13))) X j s (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s)
      (wv n inpf X s (suv n sc j)) (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf)))
  have h9 : Spec prog ω (tb + 40 + 31 + (2 + Mv n inpf * (1 + (19 + 11 * n))) + 2 + 1 +
      T9 (Mv n inpf) + 1 + (2 + Mv n inpf * (1 + 13)) + 1) 450
      (Cpre n inpf x0 (fun a k => if a = s then spv (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s)
        (wv n inpf X s (suv n sc j)) (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf)) k) else X a k)
        (j + 1)) 1 1354
      (Cpre n inpf x0 (fun a k => if a = s then spv (dU (cyc n inpf (fun i => x0.1 (cfp + i)) s)
        (wv n inpf X s (suv n sc j)) (uOf ω (tb + 76 + Mv n inpf * (20 + 11 * n)) (Mv n inpf)) k) else X a k)
        (j + 1)) :=
    Spec.jmp _ 450 1354 get_CVa1 _ (fun x hx => ⟨hx.2.2.2.1, hx.2.2.1⟩)
  exact (h0.seq (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9))))))))).cast rfl
    (by unfold Tbody; ring)

lemma wv_congr (X X' : ℕ → ℕ → ℝ) (s : ℕ) (su : ℝ) (hs : s < n)
    (h : su = 0 ∨ ∀ a < n, ∀ k, X a k = X' a k) : wv n inpf X s su = wv n inpf X' s su := by
  funext k
  unfold wv fld
  rcases h with h | h
  · subst h; simp
  · congr 2
    rw [Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.mem_range.1 hi) k]), h s hs k]

lemma chX_indep (hn : 0 < n) (cfa : ℕ → ℝ) (sc : ℝ) (ω : Tape) (t : ℕ) (X0 X0' : ℕ → ℕ → ℝ) :
    ∀ j, ∀ a < n, a < j → ∀ k, chX n inpf cfa sc ω t X0 j a k = chX n inpf cfa sc ω t X0' j a k := by
  intro j
  induction j with
  | zero => intro a _ h; omega
  | succ j ih =>
    intro a ha haj k
    have hs := siteOf_lt n inpf hn ω t j
    simp only [chX]
    by_cases has : a = siteOf n inpf ω t j
    · rw [if_pos has, if_pos has]
      congr 2
      apply wv_congr n inpf _ _ _ _ hs
      by_cases hj : j < n
      · left; simp [suv, hj]
      · right; intro b hb k'; exact ih b hb (by omega) k'
    · rw [if_neg has, if_neg has]
      apply ih a ha _ k
      by_cases hj : j < n
      · have : siteOf n inpf ω t j = j := by simp [siteOf, hj]
        omega
      · omega

lemma Wv_congr (X X' : ℕ → ℕ → ℝ) (h : ∀ a < n, ∀ k, X a k = X' a k) : Wv n inpf X = Wv n inpf X' := by
  unfold Wv
  have e : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      Jf n inpf i j * ∑ k ∈ Finset.range (Mv n inpf), X i k * X j k =
      Jf n inpf i j * ∑ k ∈ Finset.range (Mv n inpf), X' i k * X' j k := by
    intro i hi j hj
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [h i (Finset.mem_range.1 hi) k, h j (Finset.mem_range.1 hj) k]
  rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => e i hi j hj))]

lemma MSGv_congr (X X' : ℕ → ℕ → ℝ) (h : ∀ a < n, ∀ k, X a k = X' a k) : MSGv n inpf X = MSGv n inpf X' := by
  unfold MSGv
  exact Finset.prod_congr rfl (fun i hi => by rw [h i (Finset.mem_range.1 hi) 0])

end CH6
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

theorem spec_chain {n : ℕ} {inpf : ℕ → ℝ} {len : ℕ} (hn : 0 < n) (ω : Tape) (t : ℕ) (cfp : ℕ) (sc : ℝ)
    (ret : ℕ) (x0 : Regs) (hx0 : ChainPre n inpf len cfp sc ret x0) :
    Spec prog ω t 1353 (fun x => x = x0) (Tch n inpf + ret) (if ret = 0 then 1151 else 1295)
      (fun x => FrCh n inpf x0 x ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧
        x.1 18 = Wv n inpf (chFin n inpf (fun i => x0.1 (cfp + i)) sc ω t) ∧
        x.1 19 = MSGv n inpf (chFin n inpf (fun i => x0.1 (cfp + i)) sc ω t)) := by
  have hc0 : Spec prog ω t 1353 (fun x => x = x0) 1 1354
      (Cpre n inpf x0 (fun a k => x0.1 (XB n + a * Mv n inpf + k)) 0) := by
    refine blk split_chain0 str_chain0 prelen_chain0 len_chain0 _ _ _ ?_
    intro R N hx
    subst hx
    simp only [b_chain0, runList, stepI]
    have e2 := hx0.hm2.1.1.n2
    have e3 := hx0.hm2.1.1.n3
    dsimp only at e2 e3
    rw [Function.update_of_ne (by omega)] at e2 e3
    refine ⟨⟨fun r hr => ?_, fun r _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    · unfold chModN at hr; dsimp only; rw [Function.update_of_ne (by omega)]
    · simp
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e2
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact e3
    · intro a _ k _; rfl
  have hinv : ∀ j ≤ n + TTv n inpf, ∀ x,
      Cpre n inpf x0 (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t (fun a k => x0.1 (XB n + a * Mv n inpf + k)) j) j x →
      x.2 57 = j ∧ x.2 49 = n + TTv n inpf ∧ x.2 3 = 0 ∧ x.2 2 = 1 :=
    fun j _ x hx => ⟨hx.2.1, (gf_of n inpf hx0 hx.1).n49, hx.2.2.2.1, hx.2.2.1⟩
  have hbody : ∀ j < n + TTv n inpf, Spec prog ω (tau (t + 1) (fun _ => Tbody n inpf) j + 1) 1356
      (fun x => Cpre n inpf x0 (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t
        (fun a k => x0.1 (XB n + a * Mv n inpf + k)) j) j x) (Tbody n inpf) 1354
      (fun x => Cpre n inpf x0 (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t
        (fun a k => x0.1 (XB n + a * Mv n inpf + k)) (j + 1)) (j + 1) x) := by
    intro j _
    have := spec_step n inpf hx0 hn ω (uT n inpf t j) j
      (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t (fun a k => x0.1 (XB n + a * Mv n inpf + k)) j)
    exact this.cast (by rw [tau_const]; unfold uT; ring) rfl
  have hloop := loop_gen (P := prog) (ω := ω) 1354 1461 57 49 1356 get_chh0 get_chh1 (n + TTv n inpf) (t + 1)
    (fun _ => Tbody n inpf) (fun j => Cpre n inpf x0 (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t
        (fun a k => x0.1 (XB n + a * Mv n inpf + k)) j) j) hinv hbody
  have hche := spec_che n inpf hx0 ω (t + 1 + loopTime (fun _ => Tbody n inpf) (n + TTv n inpf))
    (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t (fun a k => x0.1 (XB n + a * Mv n inpf + k)) (n + TTv n inpf))
  have hind : ∀ a < n, ∀ k,
      chX n inpf (fun i => x0.1 (cfp + i)) sc ω t (fun a k => x0.1 (XB n + a * Mv n inpf + k)) (n + TTv n inpf) a k =
        chFin n inpf (fun i => x0.1 (cfp + i)) sc ω t a k :=
    fun a ha k => chX_indep n inpf hn _ sc ω t _ _ (n + TTv n inpf) a ha (by omega) k
  set Xf := chX n inpf (fun i => x0.1 (cfp + i)) sc ω t (fun a k => x0.1 (XB n + a * Mv n inpf + k))
    (n + TTv n inpf) with hXf
  have hche' : Spec prog ω (t + 1 + loopTime (fun _ => Tbody n inpf) (n + TTv n inpf)) 1461
      (Cpre n inpf x0 Xf (n + TTv n inpf)) (Tche n inpf + ret) (if ret = 0 then 1151 else 1295)
      (fun x => FrCh n inpf x0 x ∧ x.2 2 = 1 ∧ x.2 3 = 0 ∧
        x.1 18 = Wv n inpf (chFin n inpf (fun i => x0.1 (cfp + i)) sc ω t) ∧
        x.1 19 = MSGv n inpf (chFin n inpf (fun i => x0.1 (cfp + i)) sc ω t)) := by
    refine hche.mono (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩) (fun x hx => ?_)
    obtain ⟨a1, a2, a3, a4, a5⟩ := hx
    exact ⟨a1, a2, a3, a4.trans (Wv_congr n inpf _ _ hind), a5.trans (MSGv_congr n inpf _ _ hind)⟩
  have hc0' : Spec prog ω t 1353 (fun x => x = x0) 1 1354
      (Cpre n inpf x0 (chX n inpf (fun i => x0.1 (cfp + i)) sc ω t
        (fun a k => x0.1 (XB n + a * Mv n inpf + k)) 0) 0) := hc0
  have hall := hc0'.seq (hloop.seq hche')
  refine hall.cast rfl ?_
  rw [loopTime_const]; unfold Tch; ring

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Timing
variable (n : ℕ) (inpf : ℕ → ℝ)

def TbJS : ℕ := Tch n inpf + 18
def TJS : ℕ := 2 + MSv n inpf * (1 + TbJS n inpf)
def TbSG : ℕ := 13 + TJS n inpf + 12
def TSG : ℕ := 2 + LLv n inpf * (1 + TbSG n inpf)
def TbRH : ℕ := 4 + TSG n inpf + 6
def TRH : ℕ := 2 + RRv n inpf * (1 + TbRH n inpf)
def TBZ : ℕ := 2 + (NBKv n inpf + 1) * (1 + 5)
def TBC : ℕ := 2 + RRv n inpf * (1 + 35)
def TSC : ℕ := 2 + NBKv n inpf * (1 + 24)
def TbEL : ℕ := 1 + TRH n inpf + 1 + TBZ n inpf + 1 + TBC n inpf + 6 + TSC n inpf + 19
def TEL : ℕ := 2 + 2 * (1 + TbEL n inpf)
def TbMN : ℕ := 7 + (Tch n inpf + 1) + 16
def TMN : ℕ := 2 + NAv n inpf * (1 + TbMN n inpf)

def tRH (T0 e : ℕ) : ℕ := T0 + e * (1 + TbEL n inpf) + 1 + 1
def tSG (T0 e rho : ℕ) : ℕ := tRH n inpf T0 e + rho * (1 + TbRH n inpf) + 1 + 4
def tJS (T0 e rho stg : ℕ) : ℕ := tSG n inpf T0 e rho + stg * (1 + TbSG n inpf) + 1 + 13

def τEL (T0 e rho stg js : ℕ) : ℕ := tJS n inpf T0 e rho stg + js * (1 + TbJS n inpf) + 1 + 2

def tMN (T0 : ℕ) : ℕ := T0 + TEL n inpf + 4
def τMN (T0 a : ℕ) : ℕ := tMN n inpf T0 + a * (1 + TbMN n inpf) + 1 + 7

def elRho (c : ℕ) : ℕ := c / MSv n inpf / LLv n inpf % RRv n inpf
def elJs (c : ℕ) : ℕ := c % MSv n inpf

def τC (T0 c : ℕ) : ℕ :=
  if c < NEL n inpf then τEL n inpf T0 (elE n inpf c) (elRho n inpf c) (elStg n inpf c) (elJs n inpf c)
  else τMN n inpf T0 (c - NEL n inpf)

def Tpost : ℕ := TEL n inpf + 4 + TMN n inpf + 41

def WcF (ω : Tape) (T0 c : ℕ) : ℝ :=
  Wv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τC n inpf T0 c))
def ScF (ω : Tape) (T0 c : ℕ) : ℝ :=
  MSGv n inpf (chFin n inpf (cfC n inpf c) (scC n inpf c) ω (τC n inpf T0 c))

def Ypart (Wc : ℕ → ℝ) (e rho stg : ℕ) : ℝ :=
  ∏ s ∈ Finset.range stg,
    ((∑ js ∈ Finset.range (MSv n inpf),
        Real.exp (Wc (idxEL n inpf e rho s js) * ceV n inpf e * (1 / Lr n inpf))) / (MSv n inpf : ℝ))
def JSsum (Wc : ℕ → ℝ) (e rho stg js : ℕ) : ℝ :=
  ∑ j ∈ Finset.range js, Real.exp (Wc (idxEL n inpf e rho stg j) * ceV n inpf e * (1 / Lr n inpf))
def cntP (Wc : ℕ → ℝ) (e rho b : ℕ) : ℝ :=
  (((Finset.range rho).filter (fun r => bkv n inpf (Yv n inpf Wc e r) = b)).card : ℝ)
def accP (Wc : ℕ → ℝ) (e bk : ℕ) : ℝ := ∑ b ∈ Finset.range bk, cntv n inpf Wc e b
def ansP (Wc : ℕ → ℝ) (e bk : ℕ) : ℝ :=
  ∑ b ∈ Finset.range bk,
    (if (∑ b' ∈ Finset.range (b + 1), cntv n inpf Wc e b') - ((CMv n inpf : ℝ) + 1) < 0 then 1 else 0)
def SAP (Wm Sm : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ Finset.range a, Real.exp (Wm j * (1 / Lr n inpf)) * Sm j

end Timing

def HM2' (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (x : Regs) : Prop :=
  HM2 n inpf len (x.1, Function.update x.2 63 (T2 n))

def Gb (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (x : Regs) : Prop :=
  HM2' n inpf len x ∧ x.1 21 = D0v n inpf ∧ x.1 22 = DFv n inpf

section Inv
variable (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (ω : Tape) (T0 : ℕ)

def ELI (e : ℕ) (x : Regs) : Prop :=
  Gb n inpf len x ∧ x.2 53 = e ∧ x.2 67 = FLF n + e * n ∧
    x.2 84 = XB n + n * Mv n inpf + Mv n inpf + e * RRv n inpf ∧ x.1 13 = ceV n inpf e ∧
    (1 ≤ e → x.1 23 = Ev n inpf (WcF n inpf ω T0) 0) ∧ (2 ≤ e → x.1 24 = Ev n inpf (WcF n inpf ω T0) 1)

def YI (e rho : ℕ) (x : Regs) : Prop :=
  ∀ r < rho, x.1 (XB n + n * Mv n inpf + Mv n inpf + e * RRv n inpf + r) = Yv n inpf (WcF n inpf ω T0) e r

def RHI (e rho : ℕ) (x : Regs) : Prop :=
  ELI n inpf len ω T0 e x ∧ x.2 54 = rho ∧ YI n inpf ω T0 e rho x

def SGI (e rho stg : ℕ) (x : Regs) : Prop :=
  RHI n inpf len ω T0 e rho x ∧ x.2 55 = stg ∧ x.1 17 = Ypart n inpf (WcF n inpf ω T0) e rho stg

def JSI (e rho stg js : ℕ) (x : Regs) : Prop :=
  SGI n inpf len ω T0 e rho stg x ∧ x.1 14 = (stg : ℝ) * ceV n inpf e * (1 / Lr n inpf) ∧ x.2 56 = js ∧
    x.1 16 = JSsum n inpf (WcF n inpf ω T0) e rho stg js

end Inv

lemma chX_congr {n : ℕ} (hn : 0 < n) (inpf : ℕ → ℝ) (cfa cfa' : ℕ → ℝ) (hc : ∀ i < n, cfa i = cfa' i)
    (sc : ℝ) (ω : Tape) (t : ℕ) (X0 : ℕ → ℕ → ℝ) : ∀ j, chX n inpf cfa sc ω t X0 j = chX n inpf cfa' sc ω t X0 j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [chX, ih]
    have : cyc n inpf cfa (siteOf n inpf ω t j) = cyc n inpf cfa' (siteOf n inpf ω t j) := by
      unfold cyc; rw [hc _ (siteOf_lt n inpf hn ω t j)]
    rw [this]

lemma chFin_congr {n : ℕ} (hn : 0 < n) (inpf : ℕ → ℝ) (cfa cfa' : ℕ → ℝ) (hc : ∀ i < n, cfa i = cfa' i)
    (sc : ℝ) (ω : Tape) (t : ℕ) : chFin n inpf cfa sc ω t = chFin n inpf cfa' sc ω t := by
  unfold chFin; exact chX_congr hn inpf cfa cfa' hc sc ω t _ _

end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15P TFIMPhaseDiagram.Classical.MF
  TFIMPhaseDiagram.Classical.MI

section Inv2
variable (n : ℕ) (inpf : ℕ → ℝ) (len : ℕ) (ω : Tape) (T0 : ℕ)

def BZI (e b : ℕ) (x : Regs) : Prop :=
  ELI n inpf len ω T0 e x ∧ YI n inpf ω T0 e (RRv n inpf) x ∧ x.2 85 = b ∧ ∀ k < b, x.1 (XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + k) = 0
def BCI (e rho : ℕ) (x : Regs) : Prop :=
  ELI n inpf len ω T0 e x ∧ YI n inpf ω T0 e (RRv n inpf) x ∧ x.2 54 = rho ∧
    ∀ k < NBKv n inpf + 1, x.1 (XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + k) = cntP n inpf (WcF n inpf ω T0) e rho k
def SCI (e bk : ℕ) (x : Regs) : Prop :=
  ELI n inpf len ω T0 e x ∧ (∀ k < NBKv n inpf + 1, x.1 (XB n + n * Mv n inpf + Mv n inpf + RRv n inpf + RRv n inpf + k) = cntv n inpf (WcF n inpf ω T0) e k) ∧ x.2 85 = bk ∧
    x.1 55 = accP n inpf (WcF n inpf ω T0) e bk ∧ x.1 56 = ansP n inpf (WcF n inpf ω T0) e bk
def MNI (a : ℕ) (x : Regs) : Prop :=
  Gb n inpf len x ∧ x.1 23 = Ev n inpf (WcF n inpf ω T0) 0 ∧ x.1 24 = Ev n inpf (WcF n inpf ω T0) 1 ∧ x.2 56 = a ∧
    x.1 20 = SAP n inpf (fun j => WcF n inpf ω T0 (NEL n inpf + j)) (fun j => ScF n inpf ω T0 (NEL n inpf + j)) a
def FinO (x : Regs) : Prop :=
  x.1 len = OutG n inpf (WcF n inpf ω T0) (ScF n inpf ω T0) * (reim n inpf n).1 ∧
    x.1 (len + 1) = OutG n inpf (WcF n inpf ω T0) (ScF n inpf ω T0) * (reim n inpf n).2
end Inv2

lemma min_eq' (a c : ℝ) : (a + c - |a - c|) / 2 = min a c := by
  rcases le_total a c with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

lemma bkv_fold (n : ℕ) (inpf : ℕ → ℝ) (y : ℝ) :
    ⌊min ((Real.log y + Lr n inpf) / bwv n inpf) (NBKv n inpf : ℝ)⌋₊ = bkv n inpf y := rfl

lemma bkv_le (n : ℕ) (inpf : ℕ → ℝ) (y : ℝ) : bkv n inpf y ≤ NBKv n inpf :=
  Nat.floor_le_of_le (min_le_right _ _)

lemma cntP_succ (n : ℕ) (inpf : ℕ → ℝ) (Wc : ℕ → ℝ) (e rho k : ℕ) :
    cntP n inpf Wc e (rho + 1) k =
      cntP n inpf Wc e rho k + (if bkv n inpf (Yv n inpf Wc e rho) = k then 1 else 0) := by
  unfold cntP
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
  · simp

end TFIMPhaseDiagram.Classical.M11

end
end


