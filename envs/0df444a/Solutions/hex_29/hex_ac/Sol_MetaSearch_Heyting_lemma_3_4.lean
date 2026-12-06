-- Prove2me | solution 1 for MetaSearch.Heyting.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T03:42:25.116624+00:00
-- url     : https://prove2.me/submissions/e8addc3c-a715-421f-b15a-b85e21a866d8

import Mathlib
import Definitions.hex_7d.hex_cc.Def_MetaSearch_Heyting_Machine
import Definitions.hex_ac.hex_9e.Def_MetaSearch_Heyting_SearchProblem
import Definitions.hex_60.hex_cc.Def_MetaSearch_Heyting_JoinMeet
import Definitions.hex_96.hex_50.Def_MetaSearch_Heyting_Refutation
import Definitions.hex_96.hex_aa.Def_MetaSearch_Heyting_Ideal

namespace MetaSearch.Heyting

namespace MSLib

/-! ### Runs -/

theorem runFor_halted (M : Machine) (c : Config) (h : M.step c = none) :
    ∀ n, M.runFor n c = c
  | 0 => rfl
  | n + 1 => by simp [Machine.runFor, h]

theorem runFor_add (M : Machine) : ∀ (a b : ℕ) (c : Config),
    M.runFor (a + b) c = M.runFor b (M.runFor a c)
  | 0, b, c => by simp [Machine.runFor]
  | a + 1, b, c => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    cases h : M.step c with
    | none =>
      simp only [Machine.runFor, h]
      rw [runFor_halted M c h]
    | some c' =>
      simp only [Machine.runFor, h]
      exact runFor_add M a b c'

theorem runFor_succ_of_step (M : Machine) (c c' : Config) (h : M.step c = some c') (n : ℕ) :
    M.runFor (n + 1) c = M.runFor n c' := by
  simp [Machine.runFor, h]

/-- Halting outputs persist with more time. -/
theorem evalWithin_mono (M : Machine) (x : List Bool) {t t' : ℕ} (htt : t ≤ t') {o : List Bool}
    (h : M.evalWithin x t = some o) : M.evalWithin x t' = some o := by
  unfold Machine.evalWithin at h ⊢
  simp only at h ⊢
  cases hs : M.step (M.runFor t (M.init x)) with
  | some _ => rw [hs] at h; simp at h
  | none =>
    rw [hs] at h
    obtain ⟨d, rfl⟩ : ∃ d, t' = t + d := ⟨t' - t, by omega⟩
    rw [runFor_add, runFor_halted M _ hs, hs]
    exact h

theorem evalWithin_none_anti (M : Machine) (x : List Bool) {t t' : ℕ} (htt : t ≤ t')
    (h : M.evalWithin x t' = none) : M.evalWithin x t = none := by
  cases h' : M.evalWithin x t with
  | none => rfl
  | some o => rw [evalWithin_mono M x htt h'] at h; simp at h

theorem p_mono {k l : ℕ} (hkl : k ≤ l) (n : ℕ) : p k n ≤ p l n := by
  unfold p
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · simp [Nat.zero_pow hl]; omega
    · simp [Nat.zero_pow hk, Nat.zero_pow (lt_of_lt_of_le hk hkl)]; omega
  · have := Nat.pow_le_pow_right hn hkl
    omega

/-! ### The identity machine -/

def idM : Machine := ⟨0, []⟩

theorem bitsUntilBlank_map (s : List Bool) : bitsUntilBlank (s.map some) = s := by
  induction s with
  | nil => rfl
  | cons b s ih => simp [bitsUntilBlank, ih]

theorem output_ofString (x : List Bool) : (Tape.ofString x).output = x := by
  cases x with
  | nil => rfl
  | cons b s => simp [Tape.ofString, Tape.output, bitsUntilBlank, bitsUntilBlank_map]

theorem idM_step (c : Config) : idM.step c = none := by
  simp [Machine.step, Machine.findRule, idM]

theorem polyTime_id : PolyTimeFun id := by
  refine ⟨idM, 0, fun x => ?_⟩
  unfold Machine.evalWithin
  simp only
  rw [runFor_halted _ _ (idM_step _), idM_step]
  simp [Machine.init, idM, output_ofString]

/-! ### The machine `⟨x, y⟩ ↦ y` -/

/-- Scan the doubled bits of `x` and stop just after the separator `01`. -/
def sndM : Machine :=
  ⟨0, [⟨0, [some false], 1, [], [Dir.right]⟩, ⟨0, [some true], 3, [], [Dir.right]⟩,
       ⟨1, [some false], 0, [], [Dir.right]⟩, ⟨1, [some true], 2, [], [Dir.right]⟩,
       ⟨3, [some true], 0, [], [Dir.right]⟩]⟩

/-- A one-tape configuration reading the bit string `s`, with `L` left of the head. -/
def tapeOf (L : List Sym) : List Bool → Tape
  | [] => ⟨L, none, []⟩
  | b :: s => ⟨L, some b, s.map some⟩

theorem move_tapeOf (L : List Sym) (b : Bool) (s : List Bool) :
    Tape.move Dir.right (tapeOf L (b :: s)) = tapeOf (some b :: L) s := by
  cases s with
  | nil => rfl
  | cons a s => rfl

theorem step_sndM (q : ℕ) (L : List Sym) (b : Bool) (s : List Bool) (q' : ℕ)
    (hr : sndM.findRule ⟨q, [tapeOf L (b :: s)]⟩ = some ⟨q, [some b], q', [], [Dir.right]⟩) :
    sndM.step ⟨q, [tapeOf L (b :: s)]⟩ = some ⟨q', [tapeOf (some b :: L) s]⟩ := by
  unfold Machine.step
  rw [hr]
  simp only [Option.map_some, List.mapIdx_cons, List.mapIdx_nil, List.getD_nil,
    List.getD_cons_zero]
  congr
  rw [← move_tapeOf]
  rfl

theorem run_sndM (y : List Bool) : ∀ (x : List Bool) (L : List Sym) (m : ℕ),
    ∃ L', sndM.runFor (2 * x.length + 2 + m)
      ⟨0, [tapeOf L (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y)]⟩ = ⟨2, [tapeOf L' y]⟩
  | [], L, m => by
    refine ⟨some true :: some false :: L, ?_⟩
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, List.cons_append]
    rw [show 2 * 0 + 2 + m = (m + 1) + 1 by omega]
    rw [runFor_succ_of_step _ _ _ (step_sndM 0 L false (true :: y) 1 rfl)]
    rw [runFor_succ_of_step _ _ _ (step_sndM 1 _ true y 2 rfl)]
    apply runFor_halted
    cases y with
    | nil => rfl
    | cons a y => cases a <;> rfl
  | b :: x, L, m => by
    obtain ⟨L', hL'⟩ := run_sndM y x (some b :: some b :: L) m
    refine ⟨L', ?_⟩
    simp only [List.flatMap_cons, List.length_cons, List.cons_append, List.append_assoc] at hL' ⊢
    rw [show 2 * (x.length + 1) + 2 + m = (2 * x.length + 2 + m + 1) + 1 by omega]
    cases b with
    | false =>
      rw [runFor_succ_of_step _ _ _ (step_sndM 0 L false _ 1 rfl)]
      rw [runFor_succ_of_step _ _ _ (step_sndM 1 _ false _ 0 rfl)]
      simpa using hL'
    | true =>
      rw [runFor_succ_of_step _ _ _ (step_sndM 0 L true _ 3 rfl)]
      rw [runFor_succ_of_step _ _ _ (step_sndM 3 _ true _ 0 rfl)]
      simpa using hL'

theorem output_tapeOf (L : List Sym) (y : List Bool) : (tapeOf L y).output = y := by
  cases y with
  | nil => rfl
  | cons b s => simp [tapeOf, Tape.output, bitsUntilBlank, bitsUntilBlank_map]

theorem ofString_eq (x : List Bool) : Tape.ofString x = tapeOf [] x := by
  cases x <;> rfl

theorem step_two (L : List Sym) (y : List Bool) : sndM.step ⟨2, [tapeOf L y]⟩ = none := by
  cases y with
  | nil => rfl
  | cons a y => cases a <;> rfl

theorem polyTime_snd : PolyTimeFun₂ (fun _ y => y) := by
  refine ⟨sndM, 3, fun x y => ?_⟩
  have hle : 2 * x.length + 2 ≤ p 3 (x.length + y.length) := by
    unfold p
    have h1 : x.length ≤ x.length + y.length := by omega
    set a := x.length + y.length
    have : 2 * a + 2 ≤ a ^ 3 + 3 := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a <;> norm_num
      · nlinarith [Nat.mul_le_mul h h]
    omega
  obtain ⟨m, hm⟩ : ∃ m, p 3 (x.length + y.length) = 2 * x.length + 2 + m :=
    ⟨p 3 (x.length + y.length) - (2 * x.length + 2), by omega⟩
  obtain ⟨L', hL'⟩ := run_sndM y x [] m
  unfold Machine.evalWithin
  simp only
  rw [hm]
  have hinit : sndM.init (pair x y) = ⟨0, [tapeOf [] (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y)]⟩ := by
    simp [Machine.init, sndM, pair, ofString_eq]
  rw [hinit, hL', step_two]
  simp [output_tapeOf]

end MSLib

end MetaSearch.Heyting


namespace MetaSearch.Heyting

open MSLib in
theorem arrow_anti (R S : SearchProblem) {k l : ℕ} (hkl : k ≤ l) :
    arrow l R S ⊆ arrow k R S := by
  intro q hq cf cg f g h1 h2 h3
  obtain ⟨x, y, hxy, hc⟩ := hq cf cg f g h1 h2 h3
  refine ⟨x, y, hxy, ?_⟩
  have hf := p_mono hkl (x.length + cf.length)
  have hg := p_mono hkl (x.length + y.length + cg.length)
  rcases hc with hc | hc | ⟨u, v, hu, hv, hS, hR⟩
  · exact Or.inl (evalWithin_none_anti _ _ hf hc)
  · exact Or.inr (Or.inl (evalWithin_none_anti _ _ hg hc))
  · cases hu' : f.evalWithin x (p k (x.length + cf.length)) with
    | none => exact Or.inl rfl
    | some u' =>
      cases hv' : g.evalWithin (pair x y) (p k (x.length + y.length + cg.length)) with
      | none => exact Or.inr (Or.inl rfl)
      | some v' =>
        have e1 := evalWithin_mono _ _ hf hu'
        have e2 := evalWithin_mono _ _ hg hv'
        rw [hu] at e1; rw [hv] at e2
        cases e1; cases e2
        exact Or.inr (Or.inr ⟨u, v, rfl, rfl, hS, hR⟩)

open MSLib in
theorem lemma_3_4 (R S : SearchProblem) (k l : ℕ) (hkl : k ≤ l) :
    Reduces (arrow k R S) (arrow l R S) :=
  ⟨id, fun _ y => y, polyTime_id, polyTime_snd, fun _ _ h => arrow_anti R S hkl h⟩

end MetaSearch.Heyting

open MetaSearch.Heyting in
theorem solution (R S : SearchProblem) (k l : ℕ) (hkl : k ≤ l) :
    Reduces (arrow k R S) (arrow l R S) :=
  MetaSearch.Heyting.lemma_3_4 R S k l hkl
