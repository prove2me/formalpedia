-- Prove2me | solution 1 for OptCorrEqEFG.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:01:36.441987+00:00
-- url     : https://prove2.me/submissions/15d9f9d3-0618-4091-83d1-0bd7f3f74923

import Theorems.hex_c6.hex_e5.Thm_OptCorrEqEFG_nash_system_correct
import Theorems.hex_26.hex_fa.Thm_OptCorrEqEFG_nash_sentence_correct
import Theorems.hex_77.hex_27.Thm_OptCorrEqEFG_write_nash_sentence
import Theorems.hex_1c.hex_ce.Thm_OptCorrEqEFG_three_player_welfare_hard
import Theorems.hex_9c.hex_54.Thm_OptCorrEqEFG_three_player_threshold_embedding
import Theorems.hex_ba.hex_61.Thm_CookPvsNP_polyReducible_trans
open OptCorrEqEFG OptCorrEqEFG.NashFormula

open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement
set_option autoImplicit false

private theorem read_bits (n : ℕ) :
    n.bits.foldr (fun b v => Nat.bit b v) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h,List.foldr_cons,ih]

private theorem head_len (n m : ℕ) (x y : Word)
    (h : List.replicate n true ++ false :: x = List.replicate m true ++ false :: y) :
    n = m ∧ x = y := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [List.replicate_succ]
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      have ht := congrArg List.tail h
      obtain ⟨rfl,rfl⟩ := ih m (by simpa [List.replicate_succ] using ht)
      exact ⟨rfl,rfl⟩

private theorem words {α : Type} (a b x y : List α) (h : a ++ x = b ++ y)
    (hl : a.length = b.length) : a=b ∧ x=y := by
  have h1 := congrArg (List.take a.length) h
  have h2 := congrArg (List.drop a.length) h
  exact ⟨by simpa [hl] using h1,by simpa [hl] using h2⟩

private theorem nat_prefix {n m : ℕ} {s t : Word}
    (h : encodeNat n ++ s = encodeNat m ++ t) : n=m ∧ s=t := by
  simp only [encodeNat,List.append_assoc,List.cons_append,List.nil_append] at h
  obtain ⟨hl,ht⟩ := head_len _ _ _ _ h
  obtain ⟨hb,h'⟩ := words _ _ _ _ ht hl
  exact ⟨by rw [← read_bits n,hb,read_bits],h'⟩

private theorem nat_inj {n m : ℕ} (h : encodeNat n = encodeNat m) : n=m :=
  (nat_prefix (s:=[]) (t:=[]) (by simpa using h)).1

private theorem frames {a b s t : Word} (h : frame a ++ s = frame b ++ t) :
    a=b ∧ s=t := by
  simp only [frame,List.append_assoc] at h
  obtain ⟨hl,hs⟩ := nat_prefix h
  exact words _ _ _ _ hs hl

private theorem frame_inj {a b : Word} (h : frame a = frame b) : a=b :=
  (frames (s:=[]) (t:=[]) (by simpa using h)).1

private theorem pair_inj {a b c d : Word} (h : frame a ++ frame b = frame c ++ frame d) :
    a=c ∧ b=d := ⟨(frames h).1,frame_inj (frames h).2⟩

private def termTag {n : ℕ} : RealTerm n → ℕ
  | .zero => 0 | .one => 1 | .var _ => 2 | .add .. => 3 | .mul .. => 4

private def termData {n : ℕ} : RealTerm n → Word
  | .zero | .one => []
  | .var i => encodeNat i.val
  | .add a b | .mul a b => frame a.encode ++ frame b.encode

private theorem term_code {n : ℕ} (t : RealTerm n) :
    t.encode = encodeNat (termTag t) ++ termData t := by
  cases t <;> simp [RealTerm.encode,termTag,termData,List.append_assoc]

private theorem term_injective {n : ℕ} : Function.Injective (@RealTerm.encode n) := by
  intro a
  induction a with
  | zero | one =>
    intro b h;rw [term_code,term_code b] at h
    obtain ⟨ha,_⟩ := nat_prefix h
    cases b <;> simp_all [termTag]
  | var i =>
    intro b h;rw [term_code,term_code b] at h
    obtain ⟨ha,hb⟩ := nat_prefix h
    cases b <;> simp [termTag,termData] at ha hb ⊢
    exact Fin.ext (nat_inj hb)
  | add a b ia ib | mul a b ia ib =>
    intro t h;rw [term_code,term_code t] at h
    obtain ⟨ha,hb⟩ := nat_prefix h
    cases t <;> simp [termTag,termData] at ha hb ⊢
    exact ⟨ia (pair_inj hb).1,ib (pair_inj hb).2⟩

private def formTag {n : ℕ} : RealFormula n → ℕ
  | .equal .. => 0 | .less .. => 1 | .neg _ => 2 | .conj .. => 3 | .disj .. => 4

private def formData {n : ℕ} : RealFormula n → Word
  | .equal a b | .less a b => frame a.encode ++ frame b.encode
  | .neg a => frame a.encode
  | .conj a b | .disj a b => frame a.encode ++ frame b.encode

private theorem form_code {n : ℕ} (t : RealFormula n) :
    t.encode = encodeNat (formTag t) ++ formData t := by
  cases t <;> simp [RealFormula.encode,formTag,formData,List.append_assoc]

private theorem form_injective {n : ℕ} : Function.Injective (@RealFormula.encode n) := by
  intro a
  induction a with
  | equal a b | less a b =>
    intro t h;rw [form_code,form_code t] at h
    obtain ⟨ha,hb⟩ := nat_prefix h
    cases t <;> simp [formTag,formData] at ha hb ⊢
    exact ⟨term_injective (pair_inj hb).1,term_injective (pair_inj hb).2⟩
  | neg a ia =>
    intro t h;rw [form_code,form_code t] at h
    obtain ⟨ha,hb⟩ := nat_prefix h
    cases t <;> simp [formTag,formData] at ha hb ⊢
    exact ia (frame_inj hb)
  | conj a b ia ib | disj a b ia ib =>
    intro t h;rw [form_code,form_code t] at h
    obtain ⟨ha,hb⟩ := nat_prefix h
    cases t <;> simp [formTag,formData] at ha hb ⊢
    exact ⟨ia (pair_inj hb).1,ib (pair_inj hb).2⟩

private theorem code_injective : Function.Injective RealSentence.encode := by
  rintro ⟨n,a⟩ ⟨m,b⟩ h
  obtain ⟨rfl,hb⟩ := nat_prefix h
  congr 1
  exact form_injective (frame_inj hb)

private theorem empty_outside : [] ∉ ETRLanguage := by
  rintro ⟨s,h,_⟩
  simp [RealSentence.encode,encodeNat] at h

private theorem nash_mem (x : ThrInst) :
    (nashSentence x.1.game.toEFG x.1.omega x.1.thr).encode ∈ ETRLanguage ↔ ThresholdNash x := by
  let g := x.1.game.toEFG
  have hs := nash_sentence_correct g x.1.omega x.1.thr
  have hn := nash_system_correct g x.2.1.2.2.2.1 x.2.1.2.2.2.2 x.1.omega x.1.thr
  constructor
  · rintro ⟨s,he,ht⟩
    obtain rfl := code_injective he
    exact hn.mpr (hs.mp ht)
  · intro hx
    exact ⟨_,rfl,hs.mpr (hn.mp hx)⟩

theorem solution : QuasiStrictNE.Supplement.ERComplete (thrLang ThresholdNash) := by
  constructor
  · obtain ⟨f,hf,hgood,hbad⟩ := write_nash_sentence
    refine ⟨f,hf,?_⟩
    intro w
    constructor
    · rintro ⟨x,rfl,hx⟩
      rw [hgood];exact (nash_mem x).mpr hx
    · intro hfyes
      by_cases he : ∃ x : ThrInst, x.1.encBool=w
      · obtain ⟨x,rfl⟩ := he
        rw [hgood] at hfyes
        exact ⟨x,rfl,(nash_mem x).mp hfyes⟩
      · exact (empty_outside (hbad w he ▸ hfyes)).elim
  · exact CookPvsNP.polyReducible_trans three_player_welfare_hard three_player_threshold_embedding
