-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.Alg.gen_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:11.105051+00:00
-- url     : https://prove2.me/submissions/54436a9a-d8c3-4b52-a73e-812ef987f84c

import Theorems.hex_aa.hex_fd.Thm_PolyTimeMBLG_Monotone_Alg_core_polytime
import Theorems.hex_7e.hex_f1.Thm_PolyTimeMBLG_Monotone_Alg_chooseOut_length
import Theorems.hex_d3.hex_6c.Thm_Turing_SubsequentialTransducer_tm2_polytime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

namespace PolyTimeMBLG.Monotone.Alg.GPAux

open Turing Turing.MultiTapeTM

/-- The stateless transducer: `some b ↦ [true, b]`, `none ↦ [false]`. -/
def tStep : Unit → Option Bool → Unit × List Bool
  | _, some b => ((), [true, b])
  | _, none => ((), [false])

def tRun : List (Option Bool) → List Bool :=
  Turing.SubsequentialTransducer.run tStep (fun _ => []) ()

theorem tRun_append (u v : List (Option Bool)) : tRun (u ++ v) = tRun u ++ tRun v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases a <;>
      simp [tRun, Turing.SubsequentialTransducer.run, tStep] at ih ⊢ <;> exact ih

theorem tRun_cons_none (v : List (Option Bool)) : tRun (none :: v) = false :: tRun v := rfl

theorem tRun_map_some (w : List Bool) : tRun (w.map some) = w.flatMap (fun b => [true, b]) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    show [true, b] ++ tRun (w.map some) = _
    rw [ih]; simp

theorem tRun_word (w : List Bool) : tRun (w.map some ++ [none]) = frame w := by
  rw [tRun_append, tRun_map_some]; rfl

theorem tRun_replicate (n : ℕ) :
    tRun (List.replicate n (some true)) = (List.replicate n true).flatMap (fun b => [true, b]) := by
  rw [← tRun_map_some]; simp

def decodeH (h : History) : ℕ × List (List Bool) := (h.1, h.2.1.map List.ofFn)

theorem tRun_encodeHistory (h : History) :
    tRun (encodeHistory h) = encPair encUnary (encList encBits) (decodeH h) := by
  obtain ⟨n, xs, hxs⟩ := h
  simp only [encodeHistory, decodeH, encPair_apply, encUnary_apply]
  rw [tRun_append, tRun_cons_none, tRun_replicate]
  have hfl : ∀ l : List (Fin n → Bool),
      tRun (l.flatMap (fun x => (List.ofFn x).map some ++ [none])) =
        encList encBits (l.map List.ofFn) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, tRun_append, tRun_word, ih]
      simp [encList_cons]
  rw [hfl]
  simp [frame, List.append_assoc]

/-- Precompose a TM2 poly-time certificate along an encoding-compatible map. -/
def reindex {α α' β : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (ea' : α' → List αΓ) (g : α' → α)
    (hg : ∀ a, ea (g a) = ea' a) : TM2ComputableInPolyTime ea' eb (f ∘ g) where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by
    have := h.outputsFun (g a)
    rw [hg a] at this
    exact this

/-- Change the function and output encoding along equal encoded outputs. -/
def recast {α β β' : Type} {αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : TM2ComputableInPolyTime ea eb f) (eb' : β' → List βΓ) (f' : α → β')
    (hf : ∀ a, eb (f a) = eb' (f' a)) : TM2ComputableInPolyTime ea eb' f' where
  tm := h.tm
  inputAlphabet := h.inputAlphabet
  outputAlphabet := h.outputAlphabet
  time := h.time
  outputsFun a := by
    have := h.outputsFun a
    rw [hf a] at this
    exact this

theorem core_length (h : History) : (core h.1 (h.2.1.map List.ofFn)).length = h.1 := by
  unfold core
  rw [List.length_map]
  exact chooseOut_length _ _

theorem outputBits_eq (h : History) :
    gen.outputBits h = core (decodeH h).1 (decodeH h).2 := by
  simp only [Generator.outputBits, decodeH]
  apply List.ext_getElem
  · simp [core_length]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    show (core h.1 (h.2.1.map List.ofFn)).getD i false = _
    rw [List.getD_eq_getElem _ _ h2]

end PolyTimeMBLG.Monotone.Alg.GPAux

open PolyTimeMBLG.Monotone PolyTimeMBLG.Monotone.Alg PolyTimeMBLG.Monotone.Alg.GPAux
  Turing Turing.MultiTapeTM

theorem solution : gen.IsPolyTime := by
  obtain ⟨hT⟩ := Turing.SubsequentialTransducer.tm2_polytime tStep (fun _ => []) ()
  have h1 : TM2ComputableInPolyTime encodeHistory (encPair encUnary (encList encBits)) decodeH :=
    recast (reindex hT encodeHistory encodeHistory (fun _ => rfl))
      (encPair encUnary (encList encBits)) decodeH (fun h => tRun_encodeHistory h)
  obtain ⟨h2⟩ := Turing.MultiTapeTM.computableInPolyTime_to_tm2 core_polytime
  obtain ⟨h3⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime h1 h2
  refine ⟨recast h3 id gen.outputBits (fun h => ?_)⟩
  simp only [Function.comp_apply, encBits_apply, id]
  exact (outputBits_eq h).symm
