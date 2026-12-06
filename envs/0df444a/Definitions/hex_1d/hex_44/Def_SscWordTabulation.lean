-- Prove2me | Definitions.hex_1d.hex_44.Def_SscWordTabulation
-- name    : SscWordTabulation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:54.15432+00:00
-- url     : https://prove2.me/theorems/1d4450f2-a1c1-5c23-adf1-7bda5ceefa36
-- title:
--   Untruncated polynomial word comprehensions
-- statement:
--   Extracts a uniform output-size bound from each polynomial routine, then compiles complete finite maps and sums on the tape.

import Definitions.hex_26.hex_2a.Def_SscWordBounded

namespace Ssc.WordCode.WordFunction

open WordProcedure Resources WordRecords

theorem outputBound {n} {f : Store n→List Bool} (F : Routine f) :
    ∃ D : ℕ,∀ (b : ℕ) (s : Store n),2≤b → Fits s b → (f s).length≤b^D := by
  classical
  obtain ⟨bound,poly⟩ := F.op.polynomial
  obtain ⟨D,limits⟩ := bound.power
  refine ⟨D,?_⟩
  intro b s hb fit
  let t : Store F.width := fun j=>if h : ∃i,F.op.input i=j then s h.choose else []
  have saved : t ∘ F.op.input=s := by
    funext i
    have hit : ∃j,F.op.input j=F.op.input i := ⟨i,rfl⟩
    dsimp only [t,Function.comp_apply]
    rw [dif_pos hit,F.op.input.injective hit.choose_spec]
  have ready : Fits t b := by
    intro j
    unfold t
    split
    · apply fit
    · exact Nat.zero_le _
  have run : F.op.body.proc.result t F.op.output=f s := by rw [F.op.correct,saved,F.runs]
  rw [←run]
  exact ((poly b t hb ready).2 F.op.output).trans (limits b hb)

def fixedPower {n} {f : Store n→ℕ} (F : Number f) : (d : ℕ)→Number (fun s=>f s^d)
  | 0 => (constant 1).convert (fun s=>by simp)
  | d+1 => (times (fixedPower F d) F).convert (fun s=>congrArg natWord (pow_succ (f s) d).symm)

theorem pieceBound (ls : List (List Bool)) (word : List Bool) (inside : word∈ls) :
    word.length≤(stream ls []).length := by
  induction ls with
  | nil => simp at inside
  | cons a ls ih =>
    change word.length≤(framed a (stream ls [])).length
    have w : (framed a (stream ls [])).length=2*a.length+1+(stream ls []).length := by
      simp [framed]; omega
    rw [w]
    rcases List.mem_cons.mp inside with eq|later
    · rw [eq]; omega
    · have := ih later; omega

/-- A polynomial bound for each output is fixed when the loop is compiled. This lets the
compiled comprehension emit every word in full. The exponent is independent of the input. -/
noncomputable def tabulate {n} {f : Store (n+1)→List Bool} {d : Store n→ℕ} (F : Routine f) (D : Number d) :
    Routine (fun s=>(List.range (d s)).flatMap (fun i=>f (Fin.cons (natWord i) s))) := by
  classical
  let exponent := (outputBound F).choose
  let B := plus (constant 2) (plus D (size (packStore n)))
  let room := fixedPower B exponent
  apply (mapWithin F room D).convert
  intro s
  let b := 2+(d s+(packed s).length)
  have fits (i : ℕ) (hi : i∈List.range (d s)) : Fits (Fin.cons (natWord i) s) b := by
    intro j
    refine Fin.cases ?_ (fun k=>?_) j
    · change (natWord i).length≤b
      have sm := List.mem_range.mp hi
      rw [lengthNat]; dsimp [b]; omega
    · change (s k).length≤b
      have len := pieceBound (List.ofFn s) (s k) (List.mem_ofFn.mpr ⟨k,rfl⟩)
      change (s k).length≤(packed s).length at len
      dsimp [b]; omega
  apply List.flatMap_congr
  intro i hi
  exact List.take_of_length_le ((outputBound F).choose_spec b _ (by dsimp [b]; omega) (fits i hi))

noncomputable def sumWords {n} {f : Store (n+1)→ℕ} {d : Store n→ℕ} (F : Number f) (D : Number d) :
    Number (fun s=>(Finset.range (d s)).sum (fun i=>f (Fin.cons (natWord i) s))) :=
  (size (tabulate F D)).convert (fun s=>by
    apply congrArg natWord
    change ((List.range (d s)).flatMap (fun i=>natWord (f (Fin.cons (natWord i) s)))).length=_
    rw [concatLength]; simp)

end Ssc.WordCode.WordFunction


