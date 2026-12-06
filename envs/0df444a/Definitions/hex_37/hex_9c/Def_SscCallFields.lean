-- Prove2me | Definitions.hex_37.hex_9c.Def_SscCallFields
-- name    : SscCallFields
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:09.963075+00:00
-- url     : https://prove2.me/theorems/379cb39a-a2c6-580e-9fa3-2fa2f48f7619
-- title:
--   Register setup for disjoint operands
-- statement:
--   The operand setup copies a fixed collection of polynomial word expressions while preserving the caller's source registers.

import Definitions.hex_6e.hex_70.Def_SscWordInputs

namespace Ssc.WordCode.CallFields

open WordFunction WordProcedure

variable {n m v w : ℕ} {f : Fin m → Store n → List Bool} (R : ∀i,Routine (f i))
    (fits : ∀i,(R i).width≤w) (dest : Fin m ↪ Fin v) (src : Fin n → Fin v)

def write (i : Fin m) : WordProcedure.Command v w := call ((R i).op.place (Fin.castLEEmb (fits i))) (dest i) src

def many (is : List (Fin m)) := WordProcedure.sequence (is.map (write R fits dest src))

theorem effect (i : Fin m) (s : Store v) : (write R fits dest src i).eval s=Function.update s (dest i) (f i (s ∘ src)) := by
  simp only [write,call_eval,Operation.place,(R i).runs]

theorem outside (is : List (Fin m)) (s : Store v) (j : Fin v) (free : ∀i,j≠dest i) :
    (many R fits dest src is).eval s j=s j := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    change (many R fits dest src is).eval ((write R fits dest src i).eval s) j=_
    rw [ih,effect,Function.update_of_ne (free i)]

theorem fields (apart : ∀i j,src j≠dest i) (is : List (Fin m)) (s : Store v) (j : Fin m) :
    (many R fits dest src is).eval s (dest j)=if j∈is then f j (s ∘ src) else s (dest j) := by
  induction is generalizing s with
  | nil => simp [many]
  | cons i is ih =>
    let t := Function.update s (dest i) (f i (s ∘ src))
    have unchanged : t ∘ src=s ∘ src := funext (fun j=>Function.update_of_ne (apart i j) ..)
    change (many R fits dest src is).eval ((write R fits dest src i).eval s) (dest j)=_
    rw [effect]; change (many R fits dest src is).eval t (dest j)=_
    rw [ih,unchanged]
    by_cases later : j∈is
    · simp [later]
    · by_cases eq : j=i
      · subst j; simp [later,t]
      · simp [later,eq,t,Function.update_of_ne (dest.injective.ne eq)]

end Ssc.WordCode.CallFields


