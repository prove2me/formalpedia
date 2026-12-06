-- Prove2me | Definitions.hex_6d.hex_6c.Def_SscBinaryNaturalOps
-- name    : SscBinaryNaturalOps
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:38.418415+00:00
-- url     : https://prove2.me/theorems/6d6cbabc-81b5-5dbf-92a4-2c67a9ce5794
-- title:
--   Arithmetic with normalized binary results
-- statement:
--   Constructs normalized binary numerals from unary parameters and composes exact natural-number operations.

import Definitions.hex_a1.hex_f2.Def_SscBinaryNat

namespace Ssc.D1.BinaryNat

open WordCode WordCode.WordFunction BinaryMagnitude

variable {n : ℕ} {a b : Store n→ℕ}

private theorem encodedDigits (v : ℕ) :
    (List.range v).flatMap (fun j=>[PlacementDigits.flag v j])=ChunkChoice.digits v v := by
  rw [show List.range v=(List.finRange v).map Fin.val by simp,List.flatMap_map]
  change (List.finRange v).flatMap (pure ∘ (fun i : Fin v=>PlacementDigits.flag v i.val))=_
  rw [List.flatMap_pure_eq_map]
  exact congrArg ((List.finRange v).map) (funext (fun i=> (Nat.testBit_eq_decide_div_mod_eq (x:=v) (i:=i.val)).symm))

noncomputable def fromNumber (sound : Sound) (A : Number a) : Realizes a := by
  let bit := PlacementArithmetic.bit (lift A) (size (argument (0:Fin (n+1))))
  apply (normalize sound (tabulate bit A)).convert
  intro s; apply congrArg write
  change bitsValue ((List.range (a s)).flatMap (fun j=>[PlacementDigits.flag (a s) (natWord j).length]))=_
  simp only [lengthNat,encodedDigits,ChunkChoice.decode _ _ Nat.lt_two_pow_self]

noncomputable def plus (sound : Sound) (A : Realizes a) (B : Realizes b) : Realizes (fun s=>a s+b s) :=
  (add sound A B).convert (fun s=>by simp)
noncomputable def minus (sound : Sound) (A : Realizes a) (B : Realizes b) : Realizes (fun s=>a s-b s) :=
  (sub sound A B).convert (fun s=>by simp)
noncomputable def times (sound : Sound) (A : Realizes a) (B : Realizes b) : Realizes (fun s=>a s*b s) :=
  (mul sound A B).convert (fun s=>by simp)
noncomputable def quotient (sound : Sound) (A : Realizes a) (B : Realizes b) : Realizes (fun s=>a s/b s) :=
  (div sound A B).convert (fun s=>by simp)
def leTest (sound : Sound) (A : Realizes a) (B : Realizes b) : Truth (fun s=>decide (a s≤b s)) :=
  (atMost sound A B).convert (fun s=>by simp)

end Ssc.D1.BinaryNat


