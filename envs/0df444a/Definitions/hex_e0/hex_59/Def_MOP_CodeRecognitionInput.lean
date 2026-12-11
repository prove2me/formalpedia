-- Prove2me | Definitions.hex_e0.hex_59.Def_MOP_CodeRecognitionInput
-- name    : MOP_CodeRecognitionInput
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:17:21.161038+00:00
-- url     : https://prove2.me/theorems/e05999e7-f015-533d-bc6e-f6c910b2287a

import Definitions.hex_4f.hex_34.Def_MOP_ConvexCodes
import Mathlib.Computability.RE
import Mathlib.Data.Nat.Bitwise

noncomputable section

namespace MindUploadOpen.CodeRecognition

def inputCode (p : ℕ × ℕ) : MindUploadOpen.ConvexCodes.Code p.1 :=
  {s | p.2.testBit (s.sum (fun i => 2 ^ i.val)) = true}

def OpenConvexRecognition (p : ℕ × ℕ) : Prop :=
  (∅ : Finset (Fin p.1)) ∈ inputCode p ∧
    MindUploadOpen.ConvexCodes.OpenConvex p.1 (inputCode p)

def PlanarRecognition (p : ℕ × ℕ) : Prop :=
  (∅ : Finset (Fin p.1)) ∈ inputCode p ∧
    MindUploadOpen.ConvexCodes.OpenConvexIn p.1 2 (inputCode p)

def PolytopeRecognition (p : ℕ × ℕ) : Prop :=
  (∅ : Finset (Fin p.1)) ∈ inputCode p ∧
    MindUploadOpen.ConvexCodes.OpenPolytope p.1 (inputCode p)

end MindUploadOpen.CodeRecognition


