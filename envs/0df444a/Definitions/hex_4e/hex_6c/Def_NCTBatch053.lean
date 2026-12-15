-- Prove2me | Definitions.hex_4e.hex_6c.Def_NCTBatch053
-- name    : NCTBatch053
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:11:04.653875+00:00
-- url     : https://prove2.me/theorems/4e6c942a-5bb3-518c-8546-df7f996e5e55
-- title:
--   Encoding finite alphabets in the cost model
-- statement:
--   The finite encodings specify how a bounded alphabet is represented by program data. They let later routines operate on the indices of questions and answers with explicit size bounds.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Cost/FiniteEncoding.lean

import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.Cost.FiniteEncoding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Encodings for bounded and optional control labels -/

namespace MIPRE.Cost

/-- Finite numeric labels retain the ambient binary natural encoding. -/
instance {n : ℕ} : SizedEncoding (Fin n) where
  encode i := encode i.val
  decode d := (decode d : Option ℕ).bind fun i => if h : i < n then some ⟨i,h⟩ else none
  decode_encode i := by simp [SizedEncoding.decode_encode, i.isLt]

/-- An empty tree represents absence; a tagged pair represents presence. -/
instance {α : Type*} [SizedEncoding α] : SizedEncoding (Option α) where
  encode
    | none => .nil
    | some a => .cons .nil (encode a)
  decode
    | .nil => some none
    | .cons .nil d => (decode d : Option α).map some
    | _ => none
  decode_encode a := by cases a <;> simp [SizedEncoding.decode_encode]

end MIPRE.Cost

end


