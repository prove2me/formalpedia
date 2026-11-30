-- Prove2me | Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
-- name    : N4Code_Nbig
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:57:54.050914+00:00
-- url     : https://prove2.me/theorems/f1ccf805-d5d5-5dc2-800d-9faba30e4698
-- title:
--   Nbig
-- statement:
--   Definitions and structural lemmas for Nbig, from Shenghao Yang, Yanyan Dong (shhyang/n4code_lean; see pinned Apache-2.0 LICENSE)'s pinned N4Code: optimal finite-length block codes of size four for binary symmetric channels development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Nbig.lean

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
namespace N4Code
set_option maxRecDepth 1000000
def pairwiseMin {n : ℕ} (C : Code n) : ℕ :=
  min (hammingDist (row C ⟨0, by decide⟩) (row C ⟨1, by decide⟩))
    (min (hammingDist (row C ⟨0, by decide⟩) (row C ⟨2, by decide⟩))
      (min (hammingDist (row C ⟨0, by decide⟩) (row C ⟨3, by decide⟩))
        (min (hammingDist (row C ⟨1, by decide⟩) (row C ⟨2, by decide⟩))
          (min (hammingDist (row C ⟨1, by decide⟩) (row C ⟨3, by decide⟩))
            (hammingDist (row C ⟨2, by decide⟩) (row C ⟨3, by decide⟩))))))
def pairwiseMax {n : ℕ} (C : Code n) : ℕ :=
  max (hammingDist (row C ⟨0, by decide⟩) (row C ⟨1, by decide⟩))
    (max (hammingDist (row C ⟨0, by decide⟩) (row C ⟨2, by decide⟩))
      (max (hammingDist (row C ⟨0, by decide⟩) (row C ⟨3, by decide⟩))
        (max (hammingDist (row C ⟨1, by decide⟩) (row C ⟨2, by decide⟩))
          (max (hammingDist (row C ⟨1, by decide⟩) (row C ⟨3, by decide⟩))
            (hammingDist (row C ⟨2, by decide⟩) (row C ⟨3, by decide⟩))))))
def weight04Count {n : ℕ} (C : Code n) : ℕ :=
  (Finset.univ.filter fun t : Fin n => colWeight (C t) = 0 ∨ colWeight (C t) = 4).card
end N4Code


