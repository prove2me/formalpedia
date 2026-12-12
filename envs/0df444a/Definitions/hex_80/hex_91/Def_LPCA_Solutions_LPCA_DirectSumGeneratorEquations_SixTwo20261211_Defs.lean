-- Prove2me | Definitions.hex_80.hex_91.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:48:29.359551+00:00
-- url     : https://prove2.me/theorems/8091fe52-30bf-57e8-b809-0e3036761267
-- title:
--   Direct Sum Generator Equations — Theorem 2.5 development
-- statement:
--   Selected constructions and results for direct sum generator equations, part of the development underlying the vertex-prime structure theorem (Theorem 2.5). The formal declarations retain their exact objects, hypotheses and structure maps.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_DirectSumGeneratorEquations.lean, selected declarations in lines 48–72; source SHA-256 6c0da9eccc0168e7fd2db191aefc0689378cbb6649b28bed8b51e68892aa5b39; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.DirectSum.Module
import Definitions.hex_ff.hex_3f.Def_LPCA_Solutions_LPCA_DirectSumGeneratorEquations_SixOne20261024_Defs
import Definitions.hex_ac.hex_18.Def_LPCA_Solutions_LPCA_DirectSumRestriction_SixOne20261024_Defs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA

universe u v w

variable (R : Type u) [Ring R]







@[simp] theorem directSumOptionEquiv_lof_none
    {I : Type v} [DecidableEq I] (A : Option I → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (x : A none) :
    DirectSum.lequivProdDirectSum R (α := A) (DirectSum.lof R (Option I) A none x) =
      (x, 0) := by
  change ((DFinsupp.single (β := A) none x) none,
    DFinsupp.comapDomain some (Option.some_injective I)
      (DFinsupp.single (β := A) none x)) = (x, 0)
  apply Prod.ext
  · simp
  · apply DFinsupp.ext
    intro i
    simp [DFinsupp.comapDomain_apply]

@[simp] theorem directSumOptionEquiv_lof_some
    {I : Type v} [DecidableEq I] (A : Option I → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (i : I) (x : A (some i)) :
    DirectSum.lequivProdDirectSum R (α := A) (DirectSum.lof R (Option I) A (some i) x) =
      (0, DirectSum.lof R I (fun j => A (some j)) i x) := by
  change ((DFinsupp.single (β := A) (some i) x) none,
    DFinsupp.comapDomain some (Option.some_injective I)
      (DFinsupp.single (β := A) (some i) x)) = (0, DFinsupp.single i x)
  apply Prod.ext
  · simp
  · exact DFinsupp.comapDomain_single some (Option.some_injective I) i x

end LPCA


