-- Prove2me | Definitions.hex_ef.hex_bb.Def_Prove2MeByrneTaitNonnormalSidon
-- name    : Prove2MeByrneTaitNonnormalSidon
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:07:27.599798+00:00
-- url     : https://prove2.me/theorems/efbb3edf-f8ef-5fd3-a077-25c136842b60
-- title:
--   Explicit ordered-product density gaps for nonnormal abelian subgroups — definitions
-- statement:
--   The product is taken in index order in the actual finite group. Words can repeat letters. The abelian group condition applies only to the given subgroup, with no normality requirement.
-- source:
--   Byrne and Tait, concluding Question (2) in arXiv v1 and Question (1) in the journal, https://arxiv.org/abs/2509.07750

import Mathlib

namespace Prove2MeByrneTaitNonnormalSidon

def wordProduct {Γ : Type*} [Group Γ] (A : Finset Γ) (k : ℕ)
    (w : Fin k → {a : Γ // a ∈ A}) : Γ :=
  (List.ofFn (fun i => (w i).val)).prod

def Sidon {Γ : Type*} [Group Γ] (A : Finset Γ) (k : ℕ) : Prop :=
  Function.Injective (wordProduct A k)

end Prove2MeByrneTaitNonnormalSidon


