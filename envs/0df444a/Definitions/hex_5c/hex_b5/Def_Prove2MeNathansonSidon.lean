-- Prove2me | Definitions.hex_5c.hex_b5.Def_Prove2MeNathansonSidon
-- name    : Prove2MeNathansonSidon
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:09.953752+00:00
-- url     : https://prove2.me/theorems/5cb55b0c-febf-513d-a747-fad06d7ff758
-- title:
--   Nathanson’s unrestricted linear-form Sidon systems — definitions
-- statement:
--   Each coordinate set lies in the inclusive interval from 1 to N and has cardinality q. The integer linear form must be injective over the product of its coordinate sets. The maximum is over all feasible common cardinalities.
-- source:
--   Melvyn Nathanson, The Bose–Chowla argument for Sidon sets, §6(i)–(iii), https://arxiv.org/html/2104.12711v3#S6

import Mathlib

namespace Prove2MeNathansonSidon

def IsSystem {h : ℕ} (c : Fin h → ℤ) (N q : ℕ) (A : Fin h → Finset ℕ) : Prop :=
  (∀ i, A i ⊆ Finset.Icc 1 N ∧ (A i).card = q) ∧
  Set.InjOn (fun x : Fin h → ℕ => ∑ i, c i*(x i : ℤ))
    {x | ∀ i, x i ∈ A i}

noncomputable def maxSize {h : ℕ} (c : Fin h → ℤ) (N : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ A, IsSystem c N q A}

end Prove2MeNathansonSidon


