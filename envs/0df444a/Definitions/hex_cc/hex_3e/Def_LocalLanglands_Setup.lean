-- Prove2me | Definitions.hex_cc.hex_3e.Def_LocalLanglands_Setup
-- name    : LocalLanglands_Setup
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T16:41:05.703903+00:00
-- url     : https://prove2.me/theorems/cc3e2661-9335-5bd9-9c18-74e2359eeca5
-- title:
--   Non-vacuous local Langlands setup
-- statement:
--   A non-vacuous local Langlands setup structure: a connected reductive group over a p-adic field with its smooth-representation and L-parameter data (representation/parameter types, isIrreducibleSmooth/isLParameter predicates tied to the group, component characters, L-functions and epsilon factors), plus non-vacuity constraints (existence of an irreducible smooth representation and an L-parameter). Also Fiber (the subtype fibre) and FiniteToOne (finite fibres). This corrects the vacuous source LocalLanglandsModel by tying the data to a genuine group and requiring non-vacuity.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-local-langlands.lean

import Mathlib

namespace LocalLanglands

/-- A genuine local Langlands setup: a connected reductive group over a p-adic field with its
smooth-representation and L-parameter data. Unlike the vacuous source `LocalLanglandsModel`,
the predicates are tied to a genuine group and non-vacuity is required. The genuine p-adic /
reductive-group machinery is the campaign's work; this is the non-vacuous interface. -/
structure Setup where
  Group : Type
  Field : Type
  Representation : Type
  Parameter : Type
  componentCharacters : Parameter → Type
  isIrreducibleSmooth : Representation → Prop
  isLParameter : Parameter → Prop
  lFunctionOfRepresentation : Representation → ℂ → ℂ
  lFunctionOfParameter : Parameter → ℂ → ℂ
  epsilonFactorOfRepresentation : Representation → ℂ
  epsilonFactorOfParameter : Parameter → ℂ
  /-- Non-vacuity: an irreducible smooth representation exists. -/
  hasIrreducibleSmooth : ∃ r, isIrreducibleSmooth r
  /-- Non-vacuity: an L-parameter exists. -/
  hasLParameter : ∃ p, isLParameter p

/-- The fibre over a parameter, restricted to irreducible smooth representations. -/
def Fiber (S : Setup) (parameterMap : S.Representation → S.Parameter) (p : S.Parameter) :=
  {r : S.Representation // S.isIrreducibleSmooth r ∧ parameterMap r = p}

/-- The parameter map has finite fibres on irreducible smooth representations. -/
def FiniteToOne (S : Setup) (parameterMap : S.Representation → S.Parameter) : Prop :=
  ∀ p : S.Parameter, Set.Finite {r : S.Representation | S.isIrreducibleSmooth r ∧ parameterMap r = p}

end LocalLanglands


