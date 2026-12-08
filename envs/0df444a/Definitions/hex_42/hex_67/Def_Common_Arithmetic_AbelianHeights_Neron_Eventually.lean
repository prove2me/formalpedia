-- Prove2me | Definitions.hex_42.hex_67.Def_Common_Arithmetic_AbelianHeights_Neron_Eventually
-- name    : Common_Arithmetic_AbelianHeights_Neron_Eventually
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:37.70851+00:00
-- url     : https://prove2.me/theorems/4267919a-d07c-5c72-bbd5-23926b6a3076
-- title:
--   Property holding eventually after extension
-- statement:
--   A predicate saying that a property of field extensions holds for all compositum extensions of some number field extension of the base field.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:201 (identical copy shared by HeightConjecture.lean, LangSilvermanConjecture.lean)

import Mathlib
import Definitions.hex_ce.hex_b0.Def_Common_Arithmetic_AbelianHeights_IsCompositum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
variable {L : Type} [Field L]
variable [NumberField L]

def Eventually (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    IsCompositum (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'


