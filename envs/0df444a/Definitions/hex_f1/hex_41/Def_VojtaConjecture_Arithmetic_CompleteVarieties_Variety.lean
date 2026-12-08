-- Prove2me | Definitions.hex_f1.hex_41.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:14.029478+00:00
-- url     : https://prove2.me/theorems/f1410c71-bd6c-5473-93a3-93f3e391c398
-- title:
--   Smooth proper variety over a field
-- statement:
--   A structure bundling an integral scheme proper and smooth of a given relative dimension over $\mathrm{Spec}\,k$, compatible with the base field action on its function field.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:99

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter

structure Variety (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
attribute [instance] _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.isIntegral _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.isProper _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.smooth _root_.VojtaConjecture.Arithmetic.CompleteVarieties.Variety.algebra


