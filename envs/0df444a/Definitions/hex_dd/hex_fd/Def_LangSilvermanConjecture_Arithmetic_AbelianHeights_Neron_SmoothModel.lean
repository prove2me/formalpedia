-- Prove2me | Definitions.hex_dd.hex_fd.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:49.717482+00:00
-- url     : https://prove2.me/theorems/ddfdebec-9038-5877-bd26-9811dc8be0cf
-- title:
--   Smooth model of an abelian variety over a ring
-- statement:
--   A smooth, separated, quasi-compact scheme over $\operatorname{Spec} R$ together with a map from the abelian variety making it the generic fibre by a pullback square.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:221

import Mathlib
import Definitions.hex_90.hex_e5.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Neron
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors
variable {L : Type} [Field L]

structure SmoothModel (A : AbelianVariety L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasiCompact : QuasiCompact hom
  generic : A.toOver.left ⟶ left
  isPullback : IsPullback generic A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))


