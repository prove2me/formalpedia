-- Prove2me | Definitions.hex_5f.hex_5d.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:49.412033+00:00
-- url     : https://prove2.me/theorems/5f5dfd96-e6a2-5769-bdee-b5a5442b1c9c
-- title:
--   Smooth model of an abelian variety over a ring
-- statement:
--   A smooth, separated, quasi-compact scheme over $\operatorname{Spec} R$ together with a map from the abelian variety making it the generic fibre by a pullback square.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:168

import Mathlib
import Definitions.hex_90.hex_b1.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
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


