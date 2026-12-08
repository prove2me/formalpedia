-- Prove2me | Definitions.hex_49.hex_31.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_DegreeIsStable
-- name    : HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_DegreeIsStable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:30.496875+00:00
-- url     : https://prove2.me/theorems/493191e1-6d9e-55a4-825f-b80acf236e02
-- title:
--   Degree stability under extension
-- statement:
--   A statement about abelian varieties and regular top forms over number fields, comparing degrees of multipliers on smooth models with semiabelian reduction or Neron models after a compatible field extension.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:284

import Mathlib
import Definitions.hex_26.hex_b4.Def_HeightConjecture_Arithmetic_AbelianHeights_Dual_ForAllVarieties
import Definitions.hex_61.hex_34.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_IsNeron
import Definitions.hex_77.hex_4b.Def_HeightConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel_multipliers
import Definitions.hex_9b.hex_3a.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_HasSemiabelianReduction
import Definitions.hex_87.hex_ad.Def_HeightConjecture_Arithmetic_AbelianHeights_Semiabelian_stableHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Arithmetic.AbelianHeights.Dual Module
variable {k : Type} [Field k]
variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety K) (m : TopFormModel K A.functionField A.dim) (b : K →+* L) (A' : AbelianVariety L)
  [Algebra A.functionField A'.functionField], m.Regular →
  Common.Arithmetic.AbelianHeights.IsCompositum b (algebraMap K _) (algebraMap L _) (algebraMap A.functionField A'.functionField) →
    ∀ 𝒢 𝒩 : SmoothModel A' (𝓞 L), HasSemiabelianReduction 𝒢 → 𝒩.IsNeron ∨ 𝒩 = 𝒢 →
      ∀ H, DegreeBelow m (𝒩.multipliers (m.formIn L A'.functionField)) H ↔ stableHeight m ≤ H


