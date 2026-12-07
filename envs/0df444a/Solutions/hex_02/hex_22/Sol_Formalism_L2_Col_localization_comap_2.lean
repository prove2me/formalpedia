-- Prove2me | solution 2 for Formalism.L2.Col.localization_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:41:37.937589+00:00
-- url     : https://prove2.me/submissions/7cadfb8c-57de-4128-a4b1-93d912ba345e

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] {V V' : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
theorem solution (p : Ideal (𝓞 K)) [p.IsPrime] (U : Submodule K V) (N : Submodule (𝓞 K) V) :
    localization₂ p (N.comap (U.subtype.restrictScalars (𝓞 K))) = (localization₂ p N).comap (U.subtype.restrictScalars (𝓞 K)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
