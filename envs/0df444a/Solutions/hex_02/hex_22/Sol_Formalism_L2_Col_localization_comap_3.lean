-- Prove2me | solution 3 for Formalism.L2.Col.localization_comap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:27:31.818485+00:00
-- url     : https://prove2.me/submissions/1b6408c5-9ca9-4c8a-a882-d51d9022295d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold N.comap; try unfold U.subtype.restrictScalars; try unfold comap; first | rfl | ring | abel | norm_num | simp_all | grind)
