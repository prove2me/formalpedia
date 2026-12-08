-- Prove2me | solution 3 for Formalism.DivisionValues.sum_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:28.921658+00:00
-- url     : https://prove2.me/submissions/944f891e-7693-43e9-8a44-578768a92085

import Mathlib
import Definitions.hex_2a.hex_4a.Def_Formalism_QuotientMetricDivisors_Complement2Normaliser
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
noncomputable section
open Formalism Formalism.DivisionValues
open PlaceSumConjugation
theorem solution {Pl : Type} [Fintype Pl] (TT : Finset Pl) [DecidablePred (· ∈ TT)] (f : Pl → ℝ) :
    ∑ t ∈ TT, f t = ∑ ρ, if ρ ∈ TT then f ρ else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
