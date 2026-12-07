-- Prove2me | solution 1 for GlobalTheory.Cartier.CommonEqn.exists_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:40:50.292357+00:00
-- url     : https://prove2.me/submissions/82b54520-24d3-477b-a69f-dd200303977b

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommon
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CommonEqn
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.Cartier.CommonEqn
theorem _root_.solution [IsAffine X] (t : Γ(X, ⊤)) (ht : genericPoint X ∈ X.basicOpen t)
    {f : X.functionField} (h : ∀ x ∈ X.basicOpen t, RegAt x f) :
    ∃ (n : ℕ) (a : Γ(X, ⊤)), fnOf ⊤ trivial t ^ n * f = fnOf ⊤ trivial a := by
  obtain ⟨b, rfl⟩ := exists_fnOf_eq ht h
  have := (isAffineOpen_top X).isLocalization_basicOpen t
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj t b
  refine ⟨n, a, ?_⟩
  have e' := congrArg (fnOf _ ht) e
  rw [map_mul, map_pow] at e'
  have k (c : Γ(X, ⊤)) : fnOf _ ht (algebraMap Γ(X, ⊤) Γ(X, X.basicOpen t) c) =
      fnOf ⊤ trivial c := fnOf_resG le_top ht c
  rw [k, k] at e'
  rw [← e', mul_comm]
end GlobalTheory.Cartier.CommonEqn
