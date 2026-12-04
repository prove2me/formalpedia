-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.TensorDecomposition.eventually_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:27.169652+00:00
-- url     : https://prove2.me/submissions/aded8ac8-4260-4a5b-895f-fc56e3cfcd90

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
attribute [instance] TensorDecomposition.instAddCommGroup TensorDecomposition.instModule
open GroundTheory.Automorphic.AdelicGLn.TensorDecomposition
variable {ρ : Representation ℂ (FiniteAdelicGL K n) V}
namespace GroundTheory.Automorphic.AdelicGLn.TensorDecomposition
theorem _root_.solution (D : TensorDecomposition K n ρ) :
    ∀ᶠ v in cofinite, fixedVectors (D.π v) (GLnLocal.integralGL (v.adicCompletion K) n) ≠ ⊥ := by
  filter_upwards [D.mem_fixedVectors, D.ne_zero] with v h1 h2 h
  rw [h, Submodule.mem_bot] at h1
  exact h2 h1
end GroundTheory.Automorphic.AdelicGLn.TensorDecomposition
