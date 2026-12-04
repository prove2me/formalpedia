-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.TensorDecomposition.nonempty_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:57.512658+00:00
-- url     : https://prove2.me/submissions/be31dcbf-3b39-48f4-b52d-fcf0f2e13773

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_45.hex_70.Thm_GroundTheory_Automorphic_RestrictedTensor_nonempty_equiv_of_restrictedTensorRep_equiv
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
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
theorem _root_.solution (D D' : TensorDecomposition K n ρ) (v : HeightOneSpectrum (𝓞 K)) :
    Nonempty ((D.π v).Equiv (D'.π v)) := by
  set e := finiteRestrictedEquiv K n
  have Ψ : (restrictedTensorRep D.π D.ξ D.mem_fixedVectors).Equiv
      (restrictedTensorRep D'.π D'.ξ D'.mem_fixedVectors) :=
    (equivCompOfRightInverse (ρ := restrictedTensorRep D.π D.ξ D.mem_fixedVectors)
      (f := e.toMulEquiv.toMonoidHom) (g := e.symm.toMulEquiv.toMonoidHom)
      (fun x => e.apply_symm_apply x)).trans
      ((equivComp (D.equiv.symm.trans D'.equiv) e.symm.toMulEquiv.toMonoidHom).trans
        (equivCompOfRightInverse (ρ := restrictedTensorRep D'.π D'.ξ D'.mem_fixedVectors)
          (f := e.toMulEquiv.toMonoidHom) (g := e.symm.toMulEquiv.toMonoidHom)
          (fun x => e.apply_symm_apply x)).symm)
  exact nonempty_equiv_of_restrictedTensorRep_equiv D.isIrreducible D'.isIrreducible
    D.mem_fixedVectors D'.mem_fixedVectors D.ne_zero D'.ne_zero Ψ v
end GroundTheory.Automorphic.AdelicGLn.TensorDecomposition
