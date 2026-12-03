-- Prove2me | solution 1 for HKOT23.BHH.ambientWindowGround_boundary
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:30.407815+00:00
-- url     : https://prove2.me/submissions/96f291a5-dce2-4f7d-8581-805a8002c210

import Definitions.hex_b0.hex_9d.Def_HKOT23Verified_HKOT23AmbientChainWindows
import Definitions.hex_dc.hex_cb.Def_HKOT23Verified_HKOT23AmbientGroundSpaces
import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false

namespace HKOT23.BHH

variable {J E : Type*} [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]



theorem mem_edgeGroundSpace (P : J → E →L[ℂ] E) (s : Finset J) (x : E) :
    x ∈ edgeGroundSpace P s ↔ ∀ j ∈ s,P j x=x := by
  simp only [edgeGroundSpace,Submodule.mem_iInf,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,sub_eq_zero]

theorem edgeGroundSpace_antitone (P : J → E →L[ℂ] E)
    {s t : Finset J} (hst : s ⊆ t) : edgeGroundSpace P t ≤ edgeGroundSpace P s := by
  intro x hx
  rw [mem_edgeGroundSpace] at hx ⊢
  exact fun j hj => hx j (hst hj)



theorem edgeGroundProjection_isStarProjection (P : J → E →L[ℂ] E) (s : Finset J) :
    IsStarProjection (edgeGroundProjection P s) := isStarProjection_starProjection





theorem edgeGroundProjection_nested (P : J → E →L[ℂ] E)
    {s t : Finset J} (hst : s ⊆ t) :
    edgeGroundProjection P s*edgeGroundProjection P t=edgeGroundProjection P t ∧
      edgeGroundProjection P t*edgeGroundProjection P s=edgeGroundProjection P t := by
  have hr : edgeGroundProjection P t*edgeGroundProjection P s=edgeGroundProjection P t :=
    Submodule.starProjection_comp_starProjection_of_le (edgeGroundSpace_antitone P hst)
  refine ⟨?_,hr⟩
  have hs := congrArg star hr
  simpa only [star_mul,(edgeGroundProjection_isStarProjection P s).isSelfAdjoint.star_eq,
    (edgeGroundProjection_isStarProjection P t).isSelfAdjoint.star_eq] using hs







end HKOT23.BHH

end
section
set_option autoImplicit false

namespace HKOT23.BHH



theorem prefixEdgeSet_mono (N : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    prefixEdgeSet N n ⊆ prefixEdgeSet N m := by
  intro j hj
  simp only [prefixEdgeSet,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  omega









variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]







theorem ambientPrefixGround_nested (P : Fin N → E →L[ℂ] E) (i j : ℕ) (hij : i ≤ j) :
    ambientPrefixGround P i*ambientPrefixGround P j=ambientPrefixGround P j ∧
      ambientPrefixGround P j*ambientPrefixGround P i=ambientPrefixGround P j :=
  edgeGroundProjection_nested P (prefixEdgeSet_mono N hij)





end HKOT23.BHH

end
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem solution (P : Fin N → E →L[ℂ] E) (ell : ℕ)
    (i : Fin N) (hi : i.val < 2*ell) :
    HKOT23.BHH.ambientWindowGround P ell i*HKOT23.BHH.groundSpaceDifference (HKOT23.BHH.ambientPrefixGround P) i=0 := by
  have hQ : HKOT23.BHH.ambientWindowGround P ell i=HKOT23.BHH.ambientPrefixGround P (i.val+1) := by
    simp [HKOT23.BHH.ambientWindowGround,HKOT23.BHH.martingaleEdgeSet,hi,HKOT23.BHH.ambientPrefixGround]
  rw [hQ,HKOT23.BHH.groundSpaceDifference,mul_sub,
    (HKOT23.BHH.ambientPrefixGround_nested P i.val (i.val+1) (by omega)).2,
    (HKOT23.BHH.ambientPrefixGround_nested P (i.val+1) (i.val+1) le_rfl).1,sub_self]
