-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.isAdmissible_cuspSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:17:38.706607+00:00
-- url     : https://prove2.me/submissions/6ec2888a-36ce-4783-bfca-166730feafb4

import Mathlib
import Definitions.hex_b1.hex_c6.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_FiltrationCocycleLiftCriterion
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Theorems.hex_fa.hex_02.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_map_subtype_le
import Theorems.hex_78.hex_b6.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archCartanBasis
import Theorems.hex_7f.hex_f3.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_openSubgroup_rightInvariant
import Theorems.hex_18.hex_fe.Thm_GroundTheory_Automorphic_AutomorphicForm_expG_mem_archCompact_of_skew
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_5c.hex_03.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archSkew
import Theorems.hex_0e.hex_2c.Thm_GroundTheory_Automorphic_CompactRep_kProj_comm
import Theorems.hex_08.hex_d2.Thm_GroundTheory_Automorphic_CompactRep_kProj_mem_component
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_62.hex_66.Thm_GroundTheory_Automorphic_UnitaryAdmissible_Ad_centralZ
import Theorems.hex_38.hex_74.Thm_GroundTheory_Automorphic_UnitaryAdmissible_aeval_laplacian_eq_zero
import Theorems.hex_82.hex_c9.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_aeval_eq_zero_of_mem_isotypic
import Theorems.hex_6d.hex_41.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_casimir_eq_smul
import Theorems.hex_3c.hex_56.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_lieActionCusp_eq_smul
import Theorems.hex_aa.hex_64.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_eigen
import Theorems.hex_8e.hex_a2.Thm_GroundTheory_Automorphic_UnitaryAdmissible_lapZ_mem
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Automorphic_UnitaryAdmissible_lie_centralZ
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set GKTensor CompactRep
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (U : Submodule ℂ (cuspForms K n))
    (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
    (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
    (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible) :
    (cuspSubmodule K n U hρ hσ hτ).IsAdmissible := by
  set Mx := cuspSubmodule K n U hρ hσ hτ with hMx

  refine ⟨fun v => ?_, fun H hHc hHo c hc => ?_⟩
  · obtain ⟨W, -, hW⟩ := AutomorphicForm.exists_openSubgroup_rightInvariant
      (v : cuspForms K n).2.1.isSmooth (v : cuspForms K n).2.1.isKFinite
    refine Subgroup.isOpen_mono (H₁ := W.toSubgroup) (fun u hu => ?_) W.isOpen
    show Mx.τ u v = v
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact hW g u hu

  obtain ⟨d, b, ε, hε, horth, hskew⟩ := exists_archCartanBasis (K := K) (n := n)
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with e | e <;> rw [e] <;> norm_num
  have hK : ∀ i, ε i = -1 → ∀ t : ℝ,
      (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (b i)) ∈ archCompact K n := by
    intro i hi t
    refine expG_mem_archCompact_of_skew _ ?_
    have h := hskew i hi
    rw [mem_archSkew] at h
    show Matrix.conjTranspose (t • mat (b i : ArchMatrix K n)) = -(t • mat (b i : ArchMatrix K n))
    rw [Matrix.conjTranspose_smul, star_trivial, h, smul_neg]

  obtain ⟨ω, hω⟩ := exists_casimir_eq_smul U hρ hσ hτ hirr b ε hε2 horth
  obtain ⟨lam, hlam⟩ := exists_lieActionCusp_eq_smul U hρ hσ hτ hirr (centralZ K n) lie_centralZ
    Ad_centralZ

  obtain ⟨q, hqm, hqd, hq⟩ :=
    exists_aeval_eq_zero_of_mem_isotypic Mx.gk (lapZ b ε) (lapZ_mem b ε hε hK) hc
  set P := q.comp (Polynomial.X - Polynomial.C ω) with hP
  have hPm : P.Monic :=
    hqm.comp (Polynomial.monic_X_sub_C ω) (by rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero)
  have hPd : 0 < P.natDegree := by
    rw [hP, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
    exact hqd

  set U₀ : Subgroup (AdelicGLn.integralFiniteGL K n) :=
    H.comap (AdelicGLn.integralFiniteGL K n).subtype with hU₀
  have hU₀o : IsOpen (U₀ : Set (AdelicGLn.integralFiniteGL K n)) :=
    hHo.preimage continuous_subtype_val

  set S : Submodule ℂ (cuspForms K n) :=
    LinearMap.ker (Polynomial.aeval (uActionCusp K n (laplacianU K n b)) P) ⊓
      LinearMap.ker (lieActionCusp K n (centralZ K n) - lam • 1) ⊓
        ⨅ u ∈ U₀, LinearMap.ker (finRepCusp K n (u : AdelicGLn.FiniteAdelicGL K n) - 1) with hS
  have hSfin : FiniteDimensional ℂ S := by
    refine finiteDimensional_of_eigen b P hPm hPd lam U₀ hU₀o S fun φ hφ => ?_
    rw [hS, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_iInf] at hφ
    obtain ⟨⟨h1, h2⟩, h3⟩ := hφ
    refine ⟨h1, ?_, fun u hu => ?_⟩
    · have := LinearMap.mem_ker.1 h2
      rwa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    · have := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (h3 u) hu)
      rwa [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this

  refine finiteDimensional_of_map_subtype_le _ (S := S) ?_
  rintro _ ⟨v, ⟨w, rfl⟩, rfl⟩
  have hvc : (kProj Mx.gk.isKFinite hc (w : U) : Mx.gk.σ.asModule) ∈ c :=
    kProj_mem_component Mx.gk.isKFinite hc _
  rw [hS, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, ?_⟩, fun u => (Submodule.mem_iInf _).2 fun hu => ?_⟩
  · exact aeval_laplacian_eq_zero U hρ hσ hτ b ε hε ω hω q (hq _ hvc)
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero]
    exact hlam _ (kProj Mx.gk.isKFinite hc (w : U)).2
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    have hcomm : ∀ k, Mx.τ (u : AdelicGLn.FiniteAdelicGL K n) * Mx.gk.σ k =
        Mx.gk.σ k * Mx.τ (u : AdelicGLn.FiniteAdelicGL K n) := fun k => (Mx.comm_σ k _).symm
    have hfix : Mx.τ (u : AdelicGLn.FiniteAdelicGL K n) (kProj Mx.gk.isKFinite hc (w : U)) =
        kProj Mx.gk.isKFinite hc (w : U) := by
      rw [← kProj_comm Mx.gk.isKFinite hc hcomm]
      congr 1
      exact w.2 _ hu
    exact congrArg Subtype.val hfix
end GroundTheory.Automorphic.UnitaryAdmissible
