-- Prove2me | Definitions.hex_7b.hex_99.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
-- name    : GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRep
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:24:59.30936+00:00
-- url     : https://prove2.me/theorems/7b9906ca-c45a-5c4f-b689-6d4a57eb96c9
-- title:
--   Cuspidal Rep
-- statement:
--   Definitions and structural lemmas for Cuspidal Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/CuspidalRep.lean

import Mathlib
import Definitions.hex_e9.hex_3d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CentralCuspSplit
import Definitions.hex_91.hex_40.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
import Theorems.hex_2e.hex_92.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_aeval_uActionCusp_laplacianU_eq_zero
import Theorems.hex_d3.hex_ad.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archCartanData
import Theorems.hex_ed.hex_f9.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_isCompl_of_finite
import Theorems.hex_01.hex_00.Thm_GroundTheory_Automorphic_CuspidalSpectrum_injOn_cuspToL2
import Theorems.hex_1a.hex_cc.Thm_GroundTheory_Automorphic_GL2Classical_centralSection_of_mem_translateSpanCusp
import Theorems.hex_5a.hex_1e.Thm_GroundTheory_Automorphic_GL2Classical_gkfSpan_le
import Theorems.hex_4e.hex_58.Thm_GroundTheory_Automorphic_GL2Classical_gkfSpan_liftCusp_irreducible
import Theorems.hex_f3.hex_ba.Thm_GroundTheory_Automorphic_GL2Classical_isGKFStable_gkfSpan
import Theorems.hex_c3.hex_0e.Thm_GroundTheory_Automorphic_GL2Classical_liftCusp_mem_translateSpanCusp
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_aa.hex_64.Thm_GroundTheory_Automorphic_UnitaryAdmissible_finiteDimensional_of_eigen
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_f7.hex_35.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightTranslate
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective
import Theorems.hex_c4.hex_95.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_toOne
import Theorems.hex_75.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_quotTr_one
import Theorems.hex_83.hex_4d.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_integral___add_eq_zero_8bcc6cd6e9e6
import Theorems.hex_a3.hex_e7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_of_mem_cuspForms
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
namespace AutomorphicForm
open NumberField MeasureTheory CuspidalSpectrum Polynomial UnitaryAdmissible
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem exists_compl_centralCuspForms (U : Submodule ℂ (cuspForms K n)) (hU : U ≤ centralCuspForms K n)
    (hUρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U)
    (hUσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
    (hUτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U) :
    ∃ C : Submodule ℂ (cuspForms K n), C ≤ centralCuspForms K n ∧
      (∀ X, ∀ φ ∈ C, (gkModuleCusp K n).ρ X φ ∈ C) ∧ (∀ k, ∀ φ ∈ C, (gkModuleCusp K n).σ k φ ∈ C) ∧
      (∀ g, ∀ φ ∈ C, finRepCusp K n g φ ∈ C) ∧ U ⊓ C = ⊥ ∧ U ⊔ C = centralCuspForms K n := by
  obtain ⟨d, b, ε, B, hε, horth, hsymm, hinv, hK⟩ := exists_archCartanData (K := K) (n := n)
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Reduction.normOneGL K n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  -- the three invariance facts below are proved here, from the translation formula for `cuspToL2`
  have hcoe : ∀ (g : Reduction.normOneGL K n) (v : cuspidalL2 μ),
      ((cuspRep μ g v : cuspidalL2 μ) : Lp ℂ 2 (RightCosetSpace.quotientMeasure (Reduction.rationalGLOne K n) μ)) =
        RightCosetSpace.rightTranslate (Reduction.rationalGLOne K n) μ g (v : Lp ℂ 2 (RightCosetSpace.quotientMeasure (Reduction.rationalGLOne K n) μ)) := fun _ _ => rfl
  have htr : ∀ (g : Reduction.normOneGL K n) (φ ψ : cuspForms K n), (ψ : AdelicGLn.AdelicGL K n → ℂ) =
      Automorphic.rightTranslate (g : AdelicGLn.AdelicGL K n) (φ : AdelicGLn.AdelicGL K n → ℂ) →
      cuspToL2 μ ψ = cuspRep μ g (cuspToL2 μ φ) := by
    intro g φ ψ hψ
    refine Subtype.ext ?_
    rw [hcoe]
    have h1 := (RightCosetSpace.measurePreserving_rightMul μ g).quasiMeasurePreserving.ae_eq (coeFn_cuspToL2 μ φ)
    have h2 : cuspQuot ψ.2.1.isLeftInvariant =
        fun q => cuspQuot φ.2.1.isLeftInvariant (RightCosetSpace.rightMul (Reduction.rationalGLOne K n) g q) := by
      funext q
      obtain ⟨y, rfl⟩ := RightCosetSpace.mk_surjective (Reduction.rationalGLOne K n) q
      rw [RightCosetSpace.rightMul_mk, cuspQuot_mk, cuspQuot_mk, hψ]
      rfl
    refine Lp.ext ((coeFn_cuspToL2 μ ψ).trans ?_)
    rw [h2]
    exact h1.symm.trans (RightCosetSpace.coeFn_rightTranslate (Reduction.rationalGLOne K n) μ g _).symm
  have hrep : ∀ {φ ψ : cuspForms K n}, φ ∈ centralCuspForms K n → ∀ g : AdelicGLn.AdelicGL K n,
      (ψ : AdelicGLn.AdelicGL K n → ℂ) = Automorphic.rightTranslate g (φ : AdelicGLn.AdelicGL K n → ℂ) →
      cuspToL2 μ ψ = cuspRep μ (toOne g) (cuspToL2 μ φ) := by
    intro φ ψ hφ g hψ
    refine htr (toOne g) φ ψ ?_
    rw [hψ]
    funext x
    exact (apply_mul_toOne hφ x g).symm
  have hfin : ∀ (h : AdelicGLn.FiniteAdelicGL K n) {φ ψ : cuspForms K n}, φ ∈ centralCuspForms K n → ψ ∈ centralCuspForms K n →
      inner ℂ (cuspToL2 μ (finRepCusp K n h φ)) (cuspToL2 μ (finRepCusp K n h ψ)) = inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) := by
    intro h φ ψ hφ hψ
    have e1 := hrep (ψ := finRepCusp K n h φ) hφ (finEmb K n h) rfl
    have e2 := hrep (ψ := finRepCusp K n h ψ) hψ (finEmb K n h) rfl
    exact (congrArg₂ (inner ℂ) e1 e2).trans (UnitaryRep.inner_map_map (cuspRep μ) _ _ _)
  have hmax : ∀ (k : archCompact K n) {φ ψ : cuspForms K n}, φ ∈ centralCuspForms K n → ψ ∈ centralCuspForms K n →
      inner ℂ (cuspToL2 μ ((gkModuleCusp K n).σ k φ)) (cuspToL2 μ ((gkModuleCusp K n).σ k ψ)) = inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) := by
    intro k φ ψ hφ hψ
    have e1 := hrep (ψ := (gkModuleCusp K n).σ k φ) hφ (infEmb K n k) rfl
    have e2 := hrep (ψ := (gkModuleCusp K n).σ k ψ) hψ (infEmb K n k) rfl
    exact (congrArg₂ (inner ℂ) e1 e2).trans (UnitaryRep.inner_map_map (cuspRep μ) _ _ _)
  have hint : ∀ φ ψ : cuspForms K n, inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ψ) =
      ∫ q, starRingEnd ℂ (cuspQuot φ.2.1.isLeftInvariant q) * cuspQuot ψ.2.1.isLeftInvariant q
        ∂(RightCosetSpace.quotientMeasure (Reduction.rationalGLOne K n) μ) := by
    intro φ ψ
    rw [Submodule.coe_inner, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cuspToL2 μ φ, coeFn_cuspToL2 μ ψ] with q h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have hlie : ∀ (X : (isExpLieAlgebra K n).lieSubalgebra) {φ ψ : cuspForms K n}, φ ∈ centralCuspForms K n → ψ ∈ centralCuspForms K n →
      inner ℂ (cuspToL2 μ ((gkModuleCusp K n).ρ X φ)) (cuspToL2 μ ψ) +
        inner ℂ (cuspToL2 μ φ) (cuspToL2 μ ((gkModuleCusp K n).ρ X ψ)) = 0 := by
    intro X φ ψ hφ hψ
    have := Reduction.isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
    have hI : ∀ χ χ' : cuspForms K n, Integrable (fun q => starRingEnd ℂ (cuspQuot χ.2.1.isLeftInvariant q) *
        cuspQuot χ'.2.1.isLeftInvariant q) (RightCosetSpace.quotientMeasure (Reduction.rationalGLOne K n) μ) := by
      intro χ χ'
      obtain ⟨C, hC⟩ := exists_norm_le_of_mem_cuspForms χ.2
      obtain ⟨C', hC'⟩ := exists_norm_le_of_mem_cuspForms χ'.2
      refine Integrable.of_bound (((continuous_star.comp (continuous_cuspQuot _ χ.2.1.continuous)).mul
        (continuous_cuspQuot _ χ'.2.1.continuous)).aestronglyMeasurable) (C * C')
        (Filter.Eventually.of_forall fun q => ?_)
      obtain ⟨y, rfl⟩ := RightCosetSpace.mk_surjective (Reduction.rationalGLOne K n) q
      rw [norm_mul, RCLike.norm_conj, cuspQuot_mk, cuspQuot_mk]
      exact mul_le_mul (hC y y.2) (hC' y y.2) (norm_nonneg _) ((norm_nonneg _).trans (hC y y.2))
    have e1 := hint ((gkModuleCusp K n).ρ X φ) ψ
    have e2 := hint φ ((gkModuleCusp K n).ρ X ψ)
    refine (congrArg₂ (· + ·) e1 e2).trans ?_
    rw [← integral_add (hI _ _) (hI _ _)]
    have h := integral_ρ_add_eq_zero μ X hφ hψ
    refine (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)).trans h
    simp only [quotTr_one]
  exact exists_isCompl_of_finite (cuspToL2 μ)
    (fun a ha h0 => injOn_cuspToL2 μ ha (fun _ _ => rfl) (h0.trans (map_zero (cuspToL2 μ)).symm))
    (fun g a ha c hc => hfin g ha hc)
    (fun k a ha c hc => hmax k ha hc)
    (fun X a ha c hc => hlie X ha hc) b
    (fun φ => exists_aeval_uActionCusp_laplacianU_eq_zero φ b ε B hε horth hsymm hinv hK)
    (fun U₀ _ P hP hPd S hS => finiteDimensional_of_eigen b P hP hPd 0
      ((U₀ : Subgroup (AdelicGLn.FiniteAdelicGL K n)).comap (AdelicGLn.integralFiniteGL K n).subtype)
      (U₀.isOpen.preimage continuous_subtype_val) S fun φ hφ =>
        ⟨(hS φ hφ).1, by rw [zero_smul]; exact (hS φ hφ).2.1, fun u hu => (hS φ hφ).2.2 _ hu⟩)
    U hU hUρ hUσ hUτ
theorem isIrreducible_cuspSubmodule_of (U : Submodule ℂ (cuspForms K n))
    (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
    (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U) (hne : U ≠ ⊥)
    (hmin : ∀ W : Submodule ℂ (cuspForms K n), W ≤ U → (∀ X, ∀ φ ∈ W, (gkModuleCusp K n).ρ X φ ∈ W) →
      (∀ k, ∀ φ ∈ W, (gkModuleCusp K n).σ k φ ∈ W) → (∀ g, ∀ φ ∈ W, finRepCusp K n g φ ∈ W) →
      W = ⊥ ∨ W = U) :
    (cuspSubmodule K n U hρ hσ hτ).IsIrreducible := by
  set Mx := cuspSubmodule K n U hρ hσ hτ with hMx
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hne' : (⊥ : Subrepresentation Mx.fullRep) ≠ ⊤ := by
    intro h
    have hmem : (⟨u, huU⟩ : U) ∈ (⊤ : Subrepresentation Mx.fullRep).toSubmodule := trivial
    rw [← h] at hmem
    exact hu0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hmem))
  refine { toNontrivial := ⟨⟨⊥, ⊤, hne'⟩⟩, eq_bot_or_eq_top := fun Y => ?_ }
  have hY : ∀ p, ∀ y ∈ Y.toSubmodule, Mx.fullRep p y ∈ Y.toSubmodule := fun p y hy =>
    Y.apply_mem_toSubmodule p hy
  set W := Y.toSubmodule.map U.subtype with hW
  have hWρ : ∀ X, ∀ φ ∈ W, (gkModuleCusp K n).ρ X φ ∈ W := by
    rintro X _ ⟨y, hy, rfl⟩
    refine ⟨_, hY (FreeMonoid.of (Sum.inl X), 1) y hy, ?_⟩
    show (((Mx.gk.rep (FreeMonoid.of (Sum.inl X))) (Mx.τ 1 y) : U) : cuspForms K n) = _
    rw [map_one, Module.End.one_apply, IsExpLieAlgebra.GKModule.rep_of_inl]
    rfl
  have hWσ : ∀ k, ∀ φ ∈ W, (gkModuleCusp K n).σ k φ ∈ W := by
    rintro k _ ⟨y, hy, rfl⟩
    refine ⟨_, hY (FreeMonoid.of (Sum.inr k), 1) y hy, ?_⟩
    show (((Mx.gk.rep (FreeMonoid.of (Sum.inr k))) (Mx.τ 1 y) : U) : cuspForms K n) = _
    rw [map_one, Module.End.one_apply, IsExpLieAlgebra.GKModule.rep_of_inr]
    rfl
  have hWτ : ∀ g, ∀ φ ∈ W, finRepCusp K n g φ ∈ W := by
    rintro g _ ⟨y, hy, rfl⟩
    refine ⟨_, hY (1, g) y hy, ?_⟩
    show (((Mx.gk.rep 1) (Mx.τ g y) : U) : cuspForms K n) = _
    rw [map_one, Module.End.one_apply]
    rfl
  rcases hmin W (Submodule.map_subtype_le _ _) hWρ hWσ hWτ with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    show Y.toSubmodule = (⊥ : Submodule ℂ U)
    rw [eq_bot_iff]
    intro y hy
    have : (y : cuspForms K n) ∈ W := ⟨y, hy, rfl⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 this))
  · right
    apply Subrepresentation.toSubmodule_injective
    show Y.toSubmodule = (⊤ : Submodule ℂ U)
    rw [eq_top_iff]
    intro y _
    have : (y : cuspForms K n) ∈ W := by rw [h]; exact y.2
    obtain ⟨y', hy', e⟩ := this
    rwa [← Subtype.ext e]
variable (K n) in

structure CuspidalAutomorphicRepresentation where

  carrier : Submodule ℂ (cuspForms K n)
  le_central : carrier ≤ centralCuspForms K n
  stable_ρ : ∀ X, ∀ φ ∈ carrier, (gkModuleCusp K n).ρ X φ ∈ carrier
  stable_σ : ∀ k, ∀ φ ∈ carrier, (gkModuleCusp K n).σ k φ ∈ carrier
  stable_τ : ∀ g, ∀ φ ∈ carrier, finRepCusp K n g φ ∈ carrier
  isIrreducible : (cuspSubmodule K n carrier stable_ρ stable_σ stable_τ).IsIrreducible
  exists_compl : ∃ C : Submodule ℂ (cuspForms K n), C ≤ centralCuspForms K n ∧
    (∀ X, ∀ φ ∈ C, (gkModuleCusp K n).ρ X φ ∈ C) ∧ (∀ k, ∀ φ ∈ C, (gkModuleCusp K n).σ k φ ∈ C) ∧
    (∀ g, ∀ φ ∈ C, finRepCusp K n g φ ∈ C) ∧ carrier ⊓ C = ⊥ ∧ carrier ⊔ C = centralCuspForms K n
namespace CuspidalAutomorphicRepresentation
def ofIrreducible (U : Submodule ℂ (cuspForms K n)) (hU : U ≤ centralCuspForms K n)
    (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
    (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U) (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible) :
    CuspidalAutomorphicRepresentation K n where
  carrier := U
  le_central := hU
  stable_ρ := hρ
  stable_σ := hσ
  stable_τ := hτ
  isIrreducible := hirr
  exists_compl := exists_compl_centralCuspForms U hU hρ hσ hτ
abbrev toModule (π : CuspidalAutomorphicRepresentation K n) : AdelicGKModule K n π.carrier :=
  cuspSubmodule K n π.carrier π.stable_ρ π.stable_σ π.stable_τ
end CuspidalAutomorphicRepresentation
open GL2Classical ModularForm CongruenceSubgroup in

def CuspidalAutomorphicRepresentation.ofEigenform {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : ∀ (p : ℕ) [Fact p.Prime], ∃ c : ℂ, heckeCusp N p k f = c • f)
    (hf1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1) : CuspidalAutomorphicRepresentation ℚ 2 :=
  have hst := isGKFStable_gkfSpan (liftCusp f)
  have hle : gkfSpan (liftCusp f) ≤ centralCuspForms ℚ 2 :=
    gkfSpan_le ⟨fun X _ hv => ρ_mem_centralCuspForms X hv, fun x _ hv => σ_mem_centralCuspForms x hv,
      fun g _ hv => finRepCusp_mem_centralCuspForms g hv⟩
      (fun s x => centralSection_of_mem_translateSpanCusp f (liftCusp_mem_translateSpanCusp f) s x)
  have hirr := gkfSpan_liftCusp_irreducible f hf hf1
  CuspidalAutomorphicRepresentation.ofIrreducible (gkfSpan (liftCusp f)) hle hst.1 hst.2.1 hst.2.2
    (isIrreducible_cuspSubmodule_of _ hst.1 hst.2.1 hst.2.2 hirr.1
      fun W hW hWρ hWσ hWτ => hirr.2 W ⟨hWρ, hWσ, hWτ⟩ hW)
end AutomorphicForm
end GroundTheory.Automorphic


