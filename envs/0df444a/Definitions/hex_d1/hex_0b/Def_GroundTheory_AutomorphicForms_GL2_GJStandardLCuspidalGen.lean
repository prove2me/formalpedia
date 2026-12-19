-- Prove2me | Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- name    : GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:28:28.999896+00:00
-- url     : https://prove2.me/theorems/d10b465e-e218-5fe1-a778-5523d9e6632e
-- title:
--   GJStandard LCuspidal Gen
-- statement:
--   Definitions and structural lemmas for GJStandard LCuspidal Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
namespace GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {K : Subgroup G} (hKc : IsCompact (K : Set G)) (hKo : IsOpen (K : Set G))
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
end Abstract
section Coeff
open AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
end Coeff
section Places
open AutomorphicForm AdelicGLn GLnLocal
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev Ev (v : HeightOneSpectrum (𝓞 K)) (x : GL (Fin n) (v.adicCompletion K)) : AdelicGL K n :=
  finEmb K n (localEmbedding v x)
end Places
section Pure
open AutomorphicForm AdelicGLn RestrictedTensor PiTensorProduct
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V} (D : AdelicDecomposition Mx)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
def rmap (v : HeightOneSpectrum (𝓞 K)) : D.finite.W v →ₗ[ℂ] restrictedTensor D.finite.ξ :=
  LinearMap.codRestrict _ ((PiTensorProduct.tprod ℂ).toLinearMap x v)
    (fun y => tprod_mem_restrictedTensor (IsRestricted.update hx v y))
abbrev EE : V ≃ₗ[ℂ] D.toDecomposition.W₁ ⊗[ℂ] D.toDecomposition.W₂ := D.toDecomposition.equiv.toLinearEquiv
abbrev E2 : D.toDecomposition.W₂ ≃ₗ[ℂ] restrictedTensor D.finite.ξ := D.finite.equiv.toLinearEquiv
def Iv (v : HeightOneSpectrum (𝓞 K)) : D.finite.W v →ₗ[ℂ] V :=
  (EE D).symm.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _ a) ∘ₗ (E2 D).symm.toLinearMap ∘ₗ rmap D x hx v
def phi : V := (EE D).symm (a ⊗ₜ (E2 D).symm ⟨PiTensorProduct.tprod ℂ x, tprod_mem_restrictedTensor hx⟩)
end Pure
section Cusp
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
  (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
  (a : D.toDecomposition.W₁) (x : ∀ v, D.finite.W v) (hx : IsRestricted D.finite.ξ x)
  (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
def Phi0 : cuspForms K n := ((phi D a x hx : P.carrier) : cuspForms K n)
abbrev Pf : AdelicGL K n → ℂ := (Phi0 P D a x hx : cuspForms K n)
def Bv (v : HeightOneSpectrum (𝓞 K)) : D.finite.W v →ₗ[ℂ] cuspidalL2 μ :=
  (cuspToL2 μ) ∘ₗ P.carrier.subtype ∘ₗ Iv D a x hx v
abbrev Fc (g : AdelicGL K n) : ℂ := GJGlobal.matrixCoeff μ (Pf P D a x hx) (Pf P D a x hx) g
end Cusp
section Conclusion
open GodementJacquet GLnLocal GJStandardL NumberField.mixedEmbedding
open scoped SchwartzMap Classical
def PartialLFunctionalEquation {K : Type} [Field K] [NumberField K] {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 K)))
    {V : HeightOneSpectrum (𝓞 K) → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (π : ∀ v, Representation ℂ (GL (Fin n) (v.adicCompletion K)) (V v)) (ξ : ∀ v, V v)
    (ℓ : ∀ v, Module.Dual ℂ (V v)) (fi : AdelicGLn.InfiniteAdelicGL K n → ℂ) : Prop :=
    ∃ σ : ℝ, ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧
      ∃ (φ φ' : 𝓢(Fin n × Fin n → mixedSpace K, ℂ))
        (Φ Φ' : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ) (c c' : ℂ),
        c ≠ 0 ∧ c' ≠ 0 ∧ φ' = archMatrixFourier φ ∧
        (∃ C : ℂ, C ≠ 0 ∧
          (∀ (φ₀ : 𝓢(Fin n × Fin n → mixedSpace K, ℂ)) (S₀ : Finset (HeightOneSpectrum (𝓞 K)))
            (Φ₀ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ),
            (∀ v ∈ S₀, IsSchwartzBruhat (Φ₀ v)) →
            (∀ v ∉ S₀, Φ₀ v = integralIndicator (v.adicCompletion K) n) →
            GJMatrix.adelicMatrixFourier K (GJStandardL.matrixTensor φ₀ Φ₀) = C • GJStandardL.matrixTensor (archMatrixFourier φ₀)
              (fun v ↦ GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ₀ v))) ∧
          c = C ^ 3 * c') ∧
        (∀ v ∈ S, IsSchwartzBruhat (Φ v) ∧
          Φ' v = GJMatrix.localMatrixFourier (GroundTheory.Global.localAdelicChar K v) (Φ v)) ∧
        (∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n ∧
          Φ' v = integralIndicator (v.adicCompletion K) n) ∧
        (∀ v ∈ S, RatFE (v.adicCompletion K)
          (gammaFactor (v.adicCompletion K) (π v) (GroundTheory.Global.localAdelicChar K v))
          (zetaIntegral (localHaar n v) (Φ v) (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)))
          (fun s ↦ zetaIntegral (localHaar n v) (Φ' v)
            (fun g ↦ Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g⁻¹) (1 - s))) ∧
        Differentiable ℂ (archZeta Measure.haar φ' (fun x ↦ fi x⁻¹)) ∧
        (∃ s, archZeta Measure.haar φ' (fun x ↦ fi x⁻¹) s ≠ 0) ∧
        (∀ v ∈ S, ∃ a : ℂ, a ≠ 0 ∧ ∃ g₀ : GL (Fin n) (v.adicCompletion K), ∀ s : ℂ,
          zetaIntegral (localHaar n v) (Φ' v)
            (fun g ↦ Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g⁻¹) s =
            a * detPow g₀ (s + ((n : ℂ) - 1) / 2)) ∧
        ∀ s : ℂ, σ < s.re →
          HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
            LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (π v) s) (partialL S π s) ∧
          HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S} ↦
            LFunction (F := (v : HeightOneSpectrum (𝓞 K)).adicCompletion K) (contragredient (π v)) s)
            (dualPartialL S π s) ∧
          partialL S π s ≠ 0 ∧ dualPartialL S π s ≠ 0 ∧
          Λ s = c * archZeta Measure.haar φ fi s *
            (∏ v ∈ S, zetaIntegral (localHaar n v) (Φ v)
              (Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v)) s) * partialL S π s ∧
          Λ (1 - s) = c' * archZeta Measure.haar φ' (fun x ↦ fi x⁻¹) s *
            (∏ v ∈ S, zetaIntegral (localHaar n v) (Φ' v)
              (fun g ↦ Parabolic.matrixCoeff (F := v.adicCompletion K) (π v) (ξ v) (ℓ v) g⁻¹) s) *
            dualPartialL S π s
end Conclusion
section Final
open AutomorphicForm CuspidalSpectrum AdelicGLn GLnLocal RestrictedTensor
open scoped TensorProduct Classical
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section Sph
open scoped Classical
end Sph
end Final
end
end GroundTheory.Automorphic.GJStandardLCuspidal


