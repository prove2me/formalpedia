-- Prove2me | Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:25:10.756962+00:00
-- url     : https://prove2.me/theorems/377695f7-e16b-5a9d-be08-fd5a7a130f6e
-- title:
--   Casimir Eigen Orthogonal
-- statement:
--   Definitions and structural lemmas for Casimir Eigen Orthogonal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CasimirEigenOrthogonal.lean

import Mathlib
import Definitions.hex_86.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ResidualSpectrumByClass_ddb5f91ade2d48c9
import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_e9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrixStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Published
noncomputable section
namespace GlobalTheory.CapOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ} {μ : Measure (GA E N)}
  {W : Submodule ℂ (Sm E N)} (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) μ φ.1)
open Classical in

def cls (x : Sm E N) : L2 (latticeGL E N) μ := if hx : x ∈ W then toL2ₗ μ W h ⟨x, hx⟩ else 0
theorem cls_mk {x : Sm E N} (hx : x ∈ W) : cls h x = toL2ₗ μ W h ⟨x, hx⟩ := dif_pos hx
theorem cls_add {x y : Sm E N} (hx : x ∈ W) (hy : y ∈ W) : cls h (x + y) = cls h x + cls h y := by
  rw [cls_mk h (W.add_mem hx hy), cls_mk h hx, cls_mk h hy, ← map_add]; rfl
theorem cls_smul (c : ℂ) {x : Sm E N} (hx : x ∈ W) : cls h (c • x) = c • cls h x := by
  rw [cls_mk h (W.smul_mem c hx), cls_mk h hx, ← map_smul]; rfl
variable (J : Submodule ℂ (Sm E N))
def adjAlg : Subalgebra ℂ (Module.End ℂ (Sm E N)) where
  carrier := {z | (∀ φ ∈ W, z φ ∈ W) ∧ (∀ φ ∈ J, z φ ∈ J) ∧ ∃ z' : Module.End ℂ (Sm E N),
    (∀ φ ∈ W, z' φ ∈ W) ∧ (∀ φ ∈ J, z' φ ∈ J) ∧
      ∀ φ ∈ W, ∀ ψ ∈ W, inner ℂ (cls h (z φ)) (cls h ψ) = inner ℂ (cls h φ) (cls h (z' ψ))}
  mul_mem' := by
    rintro x y ⟨hx, hxJ, x', hx', hx'J, ex⟩ ⟨hy, hyJ, y', hy', hy'J, ey⟩
    refine ⟨fun φ hφ => hx _ (hy φ hφ), fun φ hφ => hxJ _ (hyJ φ hφ), y' * x', fun φ hφ => hy' _ (hx' φ hφ),
      fun φ hφ => hy'J _ (hx'J φ hφ), fun φ hφ ψ hψ => ?_⟩
    exact (ex _ (hy φ hφ) ψ hψ).trans (ey φ hφ _ (hx' ψ hψ))
  add_mem' := by
    rintro x y ⟨hx, hxJ, x', hx', hx'J, ex⟩ ⟨hy, hyJ, y', hy', hy'J, ey⟩
    refine ⟨fun φ hφ => W.add_mem (hx φ hφ) (hy φ hφ), fun φ hφ => J.add_mem (hxJ φ hφ) (hyJ φ hφ), x' + y',
      fun φ hφ => W.add_mem (hx' φ hφ) (hy' φ hφ), fun φ hφ => J.add_mem (hx'J φ hφ) (hy'J φ hφ), fun φ hφ ψ hψ => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, cls_add h (hx φ hφ) (hy φ hφ), cls_add h (hx' ψ hψ) (hy' ψ hψ),
      inner_add_left, inner_add_right, ex φ hφ ψ hψ, ey φ hφ ψ hψ]
  algebraMap_mem' := by
    intro c
    refine ⟨fun φ hφ => ?_, fun φ hφ => ?_, algebraMap ℂ _ (starRingEnd ℂ c), fun φ hφ => ?_, fun φ hφ => ?_,
      fun φ hφ ψ hψ => ?_⟩
    · rw [Module.algebraMap_end_apply]; exact W.smul_mem _ hφ
    · rw [Module.algebraMap_end_apply]; exact J.smul_mem _ hφ
    · rw [Module.algebraMap_end_apply]; exact W.smul_mem _ hφ
    · rw [Module.algebraMap_end_apply]; exact J.smul_mem _ hφ
    · rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, cls_smul h _ hφ, cls_smul h _ hψ,
        inner_smul_left, inner_smul_right]
variable [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
end GlobalTheory.CapOrth


