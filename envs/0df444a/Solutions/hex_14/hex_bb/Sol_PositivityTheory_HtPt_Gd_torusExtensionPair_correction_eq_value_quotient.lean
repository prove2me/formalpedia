-- Prove2me | solution 1 for PositivityTheory.HtPt.Gd.torusExtensionPair_correction_eq_value_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:45:11.765022+00:00
-- url     : https://prove2.me/submissions/b1f14fd3-ea72-431c-a942-9679d3ad5771

import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {O : Type} [CommRing O] [Algebra O C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)
namespace PositivityTheory.HtPt.Gd
theorem _root_.solution {σ : E →+* C} (hσ : ∀ a : 𝓞 E, σ (a : E) ∈ (algebraMap O C).range) {u : V}
    (hu : u ∈ eigSp P.ρ σ) (π : O) (h : ∀ j, ∃ z : O, P.e u (P.t j) = algebraMap O C (π * z)) :
    ∀ y ∈ P.T, ∃ z : O, P.e u y = algebraMap O C (π * z) := by
  intro y hy
  rw [P.free.2.2] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨j, k⟩, rfl⟩ := hy
    obtain ⟨b, hb⟩ := (RingOfIntegers.mapRingEquiv c).surjective (RingOfIntegers.basis E k)
    obtain ⟨z, hz⟩ := h j
    obtain ⟨s, hs⟩ := hσ b
    refine ⟨s * z, ?_⟩
    simp only
    rw [← hb, ← P.adj, LatBasic.mem_eigSp.1 hu b, map_smul, LinearMap.smul_apply, hz, ← hs,
      smul_eq_mul, ← map_mul]
    congr 1
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, mul_add, map_add]⟩
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := hx
    refine ⟨a * b, ?_⟩
    rw [← algebraMap_smul C a x, map_smul, hb, smul_eq_mul, ← map_mul]
    congr 1
    ring
end PositivityTheory.HtPt.Gd
