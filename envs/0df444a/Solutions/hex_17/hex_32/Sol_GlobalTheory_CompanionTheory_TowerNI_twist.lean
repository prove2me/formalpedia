-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerNI.twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:24:51.93648+00:00
-- url     : https://prove2.me/submissions/115067b0-4123-4ea5-bf15-42809a264ebb

import Mathlib
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_90.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordMem
import Definitions.hex_5a.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemSpanOfEtale
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubSubSmulEqZeroOfSmulEqZero
import Definitions.hex_5d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExtendedDividedPowers
import Definitions.hex_d2.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UZeroApplySelf
import Definitions.hex_0c.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatCastIsUnit
import Definitions.hex_55.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLiftToThickening
import Definitions.hex_7f.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversalStatement
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_57.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExtensionLiftStatement
import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMapBasis
import Theorems.hex_25.hex_6a.Thm_GlobalTheory_CompanionTheory_TwistedUnit_twisted_bijective_up_to
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerNI
namespace GlobalTheory.CompanionTheory.TowerNI
theorem _root_.solution {Λ D : Type} [CommRing Λ] [CommRing D] (i : Λ →+* D) (hf : i.Flat) (g : D →+* D)
    (hgi : g.comp i = i) (χ w ξ μ : Λ) (hμ : μ = (χ - 1) * w * ξ) (hξ : IsNilpotent ξ)
    (hg : ∀ z, g z - z ∈ Ideal.span {i μ}) :
    (∀ x, i χ * g x = x → i μ * x = 0) ∧ ∀ 𝔞 : Ideal Λ, ∀ x ∈ 𝔞.map i,
      ∃ y ∈ (Ideal.span {ξ} * 𝔞).map i, i χ * g y - y = i μ * x := by
  letI : Algebra Λ D := i.toAlgebra
  haveI : Module.Flat Λ D := hf
  have hs : ∀ (a : Λ) (x : D), a • x = i a * x := fun a x => rfl
  have hgi' : ∀ a, g (i a) = i a := fun a => RingHom.congr_fun hgi a
  let γ : D →ₗ[Λ] D :=
    { toFun := fun x => i χ * g x
      map_add' := fun x y => by rw [map_add, mul_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, hs, map_mul, hgi']
        ring }
  have hγ : ∀ x, γ x = i χ * g x := fun _ => rfl
  have h : ∀ x, ∃ x', γ x - x - (χ - 1) • x = μ • x' := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hg x)
    refine ⟨i χ * y, ?_⟩
    rw [hγ, hs, hs, map_sub, map_one]
    linear_combination (- i χ) * hy
  obtain ⟨h1, h2⟩ := GlobalTheory.CompanionTheory.TwistedUnit.twisted_bijective_up_to γ (χ - 1) w ξ μ hμ hξ h
  refine ⟨fun x hx => h1 x hx, fun 𝔞 x hx => ?_⟩
  have hx' : x ∈ 𝔞 • (⊤ : Submodule Λ D) := by
    rw [Ideal.smul_top_eq_map]; exact hx
  obtain ⟨y, hy, e⟩ := h2 𝔞 x hx'
  rw [Ideal.smul_top_eq_map] at hy
  exact ⟨y, hy, e⟩
end GlobalTheory.CompanionTheory.TowerNI
