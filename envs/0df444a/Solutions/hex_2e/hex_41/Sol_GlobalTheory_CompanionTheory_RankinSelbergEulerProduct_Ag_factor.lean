-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.Ag_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:47.053484+00:00
-- url     : https://prove2.me/submissions/c39b9424-e43e-4d9d-ba0d-ccf40aa803f3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial
import Theorems.hex_76.hex_8f.Thm_GlobalTheory_CompanionTheory_RankinSelbergEulerProduct_pointwise
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_c9.hex_d1.Thm_GroundTheory_Global_integral_ideleMeasure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀)
    (hE : ∀ g : G2, W g = W (realEmb (realPart g)) *
      ∏ᶠ v : Pl, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v g)) {S : Finset Pl}
    (hS : ∀ v, pOf v ∣ N → v ∈ S) (c : HeckeCharacter ℚ) {x : ∀ v : S, Qv v.1} {h : G2} (hxh : IsUn S x h)
    (s : ℂ) {κ : G2} (hκ : ∀ v, finAt v κ ∈ integralGL (Qv v) 2) :
    Ag (fun g => W g * conj (W (g * h))) c s κ =
      (∫ a : (InfiniteAdeleRing ℚ)ˣ, (fun y => W (realEmb y) * conj (W (realEmb y)))
          (realPart (dg2 ((IdeleGroup.prodEquiv ℚ).symm (a, 1)) 1 * κ)) *
        (GodementSection.infChar c a : ℂ) * ((GodementSection.infMod a : ℝ) : ℂ) ^ (s - 1) ∂infiniteIdeleMeasure ℚ) *
      ∫ b : Afˣ, (∏ v : S, Aloc μ₁ μ₂ φ₀ c s S x κ v (lf v.1 b)) *
        ∏ᶠ v : {v : Pl // v ∉ S}, Gloc μ₁ μ₂ c s v.1 (lf v.1 b) ∂finiteIdeleMeasure ℚ := by
  rw [Ag, integral_ideleMeasure, ← integral_prod_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  obtain ⟨a, b⟩ := p
  exact pointwise hB hM hm hE hS c hxh s hκ a b
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
