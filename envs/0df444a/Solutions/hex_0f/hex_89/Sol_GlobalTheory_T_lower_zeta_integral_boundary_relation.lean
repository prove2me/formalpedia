-- Prove2me | solution 1 for GlobalTheory.T.lower_zeta_integral_boundary_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:11:36.416046+00:00
-- url     : https://prove2.me/submissions/a16832ad-9d48-4bd4-9f39-881f43e6855d

import Mathlib
import Definitions.hex_96.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerZetaIntegralBoundaryRelation
import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
import Definitions.hex_56.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerZetaIntegralBoundaryRelationStatement
import Theorems.hex_3c.hex_d4.Thm_GlobalTheory_CompanionTheory_RSZeta_Jl_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (μ : Measure G2) (𝓕 : Set G2) (mK : Measure KA) (𝓓 : Set Jd) (H : G2 → ℂ) (c : HeckeCharacter ℚ),
  Ad3.R.G1a → Set0 μ 𝓕 mK 𝓓 → Aut H → IsOfFinOrder c → ∀ s : ℂ,
    IntegrableOn (fun g => H g * cdet c g * ((Dt g : ℝ) : ℂ) ^ s) (𝓕 ∩ {g | Dt g < 1}) μ →
    GlobalTheory.CompanionTheory.RSZeta.Jl μ 𝓕 H c s * (1 - 2 ^ (-s)) = GlobalTheory.CompanionTheory.RSZeta.Bd μ 𝓕 H c s * 2 ^ (-s) := by
  first | exact @GlobalTheory.CompanionTheory.RSZeta.Jl_shift | exact GlobalTheory.CompanionTheory.RSZeta.Jl_shift | (intros; apply GlobalTheory.CompanionTheory.RSZeta.Jl_shift <;> assumption)
end _root_.GlobalTheory.T
