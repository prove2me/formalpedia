-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class__8afeb306a620
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:20.657195+00:00
-- url     : https://prove2.me/submissions/f5ac2f2b-1fed-487f-a2f5-69b483673f52

import Mathlib
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2
import Definitions.hex_44.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfForallIntegralCoeff
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
import Theorems.hex_c2.hex_b8.Thm_GroundTheory_Automorphic_ArchWhittakerC_PW_Lam_class
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.PW
open Matrix MeasureTheory Complex Finset Polynomial
variable (g : U2 → ℂ)
variable {g}
namespace GroundTheory.Automorphic.ArchWhittakerC.PW
theorem _root_.solution (hg : Continuous g) {N : ℕ}
    (hS : ∀ α β γ δ : ℕ, α + β + γ + δ < N → ∀ q : ℤ, abelian₂ g q (mono α β γ δ) = 0)
    (q : ℤ) {α β γ δ α' β' γ' δ' : ℕ} (hN : α + β + γ + δ = N) (hN' : α' + β' + γ' + δ' = N)
    (h1 : α + β = α' + β') (h2 : γ + δ = γ' + δ') (h3 : β + δ = β' + δ') :
    abelian₂ g q (mono α' β' γ' δ') = abelian₂ g q (mono α β γ δ) := by
  rcases le_total δ δ' with h | h
  · exact Lam_class hg hS q (δ' - δ) α β γ δ α' β' γ' δ' hN (by omega) h1 h2 h3
  · exact (Lam_class hg hS q (δ - δ') α' β' γ' δ' α β γ δ hN' (by omega) h1.symm h2.symm
      h3.symm).symm
end GroundTheory.Automorphic.ArchWhittakerC.PW
