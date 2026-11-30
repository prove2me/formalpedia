-- Prove2me | solution 1 for Formalism.L2.goodRow_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:15:39.337177+00:00
-- url     : https://prove2.me/submissions/c3aaec78-9af5-4e81-af5e-438099a02b10

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_isGood_pair_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
open Polynomial
namespace Formalism.L2
theorem _root_.solution (D : D7) (σ : D.what₂.FT) (χ' : ∀ k, D.nd.PlG k → Fin D.R.m → (ZMod (D.host.g k))ˣ)
    (h : ∀ k v j, χ' k v j = D.nd.chiT k v j ∨ χ' k v j = (D.nd.chiT k v j)⁻¹) :
    D.nd.goodRow σ ↔ ∀ k, haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) (D.nd.lab k σ) (χ' k) ∧
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) (D.nd.lab k σ) (fun v j => (χ' k v j)⁻¹) := by
  unfold NData.goodRow
  refine forall_congr' fun k => ?_
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  exact (isGood_pair_congr _ _ _ (h k)).symm
end Formalism.L2
