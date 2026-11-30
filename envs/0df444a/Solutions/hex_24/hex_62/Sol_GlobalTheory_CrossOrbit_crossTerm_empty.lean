-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.crossTerm_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:31.963333+00:00
-- url     : https://prove2.me/submissions/77f166b4-9a3c-47a6-b291-7b3768280c7e

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_cb.hex_fc.Thm_GlobalTheory_CrossOrbit_prod_inv_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution (φ : Γ →* MulAut G) (a b : G → ℂ) (g : G) :
    crossTerm φ a b ∅ g = ∏ t : Γ, b (φ t g) := by
  unfold crossTerm
  rw [prod_inv_reindex (fun t => b (φ t g))]
  simp
end GlobalTheory.CrossOrbit
