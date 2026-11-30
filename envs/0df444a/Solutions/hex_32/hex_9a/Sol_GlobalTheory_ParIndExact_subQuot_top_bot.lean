-- Prove2me | solution 1 for GlobalTheory.ParIndExact.subQuot_top_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:08:41.38911+00:00
-- url     : https://prove2.me/submissions/f407a7ab-5951-4ccc-a44f-daaea23182f0

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
open TensorProduct
variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V] {ρ : Representation F G V}
namespace GlobalTheory.ParIndExact
theorem _root_.solution (ρ : Representation F G V) :
    ∃ ι : ρ.IntertwiningMap (subQuot (⊤ : Subrepresentation ρ) ⊥), Function.Injective ι := by
  refine ⟨⟨(Submodule.comap (⊤ : Subrepresentation ρ).toSubmodule.subtype
      (⊥ : Subrepresentation ρ).toSubmodule).mkQ ∘ₗ
      LinearMap.codRestrict (⊤ : Subrepresentation ρ).toSubmodule LinearMap.id (fun _ => trivial),
      fun g => LinearMap.ext fun x => rfl⟩, ?_⟩
  intro x y hxy
  have := (Submodule.Quotient.eq _).1 hxy
  have h2 : x - y = 0 := this
  exact sub_eq_zero.1 h2
end GlobalTheory.ParIndExact
