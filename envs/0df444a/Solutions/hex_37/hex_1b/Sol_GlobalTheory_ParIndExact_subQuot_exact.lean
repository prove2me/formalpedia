-- Prove2me | solution 1 for GlobalTheory.ParIndExact.subQuot_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:08:27.266073+00:00
-- url     : https://prove2.me/submissions/daf54d92-f031-499f-86d8-276dfe655a84

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
theorem _root_.solution {S U T : Subrepresentation ρ} (hTU : T ≤ U) (hUS : U ≤ S) :
    ∃ (ι : (subQuot U T).IntertwiningMap (subQuot S T)) (p : (subQuot S T).IntertwiningMap (subQuot S U)),
      Function.Injective ι ∧ Function.Surjective p ∧ (∀ y, p (ι y) = 0) ∧ ∀ x, p x = 0 → ∃ y, ι y = x := by
  have hUS' : U.toSubmodule ≤ S.toSubmodule := hUS
  have hTU' : T.toSubmodule ≤ U.toSubmodule := hTU
  let i : U.toSubmodule →ₗ[F] S.toSubmodule := Submodule.inclusion hUS'
  have hi : Submodule.comap U.toSubmodule.subtype T.toSubmodule ≤
      Submodule.comap i (Submodule.comap S.toSubmodule.subtype T.toSubmodule) := fun x hx => hx
  have hj : Submodule.comap S.toSubmodule.subtype T.toSubmodule ≤
      Submodule.comap LinearMap.id (Submodule.comap S.toSubmodule.subtype U.toSubmodule) :=
    fun x hx => hTU' hx
  refine ⟨⟨Submodule.mapQ _ _ i hi, fun g => Submodule.linearMap_qext _ (LinearMap.ext fun x => rfl)⟩,
    ⟨Submodule.mapQ _ _ LinearMap.id hj, fun g => Submodule.linearMap_qext _ (LinearMap.ext fun x => rfl)⟩,
    ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    have := (Submodule.Quotient.eq _).1 hxy
    exact (Submodule.Quotient.eq _).2 this
  · intro x
    induction x using Submodule.Quotient.induction_on with | H x =>
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with | H y =>
    show Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact y.2
  · intro x hx
    induction x using Submodule.Quotient.induction_on with | H x =>
    have hx' : (Submodule.Quotient.mk x : S.toSubmodule ⧸ Submodule.comap S.toSubmodule.subtype U.toSubmodule) = 0 := hx
    have hxU : (x : V) ∈ U.toSubmodule := (Submodule.Quotient.mk_eq_zero (Submodule.comap S.toSubmodule.subtype U.toSubmodule)).1 hx'
    exact ⟨Submodule.Quotient.mk ⟨x, hxU⟩, rfl⟩
end GlobalTheory.ParIndExact
