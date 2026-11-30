-- Prove2me | solution 1 for GlobalTheory.TypeLeaf.ConjPlace.injPrimeTo_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:29.578491+00:00
-- url     : https://prove2.me/submissions/8dd1d589-6db2-4923-937a-77987989ab22

import Mathlib
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameFixedAway
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCharpolyEqStatement
import Definitions.hex_c5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsReductionTeichmullerEmbeddingAtLocalisatioStatement
import Definitions.hex_35.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildEqOneOfCharpolyUnipotentModLStatement
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualRepKerIsOpenStatement
import Definitions.hex_67.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrderPreservingPowerHomAlgClosurePrimeFielStatement
import Definitions.hex_74.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameGeneratorImageEqCoprimePowStatement
import Definitions.hex_5a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaCompatibleConjugationRepresentationStatement
import Definitions.hex_82.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameAnyAtPlaceStatement
import Definitions.hex_07.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameOfFrobeniusDense
import Theorems.hex_29.hex_85.Thm_GlobalTheory_TypeLeaf_ConjPlace_map_zero_of_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TypeLeaf GlobalTheory.TypeLeaf.ConjPlace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.TameLabels GlobalTheory.AntiRamConj GlobalTheory.TwistDet
open scoped Pointwise
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.TypeLeaf.ConjPlace
theorem _root_.solution {K : Type} [Field K] {l : ℕ} {ι : Formalism.CyclotomicNorms.Fbar g →* K}
    (hι : InjPrimeTo l ι) {θ : Formalism.CyclotomicNorms.Fbar g →* Formalism.CyclotomicNorms.Fbar g} (hθ : Function.Injective θ)
    (ho : ∀ x, orderOf (θ x) = orderOf x) : InjPrimeTo l (ι.comp θ) := by
  have hne : ∀ x, x ≠ 0 → θ x ≠ 0 := fun x hx h => hx (hθ (h.trans (map_zero_of_injective hθ).symm))
  intro x y hx hy cx cy h
  exact hθ (hι _ _ (hne x hx) (hne y hy) (by rwa [ho]) (by rwa [ho]) h)
end GlobalTheory.TypeLeaf.ConjPlace
