-- Prove2me | solution 1 for GlobalTheory.T.inertia_restrict_finiteAbelian_unramified_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:52:20.396975+00:00
-- url     : https://prove2.me/submissions/6c2ce295-02b2-4f13-b468-381aaeb17d49

import Mathlib
import Definitions.hex_52.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaRestrictFiniteAbelianUnramifiedEqOne
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_d5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaRestrictFiniteAbelianUnramifiedEqOneStatement
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_InertiaRestrict_restrict_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (e : Ω ≃ₐ[K] AlgebraicClosure K) (L : IntermediateField K (AlgebraicClosure K)) (h : IsFiniteAbelian K L) (v : HeightOneSpectrum (𝓞 K)), IsUnramifiedIn K v L → ∀ (A : ValuationSubring Ω), Formalism.ConjugateSelfDual.IsPlaceOver A v → ∀ σ : Formalism.ConjugateSelfDual.G K Ω, σ ∈ ReciprocityTheory.Gal.Ine (F := K) A → haveI := h.isGalois; AlgEquiv.restrictNormalHom L ((e.symm.trans σ).trans e) = 1 := by
  first | exact @GlobalTheory.InertiaRestrict.restrict_eq_one | exact GlobalTheory.InertiaRestrict.restrict_eq_one | (intros; apply GlobalTheory.InertiaRestrict.restrict_eq_one <;> assumption)
end _root_.GlobalTheory.T
