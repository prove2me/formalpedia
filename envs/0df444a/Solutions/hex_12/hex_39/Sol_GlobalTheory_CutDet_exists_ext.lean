-- Prove2me | solution 1 for GlobalTheory.CutDet.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:07:13.615134+00:00
-- url     : https://prove2.me/submissions/d70c6af2-6221-44e8-a501-320e82b4426c

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_eb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemCoeffSub
import Definitions.hex_9a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLenStatement
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutValueMemHeckeValueIdealOffSupportStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmer
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthHeckeQuotientLeCocycleSpanDeterminant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
noncomputable section
open GlobalTheory GlobalTheory.CutDet
open scoped Kronecker
variable {O : Type} [CommRing O] [IsDomain O]
namespace GlobalTheory.CutDet
theorem _root_.solution {P M Q : Type} [AddCommGroup P] [Module O P] [AddCommGroup M] [Module O M]
    [AddCommGroup Q] [Module O Q] (hQ : Module.Baer O Q) (F : P →ₗ[O] M) (G : P →ₗ[O] Q)
    (h : LinearMap.ker F ≤ LinearMap.ker G) : ∃ φ : M →ₗ[O] Q, ∀ p, φ (F p) = G p := by
  obtain ⟨φ, hφ⟩ := hQ.extension_property ((LinearMap.ker F).liftQ F le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) ((LinearMap.ker F).liftQ G h)
  exact ⟨φ, fun p => LinearMap.congr_fun hφ (Submodule.Quotient.mk p)⟩
end GlobalTheory.CutDet
