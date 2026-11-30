-- Prove2me | solution 1 for GlobalTheory.Growth.mem_unrAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:31:04.124267+00:00
-- url     : https://prove2.me/submissions/ed995774-edf3-4bf1-9661-7d01cb93333c

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet
open GlobalTheory GlobalTheory.Growth
namespace GlobalTheory.Growth
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
    {rho : Representation R (G F Ω) M} {A : ValuationSubring Ω} (h : ∀ σ ∈ Ine (F := F) A, ∀ m, rho σ m = m) (z : Z1 rho) :
    resH1 rho (Dec (F := F) A).subtype continuous_subtype_val (Submodule.Quotient.mk z) ∈ Formalism.GaloisCohomology.unrAt rho A ↔
      ∀ σ ∈ Ine (F := F) A, z.1 σ = 0 := by
  refine Iff.trans (Submodule.Quotient.mk_eq_zero _) ((mem_coboundaries1 _ _).trans ⟨?_, fun hz => ⟨0, fun g => ?_⟩⟩)
  · rintro ⟨m, hm⟩ σ hσ
    exact (hm ⟨⟨σ, Ine_le_Dec A hσ⟩, hσ⟩).trans (sub_eq_zero.2 (h σ hσ m))
  · exact (hz _ g.2).trans (by rw [map_zero, sub_self])
end GlobalTheory.Growth
