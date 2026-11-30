-- Prove2me | solution 1 for GlobalTheory.Growth.mem_bkCond_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:54:02.251434+00:00
-- url     : https://prove2.me/submissions/2b247b89-32bd-4efc-9d12-4a4bf33555f6

import Mathlib
import Definitions.hex_f2.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepresentsOfComputes
import Definitions.hex_71.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetMemSpanAdjugate
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_fc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokEquivOfExact
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfPowMul
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffMemOfToLamMem
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevInductionGrowBoundOfPresentation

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
    {rho : Representation R (G F Ω) M} {A : Formalism.GaloisCohomology.Places F Ω} {l : ℕ} {S S' : Set (HeightOneSpectrum (𝓞 F))}
    {L : ∀ v, Submodule R (H1 (rho.comp (Dec (F := F) (A.1 v)).subtype))} {v : HeightOneSpectrum (𝓞 F)}
    {y : H1 (rho.comp (Dec (F := F) (A.1 v)).subtype)} (hy : y ∈ Formalism.GaloisCohomology.bkCond rho A l S L v)
    (h : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal → v ∉ S' → v ∉ S ∨ y ∈ Formalism.GaloisCohomology.unrAt rho (A.1 v)) :
    y ∈ Formalism.GaloisCohomology.bkCond rho A l S' L v := by
  unfold Formalism.GaloisCohomology.bkCond at hy ⊢
  by_cases h1 : ((l : ℕ) : 𝓞 F) ∈ v.asIdeal
  · rwa [if_pos h1] at hy ⊢
  rw [if_neg h1] at hy ⊢
  by_cases h2 : v ∈ S'
  · rw [if_pos h2]
    exact Submodule.mem_top
  rw [if_neg h2]
  rcases h h1 h2 with h3 | h3
  · rwa [if_neg h3] at hy
  · exact h3
end GlobalTheory.Growth
