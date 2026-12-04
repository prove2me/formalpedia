-- Prove2me | solution 1 for GlobalTheory.PfBCI.local_subquotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:17.99051+00:00
-- url     : https://prove2.me/submissions/a51081bb-b2f9-4680-b2ca-adc0d97bf49a

import Mathlib
import Definitions.hex_f1.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeIsobaric_6c52b95f2f54e44b
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_28.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCovBySubmodule
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_LocalL
import Theorems.hex_a5.hex_ad.Thm_GlobalTheory_PfBCI_nontrivial_locProd
import Theorems.hex_69.hex_ee.Thm_GlobalTheory_PfBCI_isSmooth_locProd
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_IrrSubquot_exists_irreducible_subquotient
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PfBCI
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.PfBCI
theorem _root_.solution {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n) (w : HeightOneSpectrum (𝓞 E))
    (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E))) :
    ∃ P : SmIrr (GL (Fin n) (w.adicCompletion E)), GlobalTheory.SmGL.IsSubquotient P.ρ (locProd h w σ) := by
  obtain ⟨Y, _, _, τ, hτ, hτs⟩ :=
    GlobalTheory.IrrSubquot.exists_irreducible_subquotient _ _ (locProd h w σ) (nontrivial_locProd h w σ)
  exact ⟨⟨Y, τ, hτs.isSmooth (isSmooth_locProd h w σ), hτ⟩, hτs⟩
end GlobalTheory.PfBCI
