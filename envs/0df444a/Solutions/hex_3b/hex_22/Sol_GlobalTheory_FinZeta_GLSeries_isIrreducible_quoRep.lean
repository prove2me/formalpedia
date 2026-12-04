-- Prove2me | solution 1 for GlobalTheory.FinZeta.GLSeries.isIrreducible_quoRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:27:49.206754+00:00
-- url     : https://prove2.me/submissions/73d646af-b678-472d-8f5c-ec7a231af5aa

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsDedekindDomain NumberField Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LocGL GlobalTheory.LGrp GlobalTheory.SplitWeil
open scoped Pointwise
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.GLSeries
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.FinZeta.GLSeries
theorem _root_.solution (σ : Representation ℂ G V) {M : Submodule ℂ V} (hM : ∀ g, ∀ v ∈ M, σ g v ∈ M) {y : V}
    (hy : y ∉ M) (hmax : ∀ M' : Submodule ℂ V, M ≤ M' → (∀ g, ∀ v ∈ M', σ g v ∈ M') → y ∉ M' → M' = M)
    (hgen : ∀ S : Submodule ℂ V, (∀ g, ∀ v ∈ S, σ g v ∈ S) → y ∈ S → S = ⊤) : (quoRep σ M hM).IsIrreducible := by
  have hy0 : M.mkQ y ≠ 0 := by rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => hy0 ?_⟩, eq_bot_or_eq_top := fun T => ?_ }
  · have h1 : M.mkQ y ∈ (⊤ : Subrepresentation (quoRep σ M hM)).toSubmodule := Submodule.mem_top
    rw [← e] at h1
    exact h1
  · have hst : ∀ g, ∀ v ∈ T.toSubmodule.comap M.mkQ, σ g v ∈ T.toSubmodule.comap M.mkQ := fun g v hv =>
      T.apply_mem_toSubmodule g hv
    by_cases hyT : y ∈ T.toSubmodule.comap M.mkQ
    · right
      have e := hgen _ hst hyT
      refine Subrepresentation.toSubmodule_injective (eq_top_iff.2 fun v _ => ?_)
      obtain ⟨u, rfl⟩ := M.mkQ_surjective v
      have : u ∈ T.toSubmodule.comap M.mkQ := e ▸ Submodule.mem_top
      exact this
    · left
      have hle : M ≤ T.toSubmodule.comap M.mkQ := fun v hv => by
        show M.mkQ v ∈ T.toSubmodule
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).2 hv]
        exact zero_mem _
      have e := hmax _ hle hst hyT
      refine Subrepresentation.toSubmodule_injective (eq_bot_iff.2 fun v hv => ?_)
      obtain ⟨u, rfl⟩ := M.mkQ_surjective v
      have : u ∈ M := e ▸ (show u ∈ T.toSubmodule.comap M.mkQ from hv)
      show M.mkQ u ∈ (⊥ : Submodule ℂ (V ⧸ M))
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact this
end GlobalTheory.FinZeta.GLSeries
