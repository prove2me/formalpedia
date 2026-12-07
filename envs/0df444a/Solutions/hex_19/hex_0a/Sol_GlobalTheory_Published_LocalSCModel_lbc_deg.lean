-- Prove2me | solution 1 for GlobalTheory.Published.LocalSCModel.lbc_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:51.765063+00:00
-- url     : https://prove2.me/submissions/00de39ea-08e8-4e61-8ace-08967e9fa1fe

import Mathlib
import Definitions.hex_f0.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormContinuous
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Definitions.hex_e6.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalCyclic_8da670892b0dac9c
import Theorems.hex_7f.hex_64.Thm_GlobalTheory_Published_LocalSCModel_local_cyclic
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.FunExt
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LocalSCModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.Published.LocalSCModel
theorem _root_.solution (h : CycAt v u) {x : IrrGL (v.adicCompletion K)} {X : IrrGL (u.adicCompletion L)}
    (hl : lbc K L v u x X) : x.1 = X.1 := by
  obtain ⟨f, hf, hK, H⟩ := hl
  letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
  obtain ⟨hG, hd⟩ := local_cyclic h f hf hK
  have hp := h.2.1.one_lt
  have : FiniteDimensional (v.adicCompletion K) (u.adicCompletion L) := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial (u.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion L) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [IsGalois.card_aut_eq_finrank]; omega)
  obtain ⟨s, hs⟩ := exists_ne (1 : u.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion L)
  obtain ⟨m, π, P, rfl, rfl, -⟩ := H s hs
  rfl
end GlobalTheory.Published.LocalSCModel
