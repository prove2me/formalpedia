-- Prove2me | solution 2 for GlobalTheory.RowRegAlg.ralg_of_infG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:13:11.904864+00:00
-- url     : https://prove2.me/submissions/889e6673-9782-4d50-b284-9faa28f14027

import Mathlib
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcPartsTempered
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_e4.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NodupIntShift
import Theorems.hex_fe.hex_a3.Thm_GlobalTheory_RowRegAlg_nodup_int_shift
import Theorems.hex_e7.hex_94.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_emb_cases
import Theorems.hex_44.hex_38.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_hcSigma_int
import Theorems.hex_f5.hex_ad.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_nodup_hcSigma


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.RowCuspPar
open GlobalTheory GlobalTheory.RowRegAlg
namespace GlobalTheory.RowRegAlg
theorem _root_.solution : ∀ (D : D7) (π : D.naut.CG D.R.r),
    (∀ τ : D.what₂.Tau, D.naut.infG π (embTau D τ) = hcSigma (D.hc τ) ∧
      D.naut.infG π (embTauBar D τ) = (hcSigma (D.hc τ)).map (fun z => -z)) →
    D.naut.ralg π := by
  intro D π h
  rw [D.naut.ralg_def]
  intro φ
  obtain ⟨τ, hτ | hτ⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.emb_cases D φ
  · have e : φ = embTau D τ := hτ
    rw [e, (h τ).1]
    exact nodup_int_shift D.R _ (GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma _) (hcSigma_int _)
  · have e : φ = embTauBar D τ := hτ
    rw [e, (h τ).2]
    refine nodup_int_shift D.R _ ((GlobalTheory.Survey.EmbeddingValuationsAnti.nodup_hcSigma _).map neg_injective) fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨n, rfl⟩ := hcSigma_int _ y hy
    exact ⟨-n, by push_cast; ring⟩
end GlobalTheory.RowRegAlg
