-- Prove2me | solution 1 for GlobalTheory.Survey.EmbeddingValuationsAnti.embTau_ne_bar
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:28.987836+00:00
-- url     : https://prove2.me/submissions/b9c05ee6-09b3-4a40-9fc5-03cc674408de

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CMTypeEmbeddings
import Definitions.hex_a2.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_EmbeddingValuationsAnti
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_Survey_EmbeddingValuationsAnti_emb_injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.EmbeddingValuationsAnti
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.L2.Host NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings GlobalTheory.HeightCounting
theorem solution (D : D7) (τ τ' : D.what₂.Tau) : embTauBar D τ ≠ GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau D τ' := by
  intro h
  have hc : embTauBar D τ = D.host.emb (D.R.cc * (D.eTau τ : D.R.GG)) := by
    refine RingHom.ext fun x => ?_
    simp only [embTauBar, GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings.embTau, embPsi, Formalism.BasicNotions.Host.emb, Formalism.BasicNotions.Host.sigmaOf, RingHom.comp_apply, map_mul]
    rw [← D.host.conjE_apply D.host.φ₀]
    rfl
  rw [hc] at h
  have h1 := emb_injective D h
  have hn : D.R.cc ∉ D.R.Psi := by
    rw [Formalism.HC.Frame.mem_Psi_iff]
    simp [Formalism.HC.Frame.cc, Formalism.FrobeniusOrbits.c0]
  apply hn
  have h2 : D.R.cc =
      ((D.eTau τ' : D.R.Psi) : D.R.GG) *
        ((D.eTau τ : D.R.Psi) : D.R.GG)⁻¹ := by
    rw [← h1]; group
  rw [h2]
  exact (D.R.Psi).mul_mem (D.eTau τ').2 ((D.R.Psi).inv_mem (D.eTau τ).2)
