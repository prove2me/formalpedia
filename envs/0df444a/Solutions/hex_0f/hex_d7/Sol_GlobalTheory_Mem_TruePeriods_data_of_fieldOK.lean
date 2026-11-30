-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.data_of_fieldOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:30:54.910635+00:00
-- url     : https://prove2.me/submissions/fa652bfe-fdec-4f2f-914c-082d016b2ec4

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_18.hex_b9.Thm_GlobalTheory_Mem_TruePeriods_discr_lamOf
import Theorems.hex_e5.hex_df.Thm_GlobalTheory_Mem_TruePeriods_jLat_lamOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution (hF : FieldOK D.host D.what₂.embLL D.embE) (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ)
    (hL : ∀ x, D.what₂.embLL x ∈ M) :
    (∀ τ x, embT D τ x ∈ M) ∧ g2 (lamOf D D.host.ccK δ) ^ 3 ∈ M ∧ g3 (lamOf D D.host.ccK δ) ^ 2 ∈ M := by
  obtain ⟨a, ha⟩ := hF.1
  have h1 := discr_lamOf h
  have h2 : g2 (lamOf D D.host.ccK δ) ^ 3 = D.what₂.embLL (a / 1728) := by
    rw [map_div₀, ha, ← jLat_lamOf h, jLat, h1, map_ofNat]; ring
  refine ⟨fun τ x => ?_, h2 ▸ hL _, ?_⟩
  · have := hL (D.embE (D.host.sigmaOf (D.eTau τ).1 x))
    rwa [← RingHom.comp_apply, D.embE_φ₀] at this
  · have : g3 (lamOf D D.host.ccK δ) ^ 2 = D.what₂.embLL ((a / 1728 - 1) / 27) := by
      rw [map_div₀, map_sub, ← h2, map_one, map_ofNat]
      unfold TaylorLogMetric.discr at h1
      linear_combination -h1 / 27
    exact this ▸ hL _
end GlobalTheory.Mem.TruePeriods
