-- Prove2me | solution 2 for GlobalTheory.ShareRanks.lower_of_comps
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:33:26.564503+00:00
-- url     : https://prove2.me/submissions/78fa9165-e405-452a-9799-96b287463405

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_b3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyRealDegreeAndChartDimensionEq
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormIndependentTranslatesStatement
import Definitions.hex_94.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerRankCuspFormsDetWeightOneComponentStatement
import Definitions.hex_59.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeightStatement
import Definitions.hex_0a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardIndependentBoundedSectionsShiftedWeightLeStatement
import Definitions.hex_7a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoBinomialRatioBoundsStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLevelFlagDomainCuspFormRanksShiftedWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShareRanks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
theorem _root_.solution {C D : Type} [Finite C] (W : Submodule ℂ (C → D → ℂ)) [Module.Finite ℂ W] (N : C → ℕ)
    (hlow : ∀ c, ∃ g : Fin (N c) → C → D → ℂ, (∀ q, g q ∈ W) ∧ (∀ q, ∀ c' ≠ c, g q c' = 0) ∧
      LinearIndependent ℂ (fun q => g q c)) :
    ∑ᶠ c, N c ≤ finrank ℂ W := by
  classical
  haveI := Fintype.ofFinite C
  choose g hgW hgz hgli using hlow
  let v : (Σ c, Fin (N c)) → W := fun p => ⟨g p.1 p.2, hgW p.1 p.2⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha p
    obtain ⟨c0, q0⟩ := p
    have h1 : ∑ p : (Σ c, Fin (N c)), a p • g p.1 p.2 = 0 := by
      have := congrArg Subtype.val ha
      simpa [v] using this
    have h2 : ∑ q : Fin (N c0), a ⟨c0, q⟩ • g c0 q c0 = 0 := by
      have := congrFun h1 c0
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at this
      rw [Fintype.sum_sigma] at this
      rw [Finset.sum_eq_single c0] at this
      · exact this
      · intro c _ hc
        apply Finset.sum_eq_zero
        intro q _
        rw [hgz c q c0 (Ne.symm hc), smul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (Fintype.linearIndependent_iff.mp (hgli c0)) (fun q => a ⟨c0, q⟩) h2 q0
  have := hli.fintype_card_le_finrank
  rw [finsum_eq_sum_of_fintype]
  simpa [Fintype.card_sigma] using this
