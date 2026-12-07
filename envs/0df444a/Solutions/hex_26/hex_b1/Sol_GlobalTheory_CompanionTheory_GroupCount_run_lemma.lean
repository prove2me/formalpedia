-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GroupCount.run_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:32.323358+00:00
-- url     : https://prove2.me/submissions/e9928db3-1b78-4ae8-b4c2-e59b19c29896

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquiv
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_b7.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductJacquetShuffleCountStatement
import Definitions.hex_1a.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLeStatement
import Definitions.hex_2d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProductStatement
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOne
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GroupCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.GroupCount
theorem _root_.solution {h : ℕ} (Γ : Fin h → Segment k) (hc : IsCanon Γ) (hh : 0 < h) :
    ∃ p q : ℕ, 0 < q ∧ p + q = h ∧ ∀ i j : Fin h, p ≤ j.val → (Γ i = Γ j ↔ p ≤ i.val) := by
  let last : Fin h := ⟨h - 1, by omega⟩
  have hex : ∃ n, ∃ hn : n < h, Γ ⟨n, hn⟩ = Γ last := ⟨h - 1, by omega, rfl⟩
  have hle := Nat.find_min' hex ⟨(by omega : h - 1 < h), rfl⟩
  refine ⟨Nat.find hex, h - Nat.find hex, by omega, by omega, ?_⟩
  obtain ⟨hp, hpΓ⟩ := Nat.find_spec hex
  have key : ∀ i : Fin h, Γ i = Γ last ↔ Nat.find hex ≤ i.val := by
    intro i
    constructor
    · intro hi
      exact Nat.find_min' hex ⟨i.2, hi⟩
    · intro hi
      rcases lt_or_eq_of_le hi with hlt | heq
      · rcases lt_or_eq_of_le (show i.val ≤ h - 1 by omega) with hlt2 | heq2
        · have := hc.2 ⟨Nat.find hex, hp⟩ i last hlt hlt2 hpΓ
          rw [this, hpΓ]
        · have : i = last := Fin.ext heq2
          rw [this]
      · have : i = ⟨Nat.find hex, hp⟩ := Fin.ext heq.symm
        rw [this, hpΓ]
  intro i j hj
  rw [(key j).2 hj, key i]
end GlobalTheory.CompanionTheory.GroupCount
