-- Prove2me | solution 1 for GlobalTheory.TensLen.len_eq_of_unitriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:55.788686+00:00
-- url     : https://prove2.me/submissions/f2a7311d-fa18-4c9e-9900-c80dc694f691

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ac.hex_36.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IntegrableOnIoiTruncatedPowerMoment
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LenEqOfUnitriangular
import Theorems.hex_d4.hex_08.Thm_GlobalTheory_TensLen_infDist_add_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TensLen
open Formalism.HermitianLatticeCounting.ExpansionTerms (majorantDistance)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.TensLen
theorem _root_.solution {n : ℕ} (y y' : Fin n → V) (U : Matrix (Fin n) (Fin n) ℂ)
    (h0 : ∀ c a, a < c → U c a = 0) (h1 : ∀ c, U c c = 1) (h : ∀ a, y a = ∑ c, U c a • y' c) (a : Fin n) :
    majorantDistance y a = majorantDistance y' a := by
  have hrest : ∀ (S : Submodule ℂ V) (b : Fin n), (∀ c, c < b → y' c ∈ S) →
      ∑ c ∈ univ.erase b, U c b • y' c ∈ S := by
    intro S b hS
    refine S.sum_mem fun c hc => ?_
    rcases lt_trichotomy c b with hcb | hcb | hcb
    · exact S.smul_mem _ (hS c hcb)
    · exact absurd hcb (Finset.ne_of_mem_erase hc)
    · rw [h0 c b hcb, zero_smul]; exact S.zero_mem
  have hy : ∀ b, y b = y' b + ∑ c ∈ univ.erase b, U c b • y' c := by
    intro b
    rw [h b, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), h1, one_smul]
  have hspan : Submodule.span ℂ (y '' {b | b < a}) = Submodule.span ℂ (y' '' {b | b < a}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨b, hb, rfl⟩
      rw [hy b]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
        (hrest _ b fun c hc => Submodule.subset_span ⟨c, lt_trans hc hb, rfl⟩)
    · rw [Submodule.span_le]
      have key : ∀ b, b < a → y' b ∈ Submodule.span ℂ (y '' {b | b < a}) := by
        intro b
        induction b using WellFoundedLT.induction with
        | ind b ih =>
          intro hb
          rw [eq_sub_of_add_eq (hy b).symm]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨b, hb, rfl⟩)
            (hrest _ b fun c hc => ih c hc (lt_trans hc hb))
      rintro _ ⟨b, hb, rfl⟩
      exact key b hb
  unfold majorantDistance
  rw [hspan, hy a]
  exact infDist_add_mem _ _ _ (hrest _ a fun c hc => Submodule.subset_span ⟨c, hc, rfl⟩)
end GlobalTheory.TensLen
