-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.span_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:33:02.859468+00:00
-- url     : https://prove2.me/submissions/e1d533f5-2b75-4772-b06c-43e9b25bfdd5

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_11.hex_f7.Thm_GlobalTheory_Mem_EigenLine_ellT_eq_ellLat
import Theorems.hex_0a.hex_c9.Thm_GlobalTheory_Mem_Per_Model_gen_spec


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
theorem _root_.solution [NumberField M] (hF : FieldOK D.host D.what₂.embLL D.embE) (hL : ∀ x, D.what₂.embLL x ∈ M)
    (τ : D.what₂.Tau) :
    Submodule.span (𝓞 M) {into D M hL (gen D.host D.embE (D.eTau τ).1)} = ellT D M τ := by
  rw [GlobalTheory.Mem.EigenLine.ellT_eq_ellLat D M ((into D M hL).comp D.embE) (fun x => by rw [← D.embE_φ₀]; rfl) τ]
  have hg := Model.gen_spec D.host hF (D.eTau τ).1
  have key : ∀ (S : Set D.what₂.LL) (N : Submodule (𝓞 M) M), (∀ y ∈ S, into D M hL y ∈ N) →
      ∀ y ∈ Submodule.span (𝓞 D.what₂.LL) S, into D M hL y ∈ N := by
    intro S N hS y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact hS y hy
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul r y _ hy =>
      have := N.smul_mem (RingOfIntegers.mapRingHom (into D M hL) r) hy
      rw [Algebra.smul_def, map_mul]
      exact this
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    refine key _ _ ?_ _ (hg.le (Submodule.mem_span_singleton_self _))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine key {gen D.host D.embE (D.eTau τ).1} _ ?_ _ (hg.ge (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩))
    rintro _ rfl
    exact Submodule.mem_span_singleton_self _
end GlobalTheory.Mem.TruePeriods
