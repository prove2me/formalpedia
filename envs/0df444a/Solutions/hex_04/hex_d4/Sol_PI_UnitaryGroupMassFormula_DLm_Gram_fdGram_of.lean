-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.fdGram_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:24:28.671134+00:00
-- url     : https://prove2.me/submissions/a8090a26-41e7-4175-9507-95481d73f8bf

import Definitions.hex_02.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFramesCut
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Theorems.hex_65.hex_03.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_repE_coe
import Theorems.hex_6d.hex_a7.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_fib_rel
import Theorems.hex_6c.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gf_N
import Theorems.hex_59.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gf_zhat
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution (hS : GramSlice) (hR : SmoothRep) (hE : FibEquivU) (hN : FiberIntegralUnipotentInvariant) : FdGram := by
  unfold FdGram
  intro k r Wp Wq _ _ _ _ _ _ D μ0 μ0' hr h0 h0'
  have hS' := hS
  unfold GramSlice at hS'
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ :=
    hS' k r D.z D.z' D.k_pos hr ⟨D.z_mem, D.T_pos⟩ ⟨D.z'_mem, D.T'_pos⟩
  have hR' := hR
  unfold SmoothRep at hR'
  have hE' := hE
  unfold FibEquivU at hE'
  have key : ∀ (F : B.Mat k r → (Wq →L[ℂ] Wp)) (c c' g : B.Mat k r), c ∈ UWset k r D.z →
      c' ∈ UWset k r D.z' →
      ((repE (D.π c) : Wp →L[ℂ] Wp)).comp ((fibInt D μ0 μ0' F g).comp (repE (D.π' c') : Wq →L[ℂ] Wq)) =
        fibInt D μ0 μ0' F (c * g * c') := by
    intro F c c' g hc hc'
    rw [repE_coe _ (D.π_unitary c hc), repE_coe _ (D.π'_unitary c' hc'),
      hE' k r Wp Wq D μ0 μ0' h0 h0' F g c hc c' hc']
  simp only [IsFrameAlg, FdLocal, frVal]
  refine ⟨fun g => (repE (D.π (T g).1), repE (D.π' (T g).2)), ⟨?_, ?_⟩, ?_⟩
  · intro g hg hG n hn n' hn'
    refine ⟨by rw [gf_N D hn hn']; exact hG, ?_⟩
    dsimp only
    rw [hT2 g hg hG n hn n' hn']
  · intro F g₁ hg₁ g₂ hg₂ hG hZ
    have hG₂ : 0 < Gf k r D.z D.z' g₂ := by rw [← gf_zhat D.z D.z' hZ]; exact hG
    obtain ⟨hc₁, hc₁'⟩ := hT1 g₁ hg₁ hG
    obtain ⟨hc₂, hc₂'⟩ := hT1 g₂ hg₂ hG₂
    dsimp only
    rw [key F _ _ g₁ hc₁ hc₁', key F _ _ g₂ hc₂ hc₂']
    exact (fib_rel hE hN D h0 h0' F (hT3 g₁ hg₁ g₂ hg₂ hG hZ)).symm
  · intro g₀ hg₀ hG₀
    obtain ⟨O₁, Tl, hO₁, hg₀O, hTl, hTlP⟩ := hT4 g₀ hg₀ hG₀
    obtain ⟨hu₀, hu₀', -⟩ := hTlP g₀ hg₀O hg₀ hG₀
    obtain ⟨O₂, P, hO₂, hmem₂, hP, hPeq⟩ := (hR' k r Wp Wq D).1 _ hu₀
    obtain ⟨O₃, P', hO₃, hmem₃, hP', hPeq'⟩ := (hR' k r Wp Wq D).2 _ hu₀'
    have hc1 : ContinuousOn (Prod.fst ∘ Tl) O₁ := continuous_fst.comp_continuousOn hTl.continuousOn
    have hc2 : ContinuousOn (Prod.snd ∘ Tl) O₁ := continuous_snd.comp_continuousOn hTl.continuousOn
    have hd1 := contDiff_fst.comp_contDiffOn hTl
    have hd2 := contDiff_snd.comp_contDiffOn hTl
    have hO : IsOpen ((O₁ ∩ (Prod.fst ∘ Tl) ⁻¹' O₂) ∩ (Prod.snd ∘ Tl) ⁻¹' O₃) :=
      (hc2.mono Set.inter_subset_left).isOpen_inter_preimage (hc1.isOpen_inter_preimage hO₁ hO₂) hO₃
    refine ⟨(O₁ ∩ (Prod.fst ∘ Tl) ⁻¹' O₂) ∩ (Prod.snd ∘ Tl) ⁻¹' O₃, fun g => P (Tl g).1,
      fun g => P' (Tl g).2, hO, ⟨⟨hg₀O, hmem₂⟩, hmem₃⟩, ?_, ?_, ?_⟩
    · exact hP.comp (hd1.mono fun x hx => hx.1.1) (fun x hx => hx.1.2)
    · exact hP'.comp (hd2.mono fun x hx => hx.1.1) (fun x hx => hx.2)
    · intro g hgO hgV hG F
      obtain ⟨hu, hu', hrel⟩ := hTlP g hgO.1.1 hgV hG
      obtain ⟨hc, hc'⟩ := hT1 g hgV hG
      dsimp only
      rw [key F _ _ g hc hc', hPeq (Tl g).1 hgO.1.2 hu, hPeq' (Tl g).2 hgO.2 hu',
        ← hE' k r Wp Wq D μ0 μ0' h0 h0' F g _ hu _ hu']
      exact fib_rel hE hN D h0 h0' F hrel
end PI.UnitaryGroupMassFormula.DLm.Gram
