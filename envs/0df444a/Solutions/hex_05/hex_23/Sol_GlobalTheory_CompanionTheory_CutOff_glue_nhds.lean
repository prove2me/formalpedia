-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CutOff.glue_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:36:36.803065+00:00
-- url     : https://prove2.me/submissions/7166c1d6-27b8-4ef4-9f72-3c99c74eee42

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_2f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicLatticeOpenCompactStatement
import Definitions.hex_a2.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompactStatement
import Definitions.hex_dd.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBoundStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Definitions.hex_bd.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairingStatement
import Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
import Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
import Theorems.hex_2e.hex_d9.Thm_GlobalTheory_CompanionTheory_CutOff_prod_nhds
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
namespace GlobalTheory.CompanionTheory.CutOff
theorem _root_.solution (h0 : PositivityTheory.jumpWindows.G0) (S : Finset (Pl E)) {W : Set (GA E k)} (hW : W ∈ 𝓝 (1 : GA E k)) :
    ∃ Wi ∈ 𝓝 (1 : GL (Fin k) (Cinf E)), ∃ N : ∀ w : Pl E, Set (GL (Fin k) (w.adicCompletion E)),
      (∀ w, N w ∈ 𝓝 (1 : GL (Fin k) (w.adicCompletion E))) ∧
        ∀ a ∈ Wi, ∀ u : (∀ w : Pl E, GL (Fin k) (w.adicCompletion E)), (∀ w ∈ S, u w ∈ N w) → glue S a u ∈ W := by
  have hi : Continuous (infGL E k) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hI⟩ := h0 E k
    exact hI
  obtain ⟨V, hV, hVV⟩ := exists_nhds_one_split hW
  obtain ⟨N, hN, hu⟩ := prod_nhds h0 S.toList hV
  refine ⟨infGL E k ⁻¹' V, hi.continuousAt.preimage_mem_nhds (by rw [map_one]; exact hV), N, hN, fun a ha u h => ?_⟩
  exact hVV _ (hu u fun w hw => h w (Finset.mem_toList.1 hw)) _ ha
end GlobalTheory.CompanionTheory.CutOff
