-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitIso.mem_Kn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:34:53.775579+00:00
-- url     : https://prove2.me/submissions/a2b59c49-cad4-40c9-9efb-73ffaf9ae572

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
import Definitions.hex_87.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictionVanishing
import Definitions.hex_ce.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G8FiniteAuxiliaryStatement
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalComparisonInert
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_53.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatement
import Theorems.hex_28.hex_76.Thm_GlobalTheory_CompanionTheory_SplitIso_glSplit_fst
import Theorems.hex_78.hex_31.Thm_GlobalTheory_CompanionTheory_SplitIso_map_sA_mem
import Theorems.hex_00.hex_df.Thm_Formalism_UG_Final_SplitIso
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_b5.hex_3d.Thm_GlobalTheory_CompanionTheory_EulerV_mem_Kn
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitIso
open GlobalTheory.SplitPts GlobalTheory.CompanionTheory.CjEx GlobalTheory.CompanionTheory.EulerV
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {v : PlF E}
namespace GlobalTheory.CompanionTheory.SplitIso
theorem _root_.solution {n : ℕ} {w : Above v} (hs : IsSplitAt w.1) (g : GL (Fin n) (Av v)) :
    g ∈ Kn n v ↔ (glSplit n w hs g).1 ∈ GlobalTheory.LFun.KGL w.1 n ∧ (glSplit n w hs g).2 ∈ GlobalTheory.LFun.KGL w.1 n := by
  have e : (glSplit n w hs g).2 = GeneralLinearGroup.map (sA w) (ev (conjAbove w) g) := by
    apply Units.ext
    ext i j
    rfl
  rw [mem_Kn, e, map_sA_mem, glSplit_fst]
  refine ⟨fun h => ⟨h w, h (conjAbove w)⟩, fun h u => ?_⟩
  rcases above_cases hs u with rfl | rfl
  · exact h.1
  · exact h.2
end GlobalTheory.CompanionTheory.SplitIso
