-- Prove2me | solution 1 for GlobalTheory.LoopC.FrCount.main
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:46.140752+00:00
-- url     : https://prove2.me/submissions/72d2ea8c-307d-4890-8907-ffedbc6da8e9

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLeStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClassStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_d0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBound
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_LoopC_FrCount_Lsub_gmap
import Theorems.hex_21.hex_7a.Thm_GlobalTheory_LoopC_FrCount_Thp_sup_le
import Theorems.hex_05.hex_93.Thm_GlobalTheory_LoopC_FrCount_Zhat_mapFlag
import Theorems.hex_07.hex_20.Thm_GlobalTheory_LoopC_FrCount_ap_mem_gmap
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_LoopC_FrCount_cntCl_le_of_map
import Theorems.hex_55.hex_cb.Thm_GlobalTheory_LoopC_FrCount_conj_mem_NLam
import Theorems.hex_f0.hex_cd.Thm_GlobalTheory_LoopC_FrCount_frame_mapFlag
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_LoopC_FrEqv_TEqv_equivalence
import Theorems.hex_47.hex_55.Thm_GlobalTheory_LoopC_FrEqv_map_frameAct
import Theorems.hex_0f.hex_46.Thm_GlobalTheory_T_card_exactGramIntegralFrameClasses_le
import Theorems.hex_7c.hex_6b.Thm_GlobalTheory_T_exists_exactGram_frame_in_termClass
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_T_exists_frameFixing_isometry_split_rowLattice
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrCount
open GlobalTheory.LoopC.FrEqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution : ∀ (D : D7) (u u' : D.what₂.Word) (F0 : Fb D u) (Λ : LatV D), Stand D u u' → IsBase D u F0 → IsRowLat D F0 Λ → ∀ (P : LatW D) (Z : GramM D) (s : ℕ) (De Q : ℝ), 1 ≤ s → s ≤ D.R.k → SubOK D (L0X D Λ (lf D F0)) P s De → QOK D u u' Z Q → (cntFr D Λ (lf D F0) ((Tu D u' : ℕ) : D.host.E) Z P : ℝ≥0∞) ≤ ENNReal.ofReal (frB D s (NT D u) De Q) := by
  intro D u u' F0 Λ hS hB hR P Z s De Q hs hk hP hQ
  obtain ⟨n, ⟨hn, hf, ho⟩, hsp, hR'⟩ := GlobalTheory.T.exists_frameFixing_isometry_split_rowLattice D u F0 Λ hB hR hS.2.1.one_lt.le
  have hL : L0X D (Formalism.HermitianLatticesTheory.gmap n Λ) (lf D F0) = L0X D Λ (lf D F0) := by
    unfold L0X L0sub
    rw [Lsub_gmap Λ ho]
  refine le_trans ?_ (GlobalTheory.T.card_exactGramIntegralFrameClasses_le D u u' F0 _ hS hB hR' hsp P Z s De Q hs hk (hL ▸ hP) hQ)
  refine ENat.toENNReal_le.2 ?_
  refine cntCl_le_of_map (TEqv_equivalence D Λ _) (TEqv_equivalence D _ _) _ _ (mapFlag n hn) ?_ ?_
  · intro a ha
    obtain ⟨c, ⟨c1, c2, c3, c4⟩, hc⟩ := GlobalTheory.T.exists_exactGram_frame_in_termClass D u u' F0 Λ hS hB hR P Z a ha
    refine ⟨c, hc, ⟨(ap_mem_gmap n _).2 c1.1, congrArg n c1.2⟩, fun a => (ap_mem_gmap n _).2 (c2 a),
      (Zhat_mapFlag c hn hf).trans c3, c4.trans ?_⟩
    exact Submodule.comap_mono (Thp_sup_le c hR.2.1.1.span_eq_top hn hf ho rfl)
  · rintro c c' ⟨m, hm, ξ, h1, h2, h3⟩
    refine ⟨_, conj_mem_NLam hn hf ho hm, ξ, h1, h2, ?_⟩
    have h4 := map_frameAct n.symm (fun a => m (frame (mapFlag n hn c) a)) ξ
    rw [← h3] at h4
    simp only [frame_mapFlag, LinearEquiv.symm_apply_apply] at h4
    exact h4
