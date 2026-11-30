-- Prove2me | Definitions.hex_1f.hex_e6.Def_CCT_SPC_U26
-- name    : CCT_SPC_U26
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:37:40.476157+00:00
-- url     : https://prove2.me/theorems/1fe67679-08d9-5e8c-a6d0-2776faf7bdcb
-- title:
--   Schedule-and-packing word program, support unit 26
-- statement:
--   Support unit 26 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPFinal`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_28.hex_ac.Def_CCT_SPC_U0
import Definitions.hex_b4.hex_88.Def_CCT_SPC_U1
import Definitions.hex_72.hex_56.Def_CCT_SPC_U7
import Definitions.hex_11.hex_3a.Def_CCT_SPC_U9
import Definitions.hex_a7.hex_39.Def_CCT_SPC_U11
import Definitions.hex_e4.hex_c7.Def_CCT_SPC_U17
import Definitions.hex_13.hex_7d.Def_CCT_SPC_U18
import Definitions.hex_13.hex_3f.Def_CCT_SPC_U19
import Definitions.hex_53.hex_80.Def_CCT_SPC_U20
import Definitions.hex_0f.hex_ed.Def_CCT_SPC_U21
import Definitions.hex_63.hex_8a.Def_CCT_SPC_U24
import Definitions.hex_73.hex_30.Def_CCT_SPC_U25

section
set_option autoImplicit false

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.SP ChenCapacityTerminals.Exact.SPI

theorem spfinal_main
    (hterm :
      ∃ C : ℝ, ∃ P : List TrulySubcubicAPSP.Instr, 0 < C ∧ TerminalTime P ∧
        ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
          TerminalParameters G r d L b t →
          (∃ c, LegalConstruction G.network r d L b t c) ∧
          ∀ c, LegalConstruction G.network r d L b t c →
            TerminalShape C G.network r d L b t c)
    (horacle : ∃ O, LawfulWordOracle O) :
    ∃ P : WordProgram, RootedHeadlineReduction P := by
  have pP : PackProj := SPK.spk_proj_final
  have pC : PackCount := SPK.spk_count_final
  have tS : TestSound := SPK.spk_tsound_final
  have tC : TestComplete := SPK.spk_tcomplete_final
  have tV : TestValid := SPK.spk_tvalid_final
  have bV : BatchValid := SPB.spb_valid_final pP pC
  have bC : BatchCover := SPB.spb_cover_final pP pC
  have bN : BatchCount := SPB.spb_count_final pP pC
  have bW : BatchNodesWF := SPB.spb_nodes_final pP pC
  have hPC : PrepCorrect := SPP.spp_prep_final
  have hZC : ZeroCorrect := SPP.spp_zero_final
  have hSC : SchedCorrect := SPC.spc_correct_final tS tC tV bV bC
  have hSV : SchedValid := SPC.spc_valid_final tS tV bV
  have hCnt : SchedCount := SPN.spn_count_final tS bN
  refine SPG.spg_final (fun PT C hC => ?_) hPC hZC hSC hSV hCnt hterm horacle
  exact SPM.spm_final2 PT prepProg
    (SPS.scaleProg (bbPhase (SPV.bbCall PT)) SPQ.probeProg SPT.rootProg SPT.testProg
      (batchProg SPX.blockProg)) SPQ.finProg spr_final
    (SPS.sps_final PT _ _ _ _ _ (spw_final PT _ (SPV.spv_final_c PT)) SPQ.spq_probe_final'
      SPT.spt_root_final SPT.spt_test_final (spl_final SPX.blockProg SPX.spx_final bW bV) tS hPC)
    SPQ.spq_fin_final hCnt hSV hPC C hC


end


