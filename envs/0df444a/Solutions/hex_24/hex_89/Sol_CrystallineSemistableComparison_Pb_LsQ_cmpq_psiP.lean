-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.LsQ.cmpq_psiP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:22:37.094486+00:00
-- url     : https://prove2.me/submissions/44ad13b8-a05d-4286-8717-db4275dd1126

import Mathlib
import Definitions.hex_fd.hex_5c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_Functor
import Definitions.hex_df.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompareQuotientBijectiveStatement
import Definitions.hex_d3.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_BijCov
import Definitions.hex_da.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTransStatement
import Definitions.hex_1e.hex_d4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoZeroSub
import Theorems.hex_6b.hex_7e.Thm_CrystallineSemistableComparison_Pb_LsQ_mapH_comp
import Theorems.hex_e9.hex_76.Thm_CrystallineSemistableComparison_Pb_LsQ_mapH_eq_self
import Theorems.hex_eb.hex_0c.Thm_CrystallineSemistableComparison_Pb_LsQ_hinv_right
import Theorems.hex_a9.hex_5b.Thm_CrystallineSemistableComparison_P_mapH_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_39.hex_88.Thm_GlobalTheory_T_compare_quotient_bijective
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsQ
open CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb.LsG
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l] {O : Type} [CommRing O]
  {F : B.Fn O} {ρ : O →+* k}
variable {n : ℕ} (hn : n ≠ 0)
namespace CrystallineSemistableComparison.Pb.LsQ
theorem _root_.solution (j : ℕ) (y : (Kt l F ρ n).H j) :
    (cmpq (sW l F ρ (n + 1)).A l n).mapH j ((psiP F ρ hn).mapH j y) =
      ((mq hn).o (IdF.span _ ((l : WittVector l k) ^ n)) (fun _ => le_rfl)).pull j y := by
  rw [psiP, mapH_comp, ← mapH_comp]
  exact mapH_eq_self _ (fun i x =>
    hinv_right (cmpq (sW l F ρ (n + 1)).A l n) (fun i => GlobalTheory.T.compare_quotient_bijective _ _ (sW l F ρ (n + 1)).A l n i) i x) j _
end CrystallineSemistableComparison.Pb.LsQ
