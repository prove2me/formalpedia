-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.levSys_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:09.062504+00:00
-- url     : https://prove2.me/submissions/3ac1e4a6-d92a-4ec6-8edd-d8b04c2de2bf

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_d2.hex_db.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatFinal
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Definitions.hex_40.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSubStatement
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosedStatement
import Definitions.hex_b6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesTPowerSpanStatement
import Definitions.hex_02.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisPreservesLatticeSubStatement
import Definitions.hex_ee.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMemStatement
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBaseStatement
import Definitions.hex_bb.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBSurjectiveStatement
import Definitions.hex_8e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvdStatement
import Definitions.hex_1b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBAlgebraMapFieldStatement
import Definitions.hex_66.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIdealEqMapStatement
import Definitions.hex_26.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaAlgebraMapIntegersStatement
import Definitions.hex_12.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelIotaLamEqToBStatement
import Definitions.hex_17.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBGaloisEquivariantStatement
import Definitions.hex_95.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariantStatement
import Definitions.hex_8b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesIntegersStatement
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphismStatement
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisFixesFieldStatement
import Definitions.hex_65.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFiltrationSpanTPowStatement
import Definitions.hex_2f.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisAStatement
import Definitions.hex_27.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisBStatement
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphismStatement
import Definitions.hex_24.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniquePeriodOfCompatibleStatement
import Definitions.hex_d1.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelXiMemIdealAndThetaCompatStatement
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Theorems.hex_8f.hex_c6.Thm_CrystallineSemistableComparison_HT_dp_of_char
import Theorems.hex_63.hex_65.Thm_CrystallineSemistableComparison_HT_lev_good
import Theorems.hex_70.hex_2b.Thm_CrystallineSemistableComparison_HT_dk_pk
import Theorems.hex_0b.hex_42.Thm_P2M_CrystallineSemistableComparison_HT_sys_d__cf021c001792
import Theorems.hex_2f.hex_55.Thm_GlobalTheory_CompanionTheory_LatPolyB_cpl
import Theorems.hex_b5.hex_5d.Thm_GlobalTheory_T_existsUnique_period_of_compatible
import Theorems.hex_0c.hex_31.Thm_GlobalTheory_T_level_ideal_eq_map
import Theorems.hex_01.hex_fe.Thm_GlobalTheory_T_level_system_transition_galois_A
import Theorems.hex_bb.hex_bd.Thm_GlobalTheory_T_level_system_transition_galois_B
import Theorems.hex_e1.hex_62.Thm_GlobalTheory_T_level_system_transition_isDPMorphism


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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Lat
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (h : LevHyp l K M) : (levSys h).Good where
  lev m := lev_good h (m + 1) (Nat.le_add_left 1 m)
  dB_toB m x := dk_pk (m + 1) (pInv l x)
  dι := sys_dι h
  dlam m c := Subtype.ext (dk_pk (m + 1) (ACris.iota ℂ_[l] l c))
  dO m a := Subtype.ext (dk_pk (m + 1) (kP l K a))
  dK m k := dk_pk (m + 1) (kP l K k)
  ddp := GlobalTheory.T.level_system_transition_isDPMorphism h
  ddpB m := dp_of_char (K := K) ((levSys h).L (m + 1)).γB ((levSys h).L m).γB ((levSys h).L (m + 1)).ι ((levSys h).L m).ι
    ((levSys h).dA m) ((levSys h).dB m) (GlobalTheory.T.level_ideal_eq_map h (m + 2)) (GlobalTheory.T.level_ideal_eq_map h (m + 1)) (GlobalTheory.T.level_system_transition_isDPMorphism h m).1 (sys_dι h m)
  dσ := GlobalTheory.T.level_system_transition_galois_A h
  dσB := GlobalTheory.T.level_system_transition_galois_B h
  cpl := GlobalTheory.T.existsUnique_period_of_compatible h
end CrystallineSemistableComparison.HT
