-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Kdil.gIdil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:30:50.900765+00:00
-- url     : https://prove2.me/submissions/5d957355-ea31-4bdb-89ca-c775e2a2d755

import Definitions.hex_8c.hex_57.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Assembly
import Definitions.hex_d1.hex_b5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_SplitDomOf
import Definitions.hex_14.hex_ad.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_Bridge
import Definitions.hex_43.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_ContinuousMhUInv
import Definitions.hex_8c.hex_81.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaSplitting_SplitW
import Definitions.hex_51.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitaryStatement
import Definitions.hex_8f.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_DilationDecomposition_DecompW
import Theorems.hex_75.hex_58.Thm_PositivityTheory_SiegelWeilFormula_Kdil_decompW
import Theorems.hex_27.hex_5f.Thm_PositivityTheory_SiegelWeilFormula_KFock_isSw_fP
import Theorems.hex_8d.hex_8c.Thm_PositivityTheory_SiegelWeilFormula_KSplitW_decompW
import Theorems.hex_6e.hex_7c.Thm_PositivityTheory_SiegelWeilFormula_Kdil_derCont
import Theorems.hex_21.hex_8e.Thm_PositivityTheory_SiegelWeilFormula_Kdil_gIdil_of
import Theorems.hex_8f.hex_bd.Thm_PositivityTheory_SiegelWeilFormula_Kdil_holMean
import Theorems.hex_88.hex_d2.Thm_PositivityTheory_SiegelWeilFormula_Kdil_matCount
import Theorems.hex_94.hex_f0.Thm_PositivityTheory_SiegelWeilFormula_Kdil_splitDom_of
import Theorems.hex_d9.hex_ba.Thm_PositivityTheory_SiegelWeilFormula_Kdil_stripOK
import Theorems.hex_bd.hex_fa.Thm_PositivityTheory_SiegelWeilFormula_Kdil_thetaBdd_of
import Theorems.hex_ba.hex_46.Thm_PositivityTheory_SiegelWeilFormula_Kdil_thetaPt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Kdil
namespace PositivityTheory.SiegelWeilFormula.Kdil
theorem _root_.solution (hT : TAll) (hAux : AuxiliaryPrimeFunction) (hLE : LocOpEx) (hAw : AwayAct) (hS : GlobalTheory.Published.SiegelSetUnitary)
    (hLF : LocFamG) (hBD : BigDense) : GIdil :=
  gIdil_of hT hAux hLE (thetaPt_of hT) (fun _ _ P => KFock.isSw_fP P) matCount (splitDom_of hT hAw decompW)
    (thetaBdd_of hS) hLF hBD holMean derCont stripOK
end PositivityTheory.SiegelWeilFormula.Kdil
