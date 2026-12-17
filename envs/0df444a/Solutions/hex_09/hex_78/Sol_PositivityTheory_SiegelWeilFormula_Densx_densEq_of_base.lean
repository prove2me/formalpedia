-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.densEq_of_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:17.171483+00:00
-- url     : https://prove2.me/submissions/330c76ab-2c5c-4983-8de4-67bed7eed836

import Definitions.hex_77.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_DensEqOfPieces
import Definitions.hex_70.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_OneVecBinary
import Definitions.hex_f0.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_MassTop
import Definitions.hex_57.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_DensEqOfBase
import Theorems.hex_d4.hex_f7.Thm_PositivityTheory_PfSWUS_HMass_oneVecBinaryMass
import Theorems.hex_41.hex_a9.Thm_PositivityTheory_Rg_Mass_oneVecBinary
import Theorems.hex_ce.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Densx_densEq_of_pieces


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution (hB : PositivityTheory.PfSWUS.HMass.SchwartzDensInf) (hBase : BaseOne) (hO : MassOne) :
    PositivityTheory.SiegelWeilFormula.Gen.DensEq :=
  densEq_of_pieces PositivityTheory.Rg.Mass.oneVecBinary PositivityTheory.PfSWUS.HMass.oneVecBinaryMass hB hBase hO
end PositivityTheory.SiegelWeilFormula.Densx
