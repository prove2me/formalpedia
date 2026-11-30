-- Prove2me | solution 1 for GlobalTheory.RowsFiniteDim.finiteDimensional_HHX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:40.911714+00:00
-- url     : https://prove2.me/submissions/6a821256-7129-4ca4-9321-9fdeec145a85

import Mathlib
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_94.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFdegFdegOfLowest
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhLocOfIntegrablePh
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalHHX
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_4d.hex_52.Thm_GlobalTheory_LowestVectorDegree_isFdeg_fdegOf_lowest
import Theorems.hex_6f.hex_32.Thm_GlobalTheory_ProdFactor_integrable_phLoc_of_integrable_ph


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory GlobalTheory.RowsFiniteDim
namespace GlobalTheory.RowsFiniteDim
theorem _root_.solution : Formalism.L2.SG.RowsDef.RowsFinDim → ∀ (D : D7) (X : HidaSetting D),
    Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) → FiniteDimensional ℂ (HHX X) := by
  intro hHC D X h
  exact hHC X.B.I X.B.μf X.B.fund X.B.fund_spec X.B.R X.B.R_spec X.B.e X.B.Re X.B.e_adm.1
    X.B.e_adm.2.2.2.2.1 X.B.Re_spec
    X.B.H X.B.σ (fun v => fdegOf (Formalism.REAL.muG (X.B.I.ε v)) (X.B.σ v) (X.B.w v)) X.B.w
    (fun v => (X.ds v).2.2.1) (fun v => (X.ds v).2.2.2.1)
    (fun v => GlobalTheory.LowestVectorDegree.isFdeg_fdegOf_lowest D X v) (fun v => (X.low v).1)
    (GlobalTheory.ProdFactor.integrable_phLoc_of_integrable_ph D X h) X.Rph X.Rph_spec
end GlobalTheory.RowsFiniteDim
