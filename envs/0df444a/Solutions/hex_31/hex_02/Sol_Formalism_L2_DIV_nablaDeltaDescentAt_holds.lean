-- Prove2me | solution 1 for Formalism.L2.DIV.nablaDeltaDescentAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T03:02:20.716278+00:00
-- url     : https://prove2.me/submissions/fd8e7a69-2210-4e00-baa8-def286497fa3

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_fa.hex_06.Thm_Formalism_L2_DIV_nabDelDescentAt_of
import Theorems.hex_33.hex_0b.Thm_Formalism_L2_DIV_nablaDeltaDescent_holds
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
import Theorems.hex_52.hex_99.Thm_Formalism_L2_DIV_dualFrLattice
import Theorems.hex_73.hex_81.Thm_Formalism_L2_DIV_baseChangeDualFrame_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution : NabDelDescentAt := by
  exact Formalism.L2.DIV.nabDelDescentAt_of (Formalism.L2.DIV.nablaDeltaDescent_holds) (Formalism.L2.DIV.tauLatLattice) (Formalism.L2.DIV.dualFrLattice) (Formalism.L2.DIV.baseChangeDualFrame_holds)
