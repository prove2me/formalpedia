-- Prove2me | solution 1 for GlobalTheory.OrdLoc.OrdinaryEmbeddings.IY_le_It
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:15:05.694303+00:00
-- url     : https://prove2.me/submissions/b5318283-ee21-4045-b7dc-ae68ed220296

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_9a.hex_ba.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePointStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ed.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OnOrdinaryComponentIffContinuousCrystallineLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.OrdinaryEmbeddings
open nonZeroDivisors
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)
omit [CharZero O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O]
namespace GlobalTheory.OrdLoc.OrdinaryEmbeddings
theorem _root_.solution : GlobalTheory.OrdLoc.IY D U ≤ GlobalTheory.OrdLoc.It D U :=
  Ideal.le_radical.trans (le_sInf fun _ hP => hP.1.1.2)
end GlobalTheory.OrdLoc.OrdinaryEmbeddings
