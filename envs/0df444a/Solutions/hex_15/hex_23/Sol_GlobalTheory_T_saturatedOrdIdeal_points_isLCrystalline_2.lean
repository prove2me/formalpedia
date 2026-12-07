-- Prove2me | solution 2 for GlobalTheory.T.saturatedOrdIdeal_points_isLCrystalline
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:56:36.287363+00:00
-- url     : https://prove2.me/submissions/e7613af3-b845-4f57-a5ee-6558cd0bf534

import Mathlib
import Definitions.hex_ba.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdIdealPointsIsLCrystalline
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_c6.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdIdealPointsIsLCrystallineStatement
import Theorems.hex_3a.hex_f0.Thm_GlobalTheory_OrdLoc_ptsCr_IY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ), GlobalTheory.OrdLoc.PtsCr D U (GlobalTheory.OrdLoc.IY D U) := by
  first
  | exact (fun hh1 => (GlobalTheory.OrdLoc.ptsCr_IY hh1))
  | (intros; exact (fun hh1 => (GlobalTheory.OrdLoc.ptsCr_IY hh1)))
  | (apply GlobalTheory.OrdLoc.ptsCr_IY <;> first | assumption | infer_instance)
