-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.mY_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:00:08.762843+00:00
-- url     : https://prove2.me/submissions/d37675d8-3b5a-4626-8164-df715206202e

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied
import Theorems.hex_10.hex_bd.Thm_GlobalTheory_MeasTupleEq_localIndex_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedMeasureTuples Formalism.UG.P
open GlobalTheory GlobalTheory.MeasTupleEq
variable {D : D7} {X : ThetaX D}
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution {T : ThetaTied D X} (h : MeasFactor T) {μ : D.what₂.Tup} (hμ : (ramPlaces T μ).Nonempty) :
    X.mY μ 1 ≠ 1 := by
  obtain ⟨S, hS, hm⟩ := h μ
  obtain ⟨v, hv⟩ := hμ
  have h2 := D.R.two_le_m
  have hr : 0 < D.R.r := by unfold Ranks.r; omega
  have ht : 0 < 1 * D.R.t := by have := D.R.rank_add_five_le; omega
  rw [hm 1 (by omega), ← Nat.cast_prod, Ne, Nat.cast_eq_one, Finset.prod_eq_one_iff]
  intro hall
  exact localIndex_ne_one v hr ht (hall v (Finset.mem_coe.1 (hS.symm.subset hv)))
end GlobalTheory.MeasTupleEq
