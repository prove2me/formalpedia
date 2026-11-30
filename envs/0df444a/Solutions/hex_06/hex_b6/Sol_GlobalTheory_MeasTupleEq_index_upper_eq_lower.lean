-- Prove2me | solution 1 for GlobalTheory.MeasTupleEq.index_upper_eq_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:46:05.979464+00:00
-- url     : https://prove2.me/submissions/718ca1b0-21ad-4d9f-858a-effe920705d5

import Mathlib
import Definitions.hex_1d.hex_b6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedMY
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnramifiedMeasureTuples
import Definitions.hex_b9.hex_79.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsEmptyPlacesReferenceTuple
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MyTiedNotMeasTupleTied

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
namespace GlobalTheory.MeasTupleEq
theorem _root_.solution (k : Type) [Field k] [Fintype k] (r d : ℕ) :
    (parahoric (⊥ : Ideal k) r d).index = (tjcosets_par (𝔽 := k) (r + d) r).index := by
  classical
  have hc : Nat.card (parahoric (⊥ : Ideal k) r d) = Nat.card (tjcosets_par (𝔽 := k) (r + d) r) :=
    Nat.card_congr
      { toFun := fun g => ⟨glT g.1, fun a b ha hb => Ideal.mem_bot.1 (g.2 b a hb ha)⟩
        invFun := fun g => ⟨glT g.1, fun a b ha hb => Ideal.mem_bot.2 (g.2 b a hb ha)⟩
        left_inv := fun g => Subtype.ext (Units.ext rfl)
        right_inv := fun g => Subtype.ext (Units.ext rfl) }
  have h1 := (parahoric (⊥ : Ideal k) r d).index_mul_card
  have h2 := (tjcosets_par (𝔽 := k) (r + d) r).index_mul_card
  rw [hc, ← h2] at h1
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
end GlobalTheory.MeasTupleEq
