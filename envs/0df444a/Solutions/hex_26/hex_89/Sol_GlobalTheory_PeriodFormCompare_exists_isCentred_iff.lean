-- Prove2me | solution 1 for GlobalTheory.PeriodFormCompare.exists_isCentred_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:58:31.154124+00:00
-- url     : https://prove2.me/submissions/a6b3c688-9649-47a8-a81c-f7fb9d7d64f3

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneratorValues
open GlobalTheory GlobalTheory.PeriodFormCompare
variable {R : Type} [CommRing R] [IsDomain R]
variable [IsLocalRing R] {C : Type} [NormedField C]
variable {φ : FractionRing R →+* C}
namespace GlobalTheory.PeriodFormCompare
theorem _root_.solution (f : R →+* C) :
    (∃ φ : FractionRing R →+* C, IsCentred φ ∧ φ.comp (algebraMap R (FractionRing R)) = f) ↔
      Function.Injective f ∧ (∀ r, ‖f r‖ ≤ 1) ∧ ∀ r ∈ maximalIdeal R, ‖f r‖ < 1 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨φ.injective.comp (IsFractionRing.injective R _), hφ.le_one, hφ.lt_one⟩
  · rintro ⟨hi, h1, h2⟩
    refine ⟨IsFractionRing.lift hi, ⟨fun r => ?_, fun r hr => ?_⟩, RingHom.ext fun r => ?_⟩
    · rw [IsFractionRing.lift_algebraMap]; exact h1 r
    · rw [IsFractionRing.lift_algebraMap]; exact h2 r hr
    · exact IsFractionRing.lift_algebraMap hi r
end GlobalTheory.PeriodFormCompare
