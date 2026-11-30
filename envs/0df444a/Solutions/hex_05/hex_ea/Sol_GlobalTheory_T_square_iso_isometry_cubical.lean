-- Prove2me | solution 1 for GlobalTheory.T.square_iso_isometry_cubical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:58.715769+00:00
-- url     : https://prove2.me/submissions/ff0bcddc-38b2-4fa2-af3a-5049cd322274

import Mathlib
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_34.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubicalStatement
import Theorems.hex_61.hex_e8.Thm_GlobalTheory_SqIsoIsom_sqIso_isometry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r → InducesPolarisation B τ (stdLat g) j → ∀ n : ℤ, ∀ h φ, IsCubicalMetric B τ j r h → IsSquareIso B τ j r n φ → IsIsometry B (fun P => h (mulN n P)) (fun P => h P ^ (n.natAbs ^ 2)) φ := by
  first | exact @GlobalTheory.SqIsoIsom.sqIso_isometry | exact GlobalTheory.SqIsoIsom.sqIso_isometry | (intros; apply GlobalTheory.SqIsoIsom.sqIso_isometry <;> assumption)
end _root_.GlobalTheory.T
