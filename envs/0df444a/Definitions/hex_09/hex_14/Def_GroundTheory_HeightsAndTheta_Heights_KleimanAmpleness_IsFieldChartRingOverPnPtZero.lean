-- Prove2me | Definitions.hex_09.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldChartRingOverPnPtZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:07:16.160669+00:00
-- url     : https://prove2.me/theorems/091421bc-944d-5adb-a9bc-54c738f8176e
-- title:
--   Is Field Chart Ring Over Pn Pt Zero
-- statement:
--   Definitions and structural lemmas for Is Field Chart Ring Over Pn Pt Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsFieldChartRingOverPnPtZero.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver cechHc quotPart)
def CechPointVanish.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω),
    (∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → IsField (chartRingOver F y c)) →
    ∀ β : K → ℤ, Subsingleton (cechHc ι (quotPart F (mIdealOver F y)) β 1)
theorem isField_chartRingOver_pnPt_zero (F : Type) [Field F] (c : ∀ k, IndefiniteRowSideFullHecke.Kleiman2.pnIdx 0 k) :
    IsField (chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0) c) := by
  have hbot : chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0) c = ⊥ := by
    refine eq_bot_iff.mpr (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨u, i⟩, rfl⟩
    have hi : c u = i := Fin.ext (by omega)
    simp only [hi]
    rw [div_self (IndefiniteRowSideFullHecke.Kleiman2.pnPt_ne_zero F 0 _)]
    exact one_mem _
  rw [hbot]
  exact (Algebra.botEquiv F (IndefiniteRowSideFullHecke.Kleiman2.pnField F 0)).toMulEquiv.isField (Field.toIsField F)
example (F : Type) [Field F] (h : CechPointVanish.Statement) :=
  h F Unit (IndefiniteRowSideFullHecke.Kleiman2.pnIdx 0) (IndefiniteRowSideFullHecke.Kleiman2.pnField F 0) (IndefiniteRowSideFullHecke.Kleiman2.pnPt F 0)
    (fun c _ => isField_chartRingOver_pnPt_zero F c) 0
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


