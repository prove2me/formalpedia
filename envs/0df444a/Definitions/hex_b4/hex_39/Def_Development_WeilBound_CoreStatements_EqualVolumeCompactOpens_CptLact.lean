-- Prove2me | Definitions.hex_b4.hex_39.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CptLact
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:56.525133+00:00
-- url     : https://prove2.me/theorems/b4394337-ea09-522f-99aa-16ba37250f54
-- title:
--   Cpt Lact
-- statement:
--   Definitions and structural lemmas for Cpt Lact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/CptLact.lean

import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasPf
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Theorems.hex_d7.hex_90.Thm_P2M_PositivityTheory_EqVol_lact_one__305f9670bb6a
import Theorems.hex_ac.hex_1b.Thm_PositivityTheory_EqVol_lact_mul
import Theorems.hex_16.hex_5b.Thm_PositivityTheory_EqVol_lact_rmul
import Theorems.hex_d3.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cont_lact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
  ReciprocityTheory.L2DbarEstimates
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
def BFr (X : Data E r) : Type := Frame X.Ψ r
instance (X : Data E r) : MeasurableSpace (BFr X) where
  MeasurableSet' S := MeasurableSet (α := Frame X.Ψ r) S ∧ ∀ x, ∀ b ∈ Bor X.Ψ r, rmul x b ∈ S ↔ x ∈ S
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl S h := ⟨h.1.compl, fun x b hb => not_congr (h.2 x b hb)⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun x b hb =>
    Set.mem_iUnion.trans ((exists_congr fun i => (h i).2 x b hb).trans Set.mem_iUnion.symm)⟩
instance (X : Data E r) : MulAction (uGrp (ccH E) X.Gm) (BFr X) where
  smul γ x := lact γ.1 x
  one_smul := lact_one'
  mul_smul a b x := lact_mul a.1 b.1 x
instance (X : Data E r) : MeasurableConstSMul (uGrp (ccH E) X.Gm) (BFr X) where
  measurable_const_smul γ := fun S hS => ⟨(KU.cont_lact X γ.1).measurable hS.1, fun x b hb => by
    show lact γ.1 (rmul x b) ∈ S ↔ lact γ.1 x ∈ S
    rw [lact_rmul]
    exact hS.2 _ b hb⟩
def muB (X : Data E r) (x0 : Frame X.Ψ r) : Measure (BFr X) := Measure.map (β := BFr X) (cpt X x0) (muF X x0)
end PositivityTheory.EqVol


