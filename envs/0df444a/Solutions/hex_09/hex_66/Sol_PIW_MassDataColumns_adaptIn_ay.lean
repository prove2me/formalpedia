-- Prove2me | solution 1 for PIW.MassDataColumns.adaptIn_ay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:39:11.776806+00:00
-- url     : https://prove2.me/submissions/da60692e-263a-46c7-9655-b72f8d072534

import Definitions.hex_b6.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_HAdaptRed
import Definitions.hex_9f.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsAdaptedColumn
import Definitions.hex_a5.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_DotPTPinv
import Theorems.hex_0c.hex_14.Thm_PIW_MassDataColumns_ay_inG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl
  MassDataIdxFrA MassDataIdxAdA MassDataIdxSteps Formalism.FourierDecayAlt.S3
open scoped Matrix TensorProduct
variable {D : D7}
variable (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (P : GL (IdxD D) (FpX X p))
namespace PIW.MassDataColumns
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hL : LatBasis X p θ (reindex₂ X p P)) :
    ∃ o : IdxD D → Fin D.R.k → FpX X p,
      (∀ s i, ¬ IsW s → aV X u p θ s ⬝ᵥ yV X hb u p θ i = ((gOf p : ℕ) : FpX X p) * o s i) ∧
      (∀ s i, o s i ∈ p.1.adicCompletionIntegers X.B.I.F) := by
  have h : ∀ (s : IdxD D) (i : Fin D.R.k), ∃ y : OvA X p,
      ¬ IsW s → aV X u p θ s ⬝ᵥ yV X hb u p θ i = ((gOf p : ℕ) : FpX X p) * (y : FpX X p) := by
    intro s i
    by_cases hs : IsW s
    · exact ⟨0, fun h => absurd hs h⟩
    · obtain ⟨y, hy⟩ := ay_inG X hb u p θ P hθ hL s hs i
      exact ⟨y, fun _ => hy⟩
  choose o ho using h
  exact ⟨fun s i => (o s i : FpX X p), ho, fun s i => (o s i).2⟩
end PIW.MassDataColumns
