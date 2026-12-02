-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx3.comm_ops_of
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:49:39.447463+00:00
-- url     : https://prove2.me/submissions/55593b61-a3f9-493e-a7d3-44c10cd1703b

import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
  [NormedAddCommGroup Wq] [NormedSpace ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
theorem _root_.solution (X : ActualOps k r z z' π π') (L0 : PreLevel (Q.Pr (RadSp k r z z' π π')) r)
    (hL0 : IsActualPre X L0) {x y : Module.End ℂ (RadSp k r z z' π π')}
    (hx1 : ∀ l i, Commute x (X.op l i)) (hy1 : ∀ l i, Commute y (X.op l i)) :
    (∀ g ∈ L0.crdOps, Commute (Q.mkP x y) g) ∧
      ((∀ j, Commute x (X.fn j)) → (∀ j, Commute y (X.fn j)) → ∀ g ∈ L0.ops, Commute (Q.mkP x y) g)  := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hG, hGi, _⟩ := hL0
  have hmk : ∀ a b : Module.End ℂ (RadSp k r z z' π π'), Commute x a → Commute y b →
      Commute (Q.mkP x y) (Q.mkP a b) := by
    intro a b ha hb
    refine Prod.ext ?_ ?_
    · exact ha
    · show MulOpposite.op y * MulOpposite.op b = MulOpposite.op b * MulOpposite.op y
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]
      exact congrArg MulOpposite.op hb.symm.eq
  refine ⟨?_, ?_⟩
  · intro g hg
    rcases hg with (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
    · rw [hc l]; exact hmk _ _ (hx1 l 1) (hy1 l 4)
    · rw [hci l]; exact hmk _ _ (hx1 l 2) (hy1 l 5)
    · rw [hcb l]; exact hmk _ _ (hx1 l 4) (hy1 l 1)
    · rw [hcbi l]; exact hmk _ _ (hx1 l 5) (hy1 l 2)
    · rw [hp l]; exact hmk _ _ (hx1 l 0) ((hy1 l 3).neg_right)
    · rw [hpb l]; exact hmk _ _ (hx1 l 3) ((hy1 l 0).neg_right)
  · intro hfx hfy g hg
    rcases hg with (((((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | hS) | ⟨l, rfl⟩) | ⟨l, rfl⟩))
    · rw [hc l]; exact hmk _ _ (hx1 l 1) (hy1 l 4)
    · rw [hci l]; exact hmk _ _ (hx1 l 2) (hy1 l 5)
    · rw [hcb l]; exact hmk _ _ (hx1 l 4) (hy1 l 1)
    · rw [hcbi l]; exact hmk _ _ (hx1 l 5) (hy1 l 2)
    · rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hz]; exact hmk _ _ (hfx 0) (hfy 2)
      · rw [hzi]; exact hmk _ _ (hfx 1) (hfy 3)
      · rw [hzb]; exact hmk _ _ (hfx 2) (hfy 0)
      · rw [hzbi]; exact hmk _ _ (hfx 3) (hfy 1)
      · rw [hG]; exact hmk _ _ (hfx 4) (hfy 4)
      · rw [hGi]; exact hmk _ _ (hfx 5) (hfy 5)
    · rw [hp l]; exact hmk _ _ (hx1 l 0) ((hy1 l 3).neg_right)
    · rw [hpb l]; exact hmk _ _ (hx1 l 3) ((hy1 l 0).neg_right)

