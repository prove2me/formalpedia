-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.NFx3.comm_ops_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:04:23.827155+00:00
-- url     : https://prove2.me/submissions/85c09ef0-f8bd-4475-9aba-7ff1ca90f662

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1d.hex_35.Thm_Formalism_FourierDecayAlt_P_NFx3_mkPair_commute
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (X : ActualOps k r z z' π π') (L0 : PreLevel (Q.Pr (RadSp k r z z' π π')) r)
    (hL0 : IsActualPre X L0) {x y : Module.End ℂ (RadSp k r z z' π π')}
    (hx1 : ∀ l i, Commute x (X.op l i)) (hy1 : ∀ l i, Commute y (X.op l i)) :
    (∀ g ∈ L0.crdOps, Commute (Q.mkP x y) g) ∧
      ((∀ j, Commute x (X.fn j)) → (∀ j, Commute y (X.fn j)) → ∀ g ∈ L0.ops, Commute (Q.mkP x y) g) := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hG, hGi, -⟩ := hL0
  refine ⟨fun g hg => ?_, fun hx2 hy2 g hg => ?_⟩
  · simp only [PreLevel.crdOps, Set.mem_union, Set.mem_range] at hg
    rcases hg with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · rw [hc l]; exact mkPair_commute (hx1 l 1) (hy1 l 4)
    · rw [hci l]; exact mkPair_commute (hx1 l 2) (hy1 l 5)
    · rw [hcb l]; exact mkPair_commute (hx1 l 4) (hy1 l 1)
    · rw [hcbi l]; exact mkPair_commute (hx1 l 5) (hy1 l 2)
    · rw [hp l]; exact mkPair_commute (hx1 l 0) (hy1 l 3).neg_right
    · rw [hpb l]; exact mkPair_commute (hx1 l 3) (hy1 l 0).neg_right
  · simp only [PreLevel.ops, PreLevel.fns, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)) |
      ⟨l, rfl⟩) | ⟨l, rfl⟩
    · rw [hc l]; exact mkPair_commute (hx1 l 1) (hy1 l 4)
    · rw [hci l]; exact mkPair_commute (hx1 l 2) (hy1 l 5)
    · rw [hcb l]; exact mkPair_commute (hx1 l 4) (hy1 l 1)
    · rw [hcbi l]; exact mkPair_commute (hx1 l 5) (hy1 l 2)
    · rw [hz]; exact mkPair_commute (hx2 0) (hy2 2)
    · rw [hzi]; exact mkPair_commute (hx2 1) (hy2 3)
    · rw [hzb]; exact mkPair_commute (hx2 2) (hy2 0)
    · rw [hzbi]; exact mkPair_commute (hx2 3) (hy2 1)
    · rw [hG]; exact mkPair_commute (hx2 4) (hy2 4)
    · rw [hGi]; exact mkPair_commute (hx2 5) (hy2 5)
    · rw [hp l]; exact mkPair_commute (hx1 l 0) (hy1 l 3).neg_right
    · rw [hpb l]; exact mkPair_commute (hx1 l 3) (hy1 l 0).neg_right
end Formalism.FourierDecayAlt.P.NFx3
