-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.comm_ops_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T23:31:56.304162+00:00
-- url     : https://prove2.me/submissions/8e839ccd-7c7f-4533-8ceb-b6fe6035fd4d

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1d.hex_35.Thm_Formalism_FourierDecayAlt_P_NFx3_mkPair_commute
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

theorem solution (X : ActualOps k r z z' π π') (L0 : PreLevel (Q.Pr (RadSp k r z z' π π')) r)
    (hL0 : IsActualPre X L0) {x y : Module.End ℂ (RadSp k r z z' π π')}
    (hx1 : ∀ l i, Commute x (X.op l i)) (hy1 : ∀ l i, Commute y (X.op l i)) :
    (∀ g ∈ L0.crdOps, Commute (Q.mkP x y) g) ∧
      ((∀ j, Commute x (X.fn j)) → (∀ j, Commute y (X.fn j)) → ∀ g ∈ L0.ops, Commute (Q.mkP x y) g) := by
--EXTRA--
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hζ, hζi, hζb, hζbi, hGG, hGGi, -⟩ := hL0
  have A : ∀ l i i', Commute (Q.mkP x y) (Q.mkP (X.op l i) (X.op l i')) := fun l i i' =>
    Formalism.FourierDecayAlt.P.NFx3.mkPair_commute (hx1 l i) (hy1 l i')
  have An : ∀ l i i', Commute (Q.mkP x y) (Q.mkP (X.op l i) (-X.op l i')) := fun l i i' =>
    Formalism.FourierDecayAlt.P.NFx3.mkPair_commute (hx1 l i) (hy1 l i').neg_right
  have hcrd : ∀ g ∈ L0.crdOps, Commute (Q.mkP x y) g := by
    intro g hg
    simp only [PreLevel.crdOps, Set.mem_union, Set.mem_range] at hg
    rcases hg with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · rw [hc l]; exact A l _ _
    · rw [hci l]; exact A l _ _
    · rw [hcb l]; exact A l _ _
    · rw [hcbi l]; exact A l _ _
    · rw [hp l]; exact An l _ _
    · rw [hpb l]; exact An l _ _
  refine ⟨hcrd, fun hx2 hy2 => ?_⟩
  have F : ∀ j j', Commute (Q.mkP x y) (Q.mkP (X.fn j) (X.fn j')) := fun j j' =>
    Formalism.FourierDecayAlt.P.NFx3.mkPair_commute (hx2 j) (hy2 j')
  intro g hg
  simp only [PreLevel.ops, PreLevel.fns, Set.mem_union, Set.mem_range, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hg
  rcases hg with ((((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | h) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · rw [hc l]; exact A l _ _
  · rw [hci l]; exact A l _ _
  · rw [hcb l]; exact A l _ _
  · rw [hcbi l]; exact A l _ _
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hζ]; exact F _ _
    · rw [hζi]; exact F _ _
    · rw [hζb]; exact F _ _
    · rw [hζbi]; exact F _ _
    · rw [hGG]; exact F _ _
    · rw [hGGi]; exact F _ _
  · rw [hp l]; exact An l _ _
  · rw [hpb l]; exact An l _ _

