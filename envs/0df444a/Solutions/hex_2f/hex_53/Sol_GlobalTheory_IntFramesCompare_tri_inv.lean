-- Prove2me | solution 1 for GlobalTheory.IntFramesCompare.tri_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:06:56.622386+00:00
-- url     : https://prove2.me/submissions/02acc9c3-ea66-4053-9bf6-4db45c840449

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFrames
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
import Theorems.hex_f1.hex_0f.Thm_GlobalTheory_IntFramesCompare_comb_inv
import Theorems.hex_e8.hex_e5.Thm_GlobalTheory_Reg_BorelGroupoid_lower_mul_diag
import Theorems.hex_d2.hex_97.Thm_GlobalTheory_Reg_BorelGroupoid_lower_of_mul_eq_one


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
open GlobalTheory GlobalTheory.IntFramesCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFrames GlobalTheory.Reg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {S : Type} [Field S] {x : Sp S ⟶ Xo.X} {m : ℕ} {u v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)}
namespace GlobalTheory.IntFramesCompare
theorem _root_.solution (hu : ∀ i, IsTanAt x (u i)) (hv : ∀ i, IsTanAt x (v i))
    (h : ∀ i, ∃ cf : Fin m → S, cf i ≠ 0 ∧ (∀ j, i < j → cf j = 0) ∧ IsCombAt x v cf (u i)) :
    ∃ N : Matrix (Fin m) (Fin m) S, IsUnit N.det ∧
      ∀ i, N i i ≠ 0 ∧ (∀ j, i < j → N i j = 0) ∧ IsCombAt x u (N i) (v i) := by
  choose M hd hz hc using h
  let M' : Matrix (Fin m) (Fin m) S := Matrix.of M
  have hdet : IsUnit M'.det := by
    rw [Matrix.det_of_lowerTriangular M' (fun i j hij => hz i j hij), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
  have hNM : M'⁻¹ * M' = 1 := Matrix.nonsing_inv_mul _ hdet
  have hz' := BorelGroupoid.lower_of_mul_eq_one M' M'⁻¹ hz hNM
  refine ⟨M'⁻¹, Matrix.isUnit_det_of_right_inverse hNM, fun i => ⟨fun h0 => ?_, hz' i, comb_inv hu hv M' _ hNM hc i⟩⟩
  have h2 := BorelGroupoid.lower_mul_diag M'⁻¹ M' hz' hz i
  rw [hNM, Matrix.one_apply_eq, h0, zero_mul] at h2
  exact one_ne_zero h2
end GlobalTheory.IntFramesCompare
