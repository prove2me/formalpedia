-- Prove2me | solution 1 for GlobalTheory.ReframeClauses.intRebase_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:37:00.161471+00:00
-- url     : https://prove2.me/submissions/818b6ab7-70ea-42bc-ac80-7424b9e8e7c3

import Mathlib
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
import Definitions.hex_f1.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReFrameIffReframeIntegral
import Theorems.hex_6f.hex_b4.Thm_GlobalTheory_ReframeClauses_sClause_iff
import Theorems.hex_0f.hex_c8.Thm_GlobalTheory_ReframeClauses_isUnit_of_genScal
import Theorems.hex_34.hex_bf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneralizedScalarsNumberField_genScal_existsUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ReframeClauses
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open IsDedekindDomain
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open Formalism.L2.PjFree (FrBaseChg ReFrame XoNumPt TanLin SClause IntRebase)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)
namespace GlobalTheory.ReframeClauses
theorem _root_.solution : IntRebase Xo c ↔ LieRebase Xo c := by
  constructor
  · intro h T io y M
    let _ := io.toAlgebra
    obtain ⟨y', -, hx, hu, -⟩ := h T io y y.1 rfl (fun τ => (M τ).1.transpose) fun τ => by
      rw [Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).1 (M τ).isUnit
    exact ⟨y', hx, fun τ i => hu τ i⟩
  · intro h T io
    let _ := io.toAlgebra
    intro y z hz k hk
    have hk' : ∀ τ, IsUnit (k τ).transpose := fun τ =>
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [Matrix.det_transpose]; exact hk τ)
    obtain ⟨y', hx, hu⟩ := h T io y fun τ => (hk' τ).unit
    obtain ⟨a, ha, -⟩ := genScal_existsUnique z y'.1 (hx.trans hz.symm)
    exact ⟨y', (isUnit_of_genScal ha).unit, hx.trans hz.symm, fun τ i => hu τ i, (sClause_iff _ _ _).2 ha⟩
end GlobalTheory.ReframeClauses
