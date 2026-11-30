-- Prove2me | solution 1 for GlobalTheory.LieEigen.exists_basis_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:26:57.61413+00:00
-- url     : https://prove2.me/submissions/a891790c-a99f-4382-b552-2da52571fc5e

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_1a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ReductionSurjectiveOfIsNilpotent
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LieEigen
open EigenSplit
namespace GlobalTheory.LieEigen
theorem _root_.solution {R k : Type} [CommRing R] [Field k] {n g : ℕ} (f : R →+* k)
    (x : Fin g → Fin n → R) (b : Module.Basis (Fin g) k (Fin n → k)) (hb : ∀ i, b i = f ∘ x i) :
    ∃ r, f r ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (f' : R →+* R'), IsUnit (f' r) →
      ∃ b' : Module.Basis (Fin g) R' (Fin n → R'), ∀ i, b' i = f' ∘ x i := by
  obtain rfl : n = g := by simpa using Module.finrank_eq_card_basis b
  have h : ∀ (R' : Type) [CommRing R'] (f' : R →+* R'),
      (Pi.basisFun R' (Fin n)).det (fun i => f' ∘ x i) = f' (Matrix.of x).det := fun R' _ f' => by
    rw [Pi.basisFun_det_apply, RingHom.map_det]
    rfl
  refine ⟨(Matrix.of x).det, ?_, fun R' _ f' hu => ?_⟩
  · rw [← h, ← funext hb]
    exact ((Pi.basisFun k (Fin n)).isUnit_det b).ne_zero
  · rw [← h] at hu
    obtain ⟨h1, h2⟩ := (Module.Basis.is_basis_iff_det _).2 hu
    exact ⟨Module.Basis.mk h1 h2.ge, fun i => by simp⟩
end GlobalTheory.LieEigen
