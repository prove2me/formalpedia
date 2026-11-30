-- Prove2me | Definitions.hex_ed.hex_03.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
-- name    : Development_AbelianVarietyTheory_Definitions_ModuliSpaces_H0IsIffNonemptyLinearEquiv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:39.064391+00:00
-- url     : https://prove2.me/theorems/ed03fb3b-094e-5894-ae9d-489150ff0b75
-- title:
--   H0 Is Iff Nonempty Linear Equiv
-- statement:
--   Definitions and structural lemmas for H0 Is Iff Nonempty Linear Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/H0IsIffNonemptyLinearEquiv.lean

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_27.hex_16.Thm_GlobalTheory_ZV_TorsBasis_pow_eq_one
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
namespace GlobalTheory.ZV
variable {K : Type} [Field K] {X Y : Scheme.{0}}
namespace Example
section Proj
open GlobalTheory.ProjSpace MvPolynomial
end Proj
def gmPts (K : Type) [Field K] : (Out.baseOver (Sp K) ⟶ Gm (Sp K)) ≃* Kˣ :=
  (splitTorusPointsEquiv (Sp K) (ULift ℤ) _).trans <|
    (MulEquiv.monoidHomCongrLeft (AddEquiv.ulift.toMultiplicative)).trans <|
      (zpowersMulHom _).symm.trans
        (Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv)
theorem torsBasis_gm {k : ℕ} [NeZero k] {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ k) :
    TorsBasis (Gm (Sp K)) k ![(gmPts K).symm ζ] := by
  refine ⟨Nat.pos_of_neZero k, fun i => ?_, fun y hy => ?_⟩
  · fin_cases i
    change (gmPts K).symm ζ ^ k = 1
    rw [← map_pow, hζ.pow_eq_one, map_one]
  · have hl : ∀ c : Fin 1 → ZMod k, Out.linComb ![(gmPts K).symm ζ] (fun i => (c i).val) =
        (gmPts K).symm (ζ ^ (c 0).val) := fun c => by simp [Out.linComb]
    have hy' : gmPts K y ∈ rootsOfUnity k K := by
      rw [mem_rootsOfUnity, ← map_pow, hy, map_one]
    obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_mem_rootsOfUnity hy'
    refine ⟨fun _ => (i : ZMod k), ?_, fun c hc => ?_⟩
    · beta_reduce
      rw [hl, ZMod.val_cast_of_lt hi, e, MulEquiv.symm_apply_apply]
    · beta_reduce at hc
      rw [hl, MulEquiv.symm_apply_eq, ← e] at hc
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [← hζ.pow_inj (ZMod.val_lt _) hi hc, ZMod.natCast_zmod_val]
example : TorsBasis (Gm (Sp ℚ)) 2 ![(gmPts ℚ).symm (-1)] :=
  torsBasis_gm (IsPrimitiveRoot.coe_units_iff.1 (IsPrimitiveRoot.neg_one 0 (by decide)))
end Example
end GlobalTheory.ZV
end


