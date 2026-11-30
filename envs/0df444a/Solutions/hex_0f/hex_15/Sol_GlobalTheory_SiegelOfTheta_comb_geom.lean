-- Prove2me | solution 1 for GlobalTheory.SiegelOfTheta.comb_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:50:59.866262+00:00
-- url     : https://prove2.me/submissions/75406914-a358-4f6e-9ebb-bbf1d3f47a94

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChange
import Theorems.hex_3f.hex_03.Thm_GlobalTheory_SiegelOfTheta_prod_val
import Theorems.hex_67.hex_f8.Thm_GlobalTheory_SiegelOfTheta_weilIs_bilin
import Theorems.hex_97.hex_c5.Thm_GlobalTheory_SiegelOfTheta_map_unitS
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelOfTheta
open GlobalTheory.CechPic
variable {o : Type} [CommRing o] {S : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
namespace GlobalTheory.SiegelOfTheta
theorem _root_.solution (hG : Out.GlobalFnsSt) (t : TObj g k J b s) [IsCommMonObj t.A] (hk : 1 ≤ k) {K : Type} [Field K]
    [IsAlgClosed K] (x : Sp K ⟶ S) (β : o →+* K) (h : x ≫ s = spMap β) (q : Fin (2 * g) → (Over.mk x ⟶ t.A))
    (hq : ∀ i, q i = (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S) ≫ t.pt i) :
    (∀ a : Fin (2 * g) → ℤ, ∏ i, q i ^ a i = 1 ↔ ∃ c, a = k • c) ∧
    (∀ y : Over.mk x ⟶ t.A, y ^ k = 1 → ∃ a : Fin (2 * g) → ℤ, ∏ i, q i ^ a i = y) ∧
    ∀ a c : Fin (2 * g) → ℤ, Out.WeilIs t.A t.L k (∏ i, q i ^ a i) (∏ i, q i ^ c i)
      (unitOn (Units.map β.toMonoidHom b.ζ) ^ ∑ i, ∑ j, a i * c j * Out.stdSymp g i j) := by
  have : NeZero k := ⟨by omega⟩
  have tor : ∀ i, q i ^ k = 1 := fun i => by rw [hq, ← MonObj.comp_pow, t.torsion, MonObj.comp_one]
  have bij : ∀ y : Over.mk x ⟶ t.A, y ^ k = 1 → ∃! c : Ix g k, (List.ofFn fun i => q i ^ (c i).val).prod = y := by
    obtain rfl := funext hq
    exact t.bij K x
  refine ⟨fun a => ⟨fun ha => ?_, ?_⟩, fun y hy => ?_, fun a c => ?_⟩
  · have e := (bij 1 (one_pow k)).unique (y₁ := fun i => (a i : ZMod k)) (y₂ := 0)
      ((prod_val q tor a).trans ha) (by simp)
    choose c hc using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) k).1 (congrFun e i)
    exact ⟨c, funext fun i => by simpa using hc i⟩
  · rintro ⟨c, rfl⟩
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, zpow_mul, zpow_natCast, tor, one_zpow]
  · obtain ⟨c, hc, -⟩ := bij y hy
    refine ⟨fun i => (c i).val, ?_⟩
    rw [← hc, List.prod_ofFn]
    simp only [zpow_natCast]
  · have hz : unitOn (Units.map β.toMonoidHom b.ζ) ^ k = 1 := by
      have : Units.map β.toMonoidHom b.ζ ^ k = 1 := Units.ext (b.prim K β).pow_eq_one
      unfold unitOn
      rw [← map_pow, this, map_one]
    refine @weilIs_bilin _ hG t.pol ‹_› k hk (Over.mk x) _ hz _ _ q tor _ (fun i j => ?_) a c
    have H := CommPairing.weilIs_pull hG t.ab t.isLB (Over.homMk x (by simp) : Over.mk x ⟶ Out.baseOver S)
      (t.pairing i j)
    rw [← hq, ← hq, map_zpow] at H
    rw [← map_unitS x β h]
    exact H
end GlobalTheory.SiegelOfTheta
