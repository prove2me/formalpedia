-- Prove2me | solution 1 for GlobalTheory.FrameGen.exists_gen_of_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:10:21.240289+00:00
-- url     : https://prove2.me/submissions/9860c4b6-56f4-4005-8190-02aaad94026e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_cc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenOfFrames
import Theorems.hex_6f.hex_e9.Thm_GlobalTheory_FrameGen_exists_lift
import Theorems.hex_82.hex_0d.Thm_GlobalTheory_FrameGen_exists_chart_local
import Theorems.hex_b8.hex_c4.Thm_GlobalTheory_FrameGen_card_eq
import Theorems.hex_a4.hex_74.Thm_GlobalTheory_FrameGen_exists_gl
import Theorems.hex_7e.hex_be.Thm_GlobalTheory_FrameGen_trait_det
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_FrameGen_exists_gen_chart
import Theorems.hex_82.hex_5b.Thm_GlobalTheory_FrameGen_unit_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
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
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FrameGen
variable {Z : Scheme.{0}} (G : Over Z) (L : LB G.left) (N : ℕ)
variable {G L N}
namespace GlobalTheory.FrameGen
theorem _root_.solution : ∀ (Z : Scheme.{0}) (G : Over Z) [GrpObj G] (L : LB G.left), L.IsLB → ∀ (N : ℕ) (Am : AmpFrames G L N) (AA : LB Z), ∀ hA : AA = Am.A, ∀ (R : Type) [CommRing R] [IsDomain R] (x : Sp (FractionRing R) ⟶ Z), Set.range x ⊆ abLocus G → ∀ (θ : LB.Sec (LPow G L ((1 : ℕ) : ℤ) (Over.mk x))) (n : ℕ) (f : Fin n → LB.Sec (LPow G L (N : ℤ) (Over.mk x))), IsFrame G L 1 x (fun _ : Fin 1 => θ) → IsFrame G L N x f → BasisAlong G L 1 (𝟙 _) (fun _ : Fin 1 => θ) → BasisAlong G L N (𝟙 _) f → CharZero R → ∃ e : LB.Gen (AA.pull x), e.IsGen ∧ ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W], CDvr W → ∀ (φ : R →+* W) (gam : FractionRing R →+* FractionRing W), (∀ r, gam (algebraMap R _ r) = algebraMap W _ (φ r)) → ∀ χ : Sp W ⟶ Z, spMap gam ≫ x = jK W ≫ χ → ∃ e' : LB.Gen (AA.pull χ), e'.IsGen ∧ ∀ z J, Good AA z J → val (L := AA) (φ := fun _ : PUnit => x) (ε := fun _ => 1) e (spMap gam) z J = val (L := AA) (φ := fun _ : PUnit => χ) (ε := fun _ => 1) e' (jK W) z J := by
  intro Z G _ L hL N Am AA hA R _ _ x hx θ n f hθ hf bθ bf hR
  subst hA
  have tθ : ∀ i, TraitBasis G L 1 (Am.A.U i) (fun _ : Fin 1 => Am.th i) := fun i W _ _ _ hW χ h => (Am.trait i W hW χ h).1
  have tb : ∀ i, TraitBasis G L N (Am.A.U i) (Am.b i) := fun i W _ _ _ hW χ h => (Am.trait i W hW χ h).2
  obtain ⟨i, hi⟩ := exists_chart_local Am.isLB x
  obtain ⟨xi⟩ := exists_lift x _ hi
  obtain rfl : n = Am.n := card_eq hL (tb i) hx hf bf xi
  obtain ⟨C, hC⟩ := exists_gl hL (tθ i) hx hθ bθ xi
  obtain ⟨M, hM⟩ := exists_gl hL (tb i) hx hf bf xi
  obtain ⟨e, he, ve⟩ := exists_gen_chart Am.isLB x i hi
    (Matrix.GeneralLinearGroup.det C ^ Am.r * Matrix.GeneralLinearGroup.det M ^ Am.s)
  refine ⟨e, he, fun W _ _ _ hW φ gam hg χ h => ?_⟩
  obtain ⟨j, hj⟩ := exists_chart_local Am.isLB χ
  obtain ⟨χj⟩ := exists_lift χ _ hj
  have hxj : ∀ t, x t ∈ Am.A.U j := fun t => by
    let s : Sp (FractionRing W) := IsLocalRing.closedPoint _
    have e₁ : t = spMap gam s := Subsingleton.elim (α := PrimeSpectrum (FractionRing R)) _ _
    have e₂ : (spMap gam ≫ x) s ∈ Am.A.U j := by rw [h]; exact hj _
    rw [e₁]; exact e₂
  obtain ⟨xj⟩ := exists_lift x _ hxj
  obtain ⟨C', hC'⟩ := exists_gl hL (tθ j) hx hθ bθ xj
  obtain ⟨M', hM'⟩ := exists_gl hL (tb j) hx hf bf xj
  obtain ⟨u, hu⟩ := trait_det hL (tθ j) hx hθ hC' hW φ gam hg h χj
  obtain ⟨w, hw⟩ := trait_det hL (tb j) hx hf hM' hW φ gam hg h χj
  obtain ⟨e', he', ve'⟩ := exists_gen_chart Am.isLB χ j hj (u ^ Am.r * w ^ Am.s)
  refine ⟨e', he', fun z J hJ => ?_⟩
  rw [ve _ _ z J hJ, ve' _ _ z J hJ, unit_trans hL Am bθ bf hi hxj hC hC' hM hM', ← _root_.mul_assoc,
    gm_cocycle Am.isLB (spMap gam ≫ x) z (hJ _) (hi _) (hxj _), h]
  simp only [map_mul, map_zpow, hu, hw]
end GlobalTheory.FrameGen
