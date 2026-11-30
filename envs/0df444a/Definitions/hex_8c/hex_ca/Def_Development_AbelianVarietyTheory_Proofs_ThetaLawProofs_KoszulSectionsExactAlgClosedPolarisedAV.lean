-- Prove2me | Definitions.hex_8c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAV
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T23:37:53.633999+00:00
-- url     : https://prove2.me/theorems/8cca8c84-1239-5491-a611-6cdf3e6a5813
-- title:
--   Koszul Sections Exact Alg Closed Polarised AV
-- statement:
--   Definitions and structural lemmas for Koszul Sections Exact Alg Closed Polarised AV, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/KoszulSectionsExactAlgClosedPolarisedAV.lean

import Mathlib
import Definitions.hex_25.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemSpanOfForallGermMemSpan
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsMaximalOfFinitePrimes
import Definitions.hex_3a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulExactOfRegular
import Definitions.hex_d9.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CubeCutRegularSequence
import Definitions.hex_75.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RingKrullDimLocalizationQuotientLe
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
noncomputable section
namespace GlobalTheory.KosField
variable {X : Scheme.{0}} {L : LB X} {n l l' : ℤ} {V W : X.Opens}
def sf (s : LB.Sec (pw L n)) (k : L.ι) : Γ(X, L.U k) := s.f k
def co (x : SecOn (pw L l) V) (k : L.ι) : Γ(X, V ⊓ L.U k) := GlobalTheory.LB.coord x k
theorem co_ext {x y : SecOn (pw L l) V} (h : ∀ k, co x k = co y k) : x = y := GlobalTheory.LB.sec_ext h
theorem co_add (x y : SecOn (pw L l) V) (k : L.ι) : co (x + y) k = co x k + co y k := rfl
theorem co_restrict (h : W ≤ V) (x : SecOn (pw L l) V) (k : L.ι) :
    co (SecOn.restrict _ h x) k = rs X (inf_le_inf_right _ h) (co x k) := rfl
theorem co_compat (x : SecOn (pw L l) V) (i j : L.ι) {O : X.Opens} (hi : O ≤ V ⊓ L.U i) (hj : O ≤ V ⊓ L.U j)
    (hij : O ≤ L.U i ⊓ L.U j) :
    rs X hi (co x i) = rs X hij (L.g i j ^ l).val * rs X hj (co x j) :=
  SecOn.compat x i j hi hj hij
theorem sf_compat (s : LB.Sec (pw L n)) (i j : L.ι) {O : X.Opens} (hi : O ≤ L.U i) (hj : O ≤ L.U j)
    (hij : O ≤ L.U i ⊓ L.U j) :
    rs X hi (sf s i) = rs X hij (L.g i j ^ n).val * rs X hj (sf s j) :=
  GlobalTheory.LB.sec_rel s i j hi hj hij
def pwMk (l : ℤ) (y : ∀ k : L.ι, Γ(X, V ⊓ L.U k))
    (hy : ∀ (i j : L.ι) (O : X.Opens) (hi : O ≤ V ⊓ L.U i) (hj : O ≤ V ⊓ L.U j) (hij : O ≤ L.U i ⊓ L.U j),
      rs X hi (y i) = rs X hij (L.g i j ^ l).val * rs X hj (y j)) : SecOn (pw L l) V :=
  GlobalTheory.LB.mkSec (L := pw L l) y fun i j => hy i j _ _ _ _
theorem co_pwMk (y : ∀ k : L.ι, Γ(X, V ⊓ L.U k)) (hy) (k : L.ι) : co (pwMk l y hy) k = y k := rfl
def mulEq (s : LB.Sec (pw L n)) (h : l' = l + n) (V : X.Opens) :
    SecOn (pw L l) V →ₗ[Γ(X, V)] SecOn (pw L l') V where
  toFun x := pwMk l' (fun k => rs X inf_le_right (sf s k) * co x k) fun i j O hi hj hij => by
    rw [map_mul, map_mul, rs_rs, rs_rs, co_compat x i j hi hj hij,
      sf_compat s i j _ (hij.trans inf_le_right) hij, h, zpow_add, Units.val_mul, map_mul]
    ring
  map_add' x y := co_ext fun k => by simp only [co_pwMk, co_add, mul_add]
  map_smul' a x := co_ext fun k => mul_left_comm _ _ _
def mulPw (s : LB.Sec (pw L n)) (l l' : ℤ) (V : X.Opens) :
    SecOn (pw L l) V →ₗ[Γ(X, V)] SecOn (pw L l') V :=
  if h : l' = l + n then mulEq s h V else 0
theorem co_mulPw (s : LB.Sec (pw L n)) (h : l' = l + n) (x : SecOn (pw L l) V) (k : L.ι) :
    co (mulPw s l l' V x) k = rs X inf_le_right (sf s k) * co x k := by
  rw [mulPw, dif_pos h]; rfl
theorem mulPw_restrict (s : LB.Sec (pw L n)) (h : W ≤ V) (x : SecOn (pw L l) V) :
    mulPw s l l' W (SecOn.restrict _ h x) = SecOn.restrict _ h (mulPw s l l' V x) := by
  by_cases e : l' = l + n
  · exact co_ext fun k => by simp only [co_mulPw s e, co_restrict, map_mul, rs_rs]
  · simp only [mulPw, dif_neg e, LinearMap.zero_apply, map_zero]
def ch (hL : L.IsLB) (l : ℤ) (k : L.ι) (h : V ≤ L.U k) : SecOn (pw L l) V ≃ₗ[Γ(X, V)] Γ(X, V) :=
  SecOn.chart (isLB_pw hL l) k h
variable {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {κ : Type} (D : κ → X.Opens)
def mulCube (s : LB.Sec (pw L n)) (l l' : ℤ) : secCube f (pw L l) D ⟶ secCube f (pw L l') D :=
  secCubeMap f D (mulPw s l l') (mulPw_restrict s)
def zI {J : Type} (s : J → LB.Sec (pw L n)) (y : X) (k : L.ι) : Ideal (X.presheaf.stalk y) :=
  Ideal.span (Set.range fun i => gs (𝟙 X) y (L.U k) (sf (s i) k))
end GlobalTheory.KosField
namespace GlobalTheory
end GlobalTheory


