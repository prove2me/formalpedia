-- Prove2me | Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:35:39.014742+00:00
-- url     : https://prove2.me/theorems/34629f67-a9dc-56ad-a5f3-751b44bd2f1e
-- title:
--   Nonempty Finite Normalising
-- statement:
--   Definitions and structural lemmas for Nonempty Finite Normalising, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_d1.hex_17.Thm_GlobalTheory_TauTwist_unitAt_apply
import Theorems.hex_b0.hex_19.Thm_GlobalTheory_TauTwist_val_powGen
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_e0.hex_63.Thm_GlobalTheory_TorusExt_val_eq_of_val_eq
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_bf.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_isGen
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_0f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cubN
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
theorem exists_ratio {F : Type} [Field F] {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {K K' : Type} [Fintype K] [Fintype K']
    {φ : K → (Sp F ⟶ X)} {ε : K → ℤ} {φ' : K' → (Sp F ⟶ X)} {ε' : K' → ℤ} (hF : FormEq φ ε φ' ε')
    {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')} (ht : t.IsGen) (ht' : t'.IsGen) :
    ∃ x : Fˣ, ∀ y J, Good L y J → val t (𝟙 _) y J = unitAt (𝟙 _) y x * val t' (𝟙 _) y J := by
  let y : Sp F := IsLocalRing.closedPoint F
  choose I hI using fun q : Sp F ⟶ X => exists_chart hL (q y)
  refine ⟨(stalkUnits y).symm (val t (𝟙 _) y I * (val t' (𝟙 _) y I)⁻¹), fun y' J hJ => ?_⟩
  obtain rfl : y = y' := Subsingleton.elim (α := PrimeSpectrum F) y y'
  refine (val_eq_of_val_eq hF ht (scaleGen_isGen _ _ ht') hI hJ (Eq.trans ?_ (val_scale _ t' _ hI).symm)).trans
    (val_scale _ t' _ hJ)
  rw [unitAt_apply, gm_unitOn, MulEquiv.apply_symm_apply, inv_mul_cancel_right]
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
section Values
variable {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ
variable (hB : D.TauBimult)
include hB
end Values
variable (D) in

def canφ (y y' : D.X) : Fin 4 → ((𝟙_ (Over (Sp R))).left ⟶ D.P.A.left) :=
  ![(D.c y * D.c y').left, (D.c y).left, (D.c y').left, (1 : 𝟙_ (Over (Sp R)) ⟶ D.P.A).left]
def canε (n : ℕ) : Fin 4 → ℤ := ![-(n ^ 2 : ℕ), (n ^ 2 : ℕ), (n ^ 2 : ℕ), -(n ^ 2 : ℕ)]
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc
theorem exists_canGen (y y' : D.X) : ∃ t : LB.Gen (LB.LinComb D.P.L (canφ D y y') (canε n)), t.IsGen ∧
    ∀ (T : Over (Sp R)) (z : T.left) (J), Good D.P.L z J →
      val t (toUnit T).left z J = cubN (th D z J) n 1 (cP D T y) (cP D T y') ^ n := by
  obtain ⟨t, ht, hv⟩ := exists_cubN D.cub 1 (D.c y) (D.c y') n
  obtain ⟨t', ht', hv'⟩ := exists_gen D.P.isLB (φ' := canφ D y y') (ε' := canε n) (fun U _ h => by
      rw [hc y]
      apply Additive.ofMul.injective
      simp [canφ, canε, Fin.prod_univ_succ, ofMul_mul, ofMul_inv, ofMul_zpow, ofMul_pow]
      module) (GeneratorPullback.powGen D.P.L _ _ t n) (powGen_isGen _ _ _ _ ht n)
  refine ⟨t', ht', fun T z J hJ => (hv' _ _ z J hJ).trans ((val_powGen _ _ _ _ _).trans (congrArg (· ^ n) ?_))⟩
  refine (hv T (toUnit T) z J hJ).trans ?_
  rw [MonObj.comp_one]
  rfl
def canGen (y y' : D.X) : LB.Gen (LB.LinComb D.P.L (canφ D y y') (canε n)) := (exists_canGen hc y y').choose
def canK (y y' : D.X) := LB.pullGen D.P.L _ _ (canGen hc y y') (toUnit (TK R)).left
theorem cPoint_nsmul_eq_one (T : Over (Sp R)) (y : D.X) : cP D T (n • y) = 1 := by
  rw [cPoint_nsmul, cP, ← MonObj.comp_pow, hc, MonObj.comp_one]
theorem exists_tau_const (a b : D.X) : ∃ x : (FractionRing R)ˣ, ∀ y J, Good D.P.L y J →
    val (D.tau (n • a) (n • b)) (𝟙 (TK R).left) y J = unitAt (𝟙 (TK R).left) y x := by
  obtain ⟨x, hx⟩ := exists_ratio (F := FractionRing R) D.P.isLB (φ' := PEmpty.elim) (ε' := PEmpty.elim) (fun U _ h => by
    have a₁ : ∀ w : D.X, ptK (D.c (n • w)) = (1 : TK R ⟶ D.P.A).left := fun w =>
      congrArg (fun q => q.left) (cPoint_nsmul_eq_one hc (TK R) w)
    have a₀ : (toUnit (TK R)).left ≫ eSec D.P.A = (1 : TK R ⟶ D.P.A).left := rfl
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, Sum.elim_inl, Sum.elim_inr, neg_neg, zpow_neg, zpow_one,
      ← nsmul_add, a₁, a₀, Fintype.prod_empty]
    simp) (tau_isGen D (n • a) (n • b)) oneGen_isGen
  exact ⟨x, fun y J hJ => (hx y J hJ).trans ((congrArg₂ (· * ·) rfl (val_one _)).trans (_root_.mul_one _))⟩
def kappa (a b : D.X) : (FractionRing R)ˣ := (exists_tau_const hc a b).choose
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X]
end GlobalTheory.TauTwist


