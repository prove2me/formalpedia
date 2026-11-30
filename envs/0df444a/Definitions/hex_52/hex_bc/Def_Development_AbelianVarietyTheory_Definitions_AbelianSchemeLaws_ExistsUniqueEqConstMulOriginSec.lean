-- Prove2me | Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
-- name    : Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:53:35.451109+00:00
-- url     : https://prove2.me/theorems/52bcb5d6-3763-5140-a69a-b761759cd208
-- title:
--   Exists Unique Eq Const Mul Origin Sec
-- statement:
--   Definitions and structural lemmas for Exists Unique Eq Const Mul Origin Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulOriginSec.lean

import Mathlib
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_54.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_SpecMapAwayFnEquivAwayChart
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_34.hex_ab.Thm_GlobalTheory_Cartier_IsRegularFn_of_dvd
import Theorems.hex_ca.hex_c9.Thm_GlobalTheory_Cartier_IsRegularFn_of_isUnit
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_12.hex_73.Thm_GlobalTheory_Cartier_isRegularFn_iff_germ
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_90.hex_8c.Thm_GlobalTheory_WeierstrassCurve_basicOpen_ratioOn
import Theorems.hex_42.hex_8f.Thm_GlobalTheory_WeierstrassCurve_isRegularFn_ratio_one_two
import Theorems.hex_03.hex_6a.Thm_GlobalTheory_WeierstrassCurve_isUnit_ratioOn
import Theorems.hex_df.hex_6f.Thm_GlobalTheory_WeierstrassCurve_mapHom_app_constOn
import Theorems.hex_98.hex_97.Thm_GlobalTheory_WeierstrassCurve_mapHom_app_ratioOn
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_58.hex_0d.Thm_GlobalTheory_WeierstrassCurve_ratioOn_mul_ratioOn
import Theorems.hex_45.hex_d9.Thm_GlobalTheory_WeierstrassCurve_resG_ratioOn
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus RelAmple powOver)
open GlobalTheory.TangentOrigin GlobalTheory.LBGerm
namespace GlobalTheory
namespace LB
variable {X Y : Scheme.{0}} {U₀ U₁ : X.Opens} (u : Γ(X, U₀ ⊓ U₁)ˣ)
def twoChartFn (a : Γ(X, U₀)) (b : Γ(X, U₁)) : ∀ i, Γ(X, (twoChart U₀ U₁ u).U i)
  | true => a
  | false => b
theorem twoChartFn_compat (n : ℕ) {a : Γ(X, U₀)} {b : Γ(X, U₁)}
    (h : resG X inf_le_left a = (u : Γ(X, U₀ ⊓ U₁)) ^ n * resG X inf_le_right b) (i j : Bool) :
    resG X (inf_le_left : (twoChart U₀ U₁ u).U i ⊓ (twoChart U₀ U₁ u).U j ≤ _) (twoChartFn u a b i) =
      ((twoChart U₀ U₁ u).g i j).val ^ n * resG X inf_le_right (twoChartFn u a b j) := by
  rcases i with _ | _ <;> rcases j with _ | _
  · exact ((congrArg (· * _) (one_pow n)).trans (one_mul _)).symm
  · have l : U₁ ⊓ U₀ ≤ U₀ ⊓ U₁ := le_inf inf_le_right inf_le_left
    have e := congrArg (resG X l) h
    simp only [map_mul, map_pow, resG_resG] at e
    change resG X (inf_le_left : U₁ ⊓ U₀ ≤ U₁) b = ((res l u)⁻¹).val ^ n *
      resG X (inf_le_right : U₁ ⊓ U₀ ≤ U₀) a
    rw [e, ← val_res, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  · exact h
  · exact ((congrArg (· * _) (one_pow n)).trans (one_mul _)).symm
def twoChartSec (a : Γ(X, U₀)) (b : Γ(X, U₁))
    (h : resG X inf_le_left a = (u : Γ(X, U₀ ⊓ U₁)) * resG X inf_le_right b) :
    (twoChart U₀ U₁ u).Sec where
  f := twoChartFn u a b
  compat i j := (twoChartFn_compat u 1 (by rwa [pow_one]) i j).trans (by rw [pow_one])
theorem wchart_le_const (L : LB X) (φ : Y ⟶ X) (n : ℕ) (k : Fin (n + 1) → L.ι) :
    LB.wchart L (fun _ : Fin (n + 1) => φ) k ≤
      LB.wchart L (fun _ : Fin (n + 1) => φ) k ⊓ LB.wchart L (fun _ : Fin (n + 1) => φ) fun _ => k 0 :=
  le_inf le_rfl fun _ hy => Set.mem_iInter.2 fun _ => Set.mem_iInter.1 hy 0
def finPowSec {L : LB X} (hL : L.IsLB) {n : ℕ} (s : (lbPow L (n + 1)).Sec) (φ : Y ⟶ X) :
    (LB.LinComb L (K := Fin (n + 1)) (fun _ => φ) (fun _ => 1)).Sec :=
  secOfGerm (fun k => (res (wchart_le_const L φ n k)
      ((LB.LinComb L (K := Fin (n + 1)) (fun _ => φ) (fun _ => 1)).g k fun _ => k 0)).val *
      (φ.appLE _ _ (LB.wchart_le L (fun _ : Fin (n + 1) => φ) k 0)).hom (powSecFn s (k 0)))
    fun y k k' hk hk' => by
      have hM := LB.isLB_linComb hL (K := Fin (n + 1)) (fun _ => φ) (fun _ => 1)
      have h₀ := (wchart_le_const L φ n k hk).2
      have h₀' := (wchart_le_const L φ n k' hk').2
      have hy : φ y ∈ L.U (k 0) ⊓ L.U (k' 0) := ⟨Set.mem_iInter.1 hk 0, Set.mem_iInter.1 hk' 0⟩
      have e := congrArg (gs φ y _) (powSecFn_compat s (k 0) (k' 0))
      rw [gs_res _ y _ hy, gs_mul _ y _ hy, gs_res _ y _ hy, gs_pow _ y _ hy, gs_unit _ y _ hy] at e
      have e₀ := gm_linComb L (fun _ : Fin (n + 1) => φ) (fun _ => 1) (𝟙 Y) y _ _ h₀ h₀'
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_one, Category.id_comp] at e₀
      have c₁ := gm_cocycle hM (𝟙 Y) y hk h₀ h₀'
      have c₂ := gm_cocycle hM (𝟙 Y) y hk hk' h₀'
      have v : ∀ (k : Fin (n + 1) → L.ι) (hk : y ∈ LB.wchart L (fun _ : Fin (n + 1) => φ) k),
          gs (𝟙 Y) y _ ((res (wchart_le_const L φ n k)
            ((LB.LinComb L (K := Fin (n + 1)) (fun _ => φ) (fun _ => 1)).g k fun _ => k 0)).val *
            (φ.appLE _ _ (LB.wchart_le L (fun _ : Fin (n + 1) => φ) k 0)).hom (powSecFn s (k 0))) =
          (gm (𝟙 Y) y _
            ((LB.LinComb L (K := Fin (n + 1)) (fun _ => φ) (fun _ => 1)).g k fun _ => k 0)).val *
            gs φ y _ (powSecFn s (k 0)) := fun k hk =>
        (gs_mul _ y _ hk _ _).trans (congrArg₂ (· * ·) ((gs_unit _ y _ hk _).trans
          (congrArg Units.val (gm_res _ y _ hk _)))
          ((gs_appLE φ _ _ _ (𝟙 Y) y hk _).trans (by rw [Category.id_comp])))
      refine (v k hk).trans (Eq.trans ?_ (congrArg (_ * ·) (v k' hk')).symm)
      rw [e, ← Units.val_pow_eq_pow_val, ← e₀, ← mul_assoc, ← mul_assoc]
      exact congrArg (· * _) (congrArg Units.val (c₁.trans c₂.symm))
end LB
namespace WeierstrassCurve
open LB
variable {R : Type} [CommRing R] (W : WeierstrassCurve R)
def originCofactor (U : (scheme W).Opens) (hU : U ≤ coordOpen W 1) : Γ(scheme W, U) :=
  1 + constOn W U W.a₁ * ratioOn W U 1 hU 0 + constOn W U W.a₃ * ratioOn W U 1 hU 2
    - constOn W U W.a₂ * ratioOn W U 1 hU 0 ^ 2
    - constOn W U W.a₄ * ratioOn W U 1 hU 0 * ratioOn W U 1 hU 2
    - constOn W U W.a₆ * ratioOn W U 1 hU 2 ^ 2
section
variable {W} {U V : (scheme W).Opens}
theorem resG_originCofactor (hU : U ≤ coordOpen W 1) (h : V ≤ U) :
    resG _ h (originCofactor W U hU) = originCofactor W V (h.trans hU) := by
  simp only [originCofactor, map_add, map_sub, map_mul, map_pow, map_one, resG_constOn,
    resG_ratioOn]
theorem ratioOn_mul_originCofactor (hU : U ≤ coordOpen W 1) :
    ratioOn W U 1 hU 2 * originCofactor W U hU = ratioOn W U 1 hU 0 ^ 3 := by
  have h := (WeierstrassCurve.Projective.equation_iff _).1 (equation_ratioOn hU)
  simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, ratioOn_self] at h
  rw [originCofactor]
  linear_combination h
end
def originOpen : (scheme W).Opens := (scheme W).basicOpen (originCofactor W (coordOpen W 1) le_rfl)
theorem originOpen_le : originOpen W ≤ coordOpen W 1 := (scheme W).basicOpen_le _
variable {W} in

theorem isUnit_originCofactor {U : (scheme W).Opens} (h : U ≤ originOpen W) :
    IsUnit (originCofactor W U (h.trans (originOpen_le W))) := by
  have : IsUnit (resG _ (originOpen_le W) (originCofactor W (coordOpen W 1) le_rfl)) :=
    (scheme W).toRingedSpace.isUnit_res_basicOpen _
  have := this.map (resG _ h)
  rwa [resG_originCofactor, resG_originCofactor] at this
theorem originOpen_sup_coordOpen_two : originOpen W ⊔ coordOpen W 2 = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  rcases (coordOpen_one_sup_coordOpen_two W).ge (Set.mem_univ x) with hx | hx
  swap
  · exact Or.inr hx
  have key : ∀ {S : Type} [CommRing S] [IsLocalRing S] (z w u a b : S), w * u = z ^ 3 →
      u + (z * a + w * b) = 1 → IsUnit u ∨ IsUnit w := by
    intro S _ _ z w u a b h₁ h₂
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one h₂ with h | h
    · exact Or.inl h
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h with h | h
    · exact Or.inl (isUnit_of_mul_isUnit_right (h₁ ▸ (isUnit_of_mul_isUnit_left h).pow 3))
    · exact Or.inr (isUnit_of_mul_isUnit_left h)
  let γ := ((scheme W).presheaf.germ (coordOpen W 1) x hx).hom
  rcases key (γ (ratio W 1 0)) (γ (ratio W 1 2)) (γ (originCofactor W _ le_rfl))
    (γ (constOn W _ W.a₂ * ratio W 1 0 + constOn W _ W.a₄ * ratio W 1 2 - constOn W _ W.a₁))
    (γ (constOn W _ W.a₆ * ratio W 1 2 - constOn W _ W.a₃))
    (by rw [← map_mul, ratioOn_mul_originCofactor, map_pow])
    (by rw [← map_mul, ← map_mul, ← map_add, ← map_add, ← map_one γ, originCofactor]
        congr 1
        ring) with h | h
  · exact Or.inl (((scheme W).mem_basicOpen _ x hx).2 h)
  · exact Or.inr ((basicOpen_ratioOn le_rfl).le (((scheme W).mem_basicOpen _ x hx).2 h)).2
abbrev originParam : Γ(scheme W, originOpen W) := ratioOn W (originOpen W) 1 (originOpen_le W) 0
variable {W} in

theorem isUnit_ratioOn_one_zero {U : (scheme W).Opens} (h₀ : U ≤ originOpen W)
    (h₁ : U ≤ coordOpen W 2) : IsUnit (ratioOn W U 1 (h₀.trans (originOpen_le W)) 0) := by
  rw [← isUnit_pow_iff three_ne_zero, ← ratioOn_mul_originCofactor]
  exact (isUnit_ratioOn _ h₁).mul (isUnit_originCofactor h₀)
theorem isRegularFn_originParam : Cartier.IsRegularFn (originParam W) := by
  have h := ((isRegularFn_ratio_one_two W).resG (originOpen_le W)).mul
    (.of_isUnit (isUnit_originCofactor (le_refl (originOpen W))))
  rw [resG_ratioOn, ratioOn_mul_originCofactor] at h
  exact h.of_dvd (dvd_pow_self _ three_ne_zero)
def originUnit : Γ(scheme W, originOpen W ⊓ coordOpen W 2)ˣ :=
  (isUnit_ratioOn_one_zero inf_le_left inf_le_right).unit
@[simp] theorem val_originUnit : (originUnit W : Γ(scheme W, originOpen W ⊓ coordOpen W 2)) =
    ratioOn W _ 1 (inf_le_left.trans (originOpen_le W)) 0 := rfl
def originLB : LB (scheme W) := twoChart (originOpen W) (coordOpen W 2) (originUnit W)
@[simp] theorem originLB_U_true : (originLB W).U true = originOpen W := rfl
@[simp] theorem originLB_U_false : (originLB W).U false = coordOpen W 2 := rfl
@[simp] theorem originLB_g_true_false : (originLB W).g true false = originUnit W := rfl
theorem originLB_isLB : (originLB W).IsLB := twoChart_isLB (originOpen_sup_coordOpen_two W) _
def originSecMk (f₀ : Γ(scheme W, originOpen W)) (f₁ : Γ(scheme W, coordOpen W 2))
    (h : resG _ inf_le_left f₀ = (originUnit W : Γ(scheme W, originOpen W ⊓ coordOpen W 2)) *
      resG _ inf_le_right f₁) : (originLB W).Sec :=
  twoChartSec (originUnit W) f₀ f₁ h
def originSec : (originLB W).Sec :=
  originSecMk W (originParam W) 1 (by rw [map_one, mul_one]; rfl)
@[simp] theorem originSec_f_true : (originSec W).f true = originParam W := rfl
@[simp] theorem originSec_f_false : (originSec W).f false = (1 : Γ(scheme W, coordOpen W 2)) := rfl
theorem isRegularSec_originSec : Cartier.IsRegularSec (originSec W)
  | true => isRegularFn_originParam W
  | false => .of_isUnit isUnit_one
theorem zero_preimage_originOpen : zero W ⁻¹ᵁ originOpen W = ⊤ := by
  refine top_le_iff.1 fun p _ => ?_
  rcases (originOpen_sup_coordOpen_two W).ge (Set.mem_univ (zero W p)) with h | h
  · exact h
  · exact absurd ((zero_preimage_coordOpen_two W).le h) id
abbrev originValue : Γ(scheme W, originOpen W) →+* R :=
  evalPt (zero W) (originOpen W) (zero_preimage_originOpen W).ge
def originDivisor : EffCartierData (scheme W) :=
  .ofSec (originLB_isLB W) (originSec W) (isRegularSec_originSec W)
def coordFn (j : Fin 3) : ∀ i, Γ(scheme W, (originLB W).U i) :=
  twoChartFn (originUnit W)
    (originCofactor W _ (originOpen_le W) * ratioOn W _ 1 (originOpen_le W) j) (ratio W 2 j)
theorem coordFn_overlap (j : Fin 3) :
    resG _ (inf_le_left : originOpen W ⊓ coordOpen W 2 ≤ _)
        (originCofactor W _ (originOpen_le W) * ratioOn W _ 1 (originOpen_le W) j) =
      (originUnit W : Γ(scheme W, originOpen W ⊓ coordOpen W 2)) ^ 3 *
        resG _ inf_le_right (ratio W 2 j) := by
  rw [map_mul, resG_originCofactor, resG_ratioOn, resG_ratioOn, val_originUnit,
    ← ratioOn_mul_originCofactor, mul_right_comm, ratioOn_mul_ratioOn, mul_comm]
theorem coordFn_compat (j : Fin 3) (i k : (originLB W).ι) :
    resG _ (inf_le_left : (originLB W).U i ⊓ (originLB W).U k ≤ _) (coordFn W j i) =
      ((originLB W).g i k).val ^ 3 * resG _ inf_le_right (coordFn W j k) :=
  twoChartFn_compat (originUnit W) 3 (coordFn_overlap W j) i k
def coordSec (j : Fin 3) : (lbPow (originLB W) 3).Sec :=
  powSecMk 3 (coordFn W j) (coordFn_compat W j)
@[simp] theorem powSecFn_coordSec (j : Fin 3) (i : (originLB W).ι) :
    powSecFn (coordSec W j) i = coordFn W j i :=
  (resG_resG _ _ _).trans (resG_self _ _)
section BaseChange
variable {R' : Type} [CommRing R'] {W' : WeierstrassCurve R'} (f : R →+* R') (h : W.map f = W')
theorem mapHom_app_originCofactor {U : (scheme W).Opens} (hU : U ≤ coordOpen W 1) :
    ((mapHom W f h).app U).hom (originCofactor W U hU) = originCofactor W' (mapHom W f h ⁻¹ᵁ U)
      (((mapHom W f h).preimage_mono hU).trans (mapHom_preimage_coordOpen W f h 1).le) := by
  simp only [originCofactor, map_add, map_sub, map_mul, map_pow, map_one, mapHom_app_constOn,
    mapHom_app_ratioOn]
  subst h
  rfl
theorem mapHom_preimage_originOpen : mapHom W f h ⁻¹ᵁ originOpen W = originOpen W' := by
  have e := mapHom_preimage_coordOpen W f h 1
  have e₁ := mapHom_app_originCofactor W f h le_rfl
  rw [← resG_originCofactor le_rfl e.le] at e₁
  refine (Scheme.preimage_basicOpen _ _).trans ((congrArg (scheme W').basicOpen e₁).trans
    (((scheme W').basicOpen_res _ (homOfLE e.le).op).trans ?_))
  exact inf_eq_right.2 ((originOpen_le W').trans e.ge)
theorem mapHom_preimage_originLB_U : ∀ i : Bool,
    mapHom W f h ⁻¹ᵁ (originLB W).U i = (originLB W').U i
  | true => mapHom_preimage_originOpen W f h
  | false => mapHom_preimage_coordOpen W f h 2
theorem mapHom_app_originSec : ∀ i : Bool,
    ((mapHom W f h).app ((originLB W).U i)).hom ((originSec W).f i) =
      resG _ (mapHom_preimage_originLB_U W f h i).le ((originSec W').f i)
  | true => mapHom_app_ratioOn W f h (originOpen_le W) 0
  | false => (map_one _).trans (map_one _).symm
theorem gs_mapHom_originSec (i : Bool) (y : scheme W') (hy : y ∈ (originLB W').U i) :
    gs (mapHom W f h) y _ ((originSec W).f i) = gs (𝟙 _) y _ ((originSec W').f i) := by
  have hy' := (mapHom_preimage_originLB_U W f h i).ge hy
  have := gs_pull (𝟙 _) (mapHom W f h) y _ hy' ((originSec W).f i)
  rw [Category.id_comp, mapHom_app_originSec] at this
  exact this.symm.trans (gs_res (𝟙 _) y _ hy' _)
def chartPullOriginLB : ChartPull (originLB W') (originLB W) (mapHom W f h) where
  idx i := i
  le i := (mapHom_preimage_originLB_U W f h i).ge
  g y i j hi hj := by
    have hi' := (mapHom_preimage_originLB_U W f h i).ge hi
    have hj' := (mapHom_preimage_originLB_U W f h j).ge hj
    have e₁ := gs_compat (originSec W') (𝟙 _) y hi hj
    have e₂ := gs_compat (originSec W) (mapHom W f h) y hi' hj'
    rw [gs_mapHom_originSec W f h i y hi, gs_mapHom_originSec W f h j y hj, e₁] at e₂
    have hr := Cartier.isRegularFn_iff_germ.1 (isRegularSec_originSec W' j) y hj
    refine Units.ext ((mul_cancel_right_mem_nonZeroDivisors ?_).1 e₂)
    rw [gs_eq (𝟙 _) y _ hj]
    exact hr
end BaseChange
example (s : (originLB W).Sec) :
    resG _ (inf_le_left : originOpen W ⊓ coordOpen W 2 ≤ _) (s.f true) =
      ratioOn W _ 1 (inf_le_left.trans (originOpen_le W)) 0 * resG _ inf_le_right (s.f false) :=
  s.compat true false
example : (originUnit W : Γ(scheme W, originOpen W ⊓ coordOpen W 2)) *
    resG _ inf_le_right (affineFnEquiv W (affineY W)) =
      resG _ inf_le_right (affineFnEquiv W (affineX W)) := by
  rw [affineFnEquiv_affineX, affineFnEquiv_affineY, mul_comm]
  exact ratioOn_mul_ratioOn inf_le_right (inf_le_left.trans (originOpen_le W))
example (hP : IsUnimodularSol ((⟨0, 0, 1, -1, 0⟩ : WeierstrassCurve ℚ).map (RingHom.id ℚ)) ![2, -5, 8])
    (h : ⊤ ≤ ptHom _ _ _ hP ⁻¹ᵁ coordOpen _ 1) :
    evalPt (ptHom _ _ _ hP) _ h (originCofactor _ _ le_rfl) = 1 / 25 := by
  have h₀ := evalPt_ptHom_ratioOn_mul _ _ hP le_rfl h 0
  have h₂ := evalPt_ptHom_ratioOn_mul _ _ hP le_rfl h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val, Matrix.cons_val_one] at h₀ h₂
  simp only [originCofactor, map_add, map_sub, map_mul, map_pow, map_one, map_zero, map_neg]
  rw [eq_div_of_mul_eq (by norm_num) h₀, eq_div_of_mul_eq (by norm_num) h₂]
  norm_num
end WeierstrassCurve
end GlobalTheory


