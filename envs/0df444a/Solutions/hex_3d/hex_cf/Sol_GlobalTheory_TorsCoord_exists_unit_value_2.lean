-- Prove2me | solution 2 for GlobalTheory.TorsCoord.exists_unit_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:50:30.194017+00:00
-- url     : https://prove2.me/submissions/720b4991-6db5-4c7a-83fb-366d54f95064

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRoots
import Theorems.hex_85.hex_26.Thm_GlobalTheory_TorsCoord_isThetaPtOver_pull_of_gen
import Theorems.hex_e8.hex_8c.Thm_GlobalTheory_TorsCoord_eq_zero_of_smul_gen
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_43.hex_54.Thm_GlobalTheory_EmbPull_isGenSec_pullS
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_8b.hex_6f.Thm_GlobalTheory_ThetaCoord_coord_over
import Theorems.hex_89.hex_8e.Thm_GlobalTheory_ThetaCoord_isGenSec_pullS
import Theorems.hex_9f.hex_eb.Thm_GlobalTheory_ThetaCoord_isThetaFamily_pull
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_VVRank_comp_linComb
import Theorems.hex_d3.hex_13.Thm_GlobalTheory_VVRank_pullM_comp
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TorsCoord
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.TorsCoord
theorem _root_.solution (hG : GlobalFnsSt) (hS : SecBaseChangeAnySt) (P : PolAV S) {g m r N N' : ℕ}
    (hN : N = m ^ 2) (hN' : N' = r * m) (ho : Odd N') [IsAffine T.left] [IsAffine T'.left]
    {pt : Fin (2 * g) → (T ⟶ P.A)} (h : ∀ i, pt i ^ (N' ^ 2) = 1) {ze : Γ(T.left, ⊤)ˣ} (hze : ze ^ (N' ^ 2) = 1)
    (hp : ∀ i j, WeilIs P.A P.L (N' ^ 2 : ℕ) (pt i) (pt j) (ze ^ stdSymp g i j))
    {v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ(T.left, ⊤)} (hs : Ideal.span (Set.range v) = ⊤) {V : T.left.Opens}
    (hv : IsThetaPtOver P N' (fun a => overResι V ≫ lab pt a) (fun a => V.ι.appTop.hom (v a)))
    {th t} (hth : IsGenSec P.A P.L 1 th)
    (ht : IsThetaFamily P N m (fun a : Fin (2 * g) → ZMod (N' ^ 2) => lab pt a ^ r ^ 2) th t)
    (k : T' ⟶ overRes V) (j : T' ⟶ T) (hj : k ≫ overResι V = j) (c : Fin (2 * g) → ZMod (N' ^ 2))
    (w : T' ⟶ P.A) (hw : j ≫ lab pt c ^ N' = w)
    (τ : LB.Gen (LB.LinComb P.L (Y := T'.left) (K := Fin 1) (fun _ => w.left) (fun _ => (N : ℤ)))) (hτ : τ.IsGen) :
    ∃ u : Γ(T'.left, ⊤)ˣ, ∀ a, IsValueAt P.A P.L N (pullS P.A N j (t a)) w τ
      (u * j.left.appTop.hom ((ze ^ thetaCoordExp m r a c : Γ(T.left, ⊤)ˣ) * v (thetaCoordIdx m r a c))) := by
  have := P.isAb.comm
  have hL := P.isLB
  have hg := EmbPull.isGenSec_pullS P hS j hth
  have el : ∀ a : Fin (2 * g) → ZMod (N' ^ 2), j ≫ lab pt a = lab (fun i => j ≫ pt i) a := fun a =>
    comp_linComb j _ _
  have H : IsThetaPtOver P N' (lab (fun i => j ≫ pt i)) (fun a => j.left.appTop.hom (v a)) := by
    have := isThetaPtOver_pull_of_gen P hv k fun th' hth' s => by
      obtain ⟨ρ, hρ⟩ := hth' (pullS P.A 1 (overResι V) th)
      obtain ⟨ρ', hρ'⟩ := hg s
      have e₁ : pullM P.A P.L 1 (overResι V) (SecM.ofSec P.A th) = ρ • SecM.ofSec P.A th' := Subtype.ext (funext hρ)
      have e₂ : SecM.ofSec P.A s = ρ' • pullM P.A P.L 1 j (SecM.ofSec P.A th) := Subtype.ext (funext hρ')
      rw [← hj, ← pullM_comp _ hL, e₁, LinearMap.map_smulₛₗ, ← mul_smul] at e₂
      exact ⟨_, fun i => congrArg (fun q => q.1 i) e₂⟩
    convert this using 2 with a a
    · rw [← Category.assoc, hj, el]
    · exact (congrArg (fun q => q.left.appTop.hom (v a)) hj).symm
  have hs' : Ideal.span (Set.range fun a => j.left.appTop.hom (v a)) = ⊤ := by
    have := congrArg (Ideal.map j.left.appTop.hom) hs
    rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
  obtain ⟨th', hth', H'⟩ := coord_over hG P hN hN' ho (pt := fun i => j ≫ pt i)
    (fun i => by rw [← MonObj.comp_pow, h, MonObj.comp_one])
    (ze := Units.map (j.left.appTop.hom : Γ(T.left, ⊤) →* Γ(T'.left, ⊤)) ze) (by rw [← map_pow, hze, map_one])
    (fun a b => by rw [← map_zpow]; exact weilIs_pull hG P.isAb hL j (hp a b)) H
  obtain ⟨ρ, hρ⟩ := hth' (pullS P.A 1 j th)
  obtain ⟨ρ', hρ'⟩ := hg th'
  have e₁ : SecM.ofSec P.A (pullS P.A 1 j th) = ρ • SecM.ofSec P.A th' := Subtype.ext (funext hρ)
  have e₂ : SecM.ofSec P.A th' = ρ' • SecM.ofSec P.A (pullS P.A 1 j th) := Subtype.ext (funext hρ')
  have hu : IsUnit ρ := IsUnit.of_mul_eq_one ρ' (sub_eq_zero.1 (eq_zero_of_smul_gen P H hs' hg
    (by rw [sub_smul, one_smul, mul_smul, ← e₂, ← e₁, sub_self])))
  obtain rfl : lab (fun i => j ≫ pt i) c ^ N' = w := by rw [← hw, MonObj.comp_pow, el]
  have ht' := isThetaFamily_pull ht j
  simp only [MonObj.comp_pow, el] at ht'
  obtain ⟨u, hu'⟩ := H' _ _ ρ e₁ ht' c τ hτ
  refine ⟨hu.unit * u, fun a => ?_⟩
  convert hu' a using 1
  rw [map_mul, ← _root_.mul_assoc, ← map_pow]
  rfl
end GlobalTheory.TorsCoord
