-- Prove2me | solution 1 for GlobalTheory.SecDim.lineBundle_global_sections_functionField_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:47:18.636967+00:00
-- url     : https://prove2.me/submissions/2a7eaae6-5429-4dee-8b7e-36cc83cc8e8f

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Theorems.hex_8d.hex_37.Thm_GlobalTheory_SecDim_resG_constHom
import Theorems.hex_77.hex_51.Thm_GlobalTheory_SecDim_sum_f
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
namespace GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
private theorem sum_constHom_smul_sec_apply (p : X ⟶ Sp K) (M : LB X) {r : ℕ} (s : Fin r → M.Sec) (a : Fin r → K)
    (j : M.ι) :
    (letI := secModule p M; ∑ i, a i • s i).f j = ∑ i, constFn p _ (a i) * (s i).f j := by
  let _ : Module K M.Sec := secModule p M
  rw [sum_f]
  refine Finset.sum_congr rfl fun i _ => ?_
  show resG X le_top (constHom p (a i)) * (s i).f j = _
  rw [resG_constHom]
end GlobalTheory.SecDim
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.SecDim
variable {K : Type} [Field K] {X Y : Scheme.{0}}
namespace GlobalTheory.SecDim
theorem _root_.solution (p : X ⟶ Sp K) (M : LB X) (r : ℕ) :
    SectionsHaveFiniteDimension p M r ↔ letI := secModule p M; Nonempty ((Fin r → K) ≃ₗ[K] M.Sec) := by
  let _ : Module K M.Sec := secModule p M
  constructor
  · rintro ⟨s, hs⟩
    let Φ : (Fin r → K) →ₗ[K] M.Sec :=
      { toFun := fun a => ∑ i, a i • s i
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hΦ : Function.Bijective Φ := by
      constructor
      · intro a b hab
        obtain ⟨c, -, hc⟩ := hs (Φ a)
        have ha : ∀ j, (Φ a).f j = ∑ i, constFn p _ (a i) * (s i).f j := fun j => sum_constHom_smul_sec_apply p M s a j
        have hb : ∀ j, (Φ a).f j = ∑ i, constFn p _ (b i) * (s i).f j := fun j => by
          rw [hab]; exact sum_constHom_smul_sec_apply p M s b j
        exact (hc a ha).trans (hc b hb).symm
      · intro t
        obtain ⟨a, ha, -⟩ := hs t
        exact ⟨a, DVR.SecOps.sec_ext fun j => (sum_constHom_smul_sec_apply p M s a j).trans (ha j).symm⟩
    exact ⟨LinearEquiv.ofBijective Φ hΦ⟩
  · rintro ⟨e⟩
    set s : Fin r → M.Sec := fun i => e (fun j => if i = j then 1 else 0) with hs_def
    have key : ∀ a : Fin r → K, e a = ∑ i, a i • s i := fun a =>
      LinearMap.pi_apply_eq_sum_univ (e : (Fin r → K) →ₗ[K] M.Sec) a
    refine ⟨s, fun t => ⟨e.symm t, fun j => ?_, fun a ha => ?_⟩⟩
    · have h1 : (∑ i, e.symm t i • s i) = t := (key (e.symm t)).symm.trans (e.apply_symm_apply t)
      exact (congrArg (fun x : M.Sec => x.f j) h1).symm.trans (sum_constHom_smul_sec_apply p M s (e.symm t) j)
    · have h2 : e a = t := DVR.SecOps.sec_ext fun j => by
        rw [key a]; exact (sum_constHom_smul_sec_apply p M s a j).trans (ha j).symm
      rw [← h2, e.symm_apply_apply]
end GlobalTheory.SecDim
