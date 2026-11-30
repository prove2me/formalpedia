-- Prove2me | solution 1 for GlobalTheory.PureType.hermForm_of_isQuadLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:12.931933+00:00
-- url     : https://prove2.me/submissions/9bd7e171-b964-4d2a-bf44-425592464599

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_15.hex_ba.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PrimeSpectrumDualEq
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_5a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomOfLinearScalingHermForm
import Definitions.hex_26.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoPowOfHermFormPullEq
import Definitions.hex_55.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreThetaStatement
import Definitions.hex_de.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PureTypeVectorSpansQuadraticLattice
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_PureTypeVector_hermForm_self_im
import Theorems.hex_a2.hex_7e.Thm_GlobalTheory_PureTypeVector_hermForm_smul_smul
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.PureType
namespace GlobalTheory.PureType
theorem _root_.solution {g : ℕ} (hg : g = 1) {Λ : Submodule ℤ (Fin g → ℂ)} {d : ℕ} (hd : 0 < d) {c : ℂ}
    (hc : c ≠ 0) (hΛ : IsQuadLattice Λ d c) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) {Ef : LinearMap.BilinForm ℤ Λ}
    (hE : ∀ a b : Λ, (Ef a b : ℝ) = (hermForm Hm a b).im) (hb : Function.Surjective Ef) (z w : ℂ) :
    hermForm Hm (fun _ => c * z) (fun _ => c * w) = 2 * z * starRingEnd ℂ w / Real.sqrt d := by
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  set r : ℝ := (hermForm Hm (fun _ => c) (fun _ => c)).re with hr
  have hr0 : 0 < r := hpos _ fun h => hc (congrFun h ⟨0, by omega⟩)
  have hre : hermForm Hm (fun _ => c) (fun _ => c) = (r : ℂ) :=
    Complex.ext (by simp [hr]) (by simp [PureTypeVector.hermForm_self_im hH])
  have key : ∀ z w : ℂ, hermForm Hm (fun _ => c * z) (fun _ => c * w) = z * starRingEnd ℂ w * r := fun z w => by
    rw [← hre, ← PureTypeVector.hermForm_smul_smul]
    congr 1 <;> funext _ <;> simp [mul_comm]
  let e₁ : Λ := ⟨_, (hΛ _).2 ⟨1, 0, rfl⟩⟩
  let e₂ : Λ := ⟨_, (hΛ _).2 ⟨0, 1, rfl⟩⟩
  have hN : ((Ef e₂ e₁ : ℤ) : ℝ) = Real.sqrt d / 2 * r := by
    rw [hE, key]
    simp
  have hN0 : 0 < Ef e₂ e₁ := by
    have : (0 : ℝ) < (Ef e₂ e₁ : ℤ) := by rw [hN]; positivity
    exact_mod_cast this
  have hdvd : ∀ a b : Λ, Ef e₂ e₁ ∣ Ef a b := fun a b => by
    obtain ⟨m, n, ha⟩ := (hΛ _).1 a.2
    obtain ⟨m', n', hb⟩ := (hΛ _).1 b.2
    refine ⟨n * m' - m * n', ?_⟩
    have : ((Ef a b : ℤ) : ℝ) = (Ef e₂ e₁ : ℤ) * (n * m' - m * n') := by
      rw [hN, hE, ha, hb, key]
      simp [map_ofNat]
      ring
    exact_mod_cast this
  let f : Λ →+ ℤ := AddMonoidHom.mk' (fun b => Ef e₂ b / Ef e₂ e₁) fun a b => by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd _ _)]
  obtain ⟨a, ha⟩ := hb f.toIntLinearMap
  have h1 : Ef a e₁ = 1 := by
    rw [ha]
    exact Int.ediv_self hN0.ne'
  have h2 : Ef e₂ e₁ = 1 := Int.eq_one_of_dvd_one hN0.le (h1 ▸ hdvd a e₁)
  rw [h2] at hN
  have h3 : (r : ℂ) = 2 / (Real.sqrt d : ℝ) := by
    have : r = 2 / Real.sqrt d := by
      field_simp
      push_cast at hN
      linarith
    rw [this]
    push_cast
    rfl
  rw [key, h3]
  ring
end GlobalTheory.PureType
