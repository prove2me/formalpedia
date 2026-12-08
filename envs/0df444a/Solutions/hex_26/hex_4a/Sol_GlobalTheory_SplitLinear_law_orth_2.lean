-- Prove2me | solution 2 for GlobalTheory.SplitLinear.law_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T06:39:02.917743+00:00
-- url     : https://prove2.me/submissions/4187ff93-15df-45e4-b16b-b9e0c3c948b2

import Mathlib
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitLinearModelNorm
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitSupportedUnitaryComponent
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNsmulActO
import Definitions.hex_02.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitChartUniformiserAndResidueCard
import Definitions.hex_19.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelativeLatticeVolumeOfDetValuation
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_e4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexMatrixLattice
import Definitions.hex_fb.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmEqSumLattice
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Theorems.hex_9b.hex_19.Thm_GlobalTheory_SplitLinear_law_sum
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_cc.hex_2d.Thm_GlobalTheory_PlaceModelSum_mul_sum_orth
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_48.hex_85.Thm_P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitLinear
open GlobalTheory.IndefiniteRowSideFullHecke.SplitLinearModelNorm GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke GlobalTheory.ThetaMove GlobalTheory.VecInv
open GlobalTheory.AdelicLatMove (mt_mul mt_one)
variable {D : D7} {S T : HSp D}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
variable {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} {a : AE D} {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)}
variable {χS χT : (AE D)ˣ →* Circle}
variable {ψ : AddChar (AF D.host.F) ℂ} {f₀ : WO S T → ℂ}
namespace GlobalTheory.SplitLinear
theorem _root_.solution (hW : IsWeilDatumO ψ S T χS χT om) (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT)
    (ho : GlobalTheory.PlaceModelSum.IsOrthSum a) (hc : a * cA D a = 0) (hf : IsThetaFunO ψ S T f₀)
    (hv : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f₀) {c : ℂ} (hc0 : c ≠ 0)
    (hTm : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) c f₀ Tm) {g : GA D S} {h : GA D T}
    (hg : SuppAt a S g) (hh : SuppAt a T h) {x y : (AE D)ˣ} (hx : IsDetAt a S g x) (hy : IsDetAt a T h y) :
    Law om a (latO S T ΛS ΛT fun _ => True) Tm g h (fac S T χS χT x y) := by
  have hTm' : IsPlaceModel ψ (symplO S T) (heisO ψ S T) a (latO S T ΛS ΛT fun _ => True) 1 f₀ (c • Tm) :=
    ⟨fun Φ hΦ x hx => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hTm.trans Φ hΦ x hx, heisO_smul'],
      fun Φ hΦ x hx => by rw [LinearMap.smul_apply, LinearMap.smul_apply, hTm.modul Φ hΦ x hx, heisO_smul'],
      by rw [one_smul, LinearMap.smul_apply, ← map_smul, hTm.vac]⟩
  have ha := ho.idem
  have hinf := ho.infPart_eq
  obtain ⟨ι, P, es, h1, h2, rfl⟩ := ho
  have h3 : ∀ i ∈ P, ∀ j ∈ P, es i * cA D (es j) = 0 := fun i hi j hj => by
    rw [← GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hi, ← GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hj, RingHom.map_mul,
      mul_mul_mul_comm, hc, mul_zero]
  intro Φ hΦ
  have := law_sum hW hS hT ha hinf hc hf hv hTm' es P h1 h2 h3
    (fun i hi => (mul_comm _ _).trans (GlobalTheory.PlaceModelSum.mul_sum_orth h1 h2 hi)) g h hg hh x y hx hy Φ hΦ
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_comm] at this
  exact smul_right_injective _ hc0 this
end GlobalTheory.SplitLinear
