-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.toMap_g0Act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:26.617482+00:00
-- url     : https://prove2.me/submissions/41202963-13e8-4bb4-bab4-972be7806895

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Theorems.hex_1f.hex_f1.Thm_Formalism_IndefR_Eqv_Act_coefExt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (c : CoefA V)
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution (hc : c.Is) {Dm : Type} [AddCommGroup Dm] [Module ℂ Dm] (pr : c.W →ₗ[ℂ] Dm →ₗ[ℂ] ℂ)
    {Q : Subgroup (Bridge.Gf V)} (ch : Q →* ℂˣ) (q : Q) (κ : GA D V) (hκ : κ ∈ GfC V)
    (hκq : (finHom V).rangeRestrict κ = q) (F : Bridge.Gf V → c.W) (v : Dm) (h : GA D V) :
    c.toMap pr (Bridge.g0Act ch q F) v h = ((ch q : ℂˣ) : ℂ)⁻¹ * c.toMap pr F v (h * κ) := by
  have e : c.toMap pr (Bridge.g0Act ch q F) v h =
      pr (c.ρ h⁻¹ ((((ch q)⁻¹ : ℂˣ) : ℂ) • F ((finHom V).rangeRestrict h * q))) v := rfl
  have e2 : c.ρ h⁻¹ ((((ch q)⁻¹ : ℂˣ) : ℂ) • F ((finHom V).rangeRestrict h * q)) =
      (((ch q)⁻¹ : ℂˣ) : ℂ) • c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q)) := LinearMap.map_smul _ _ _
  have e3 : pr ((((ch q)⁻¹ : ℂˣ) : ℂ) • c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q))) =
      (((ch q)⁻¹ : ℂˣ) : ℂ) • pr (c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q))) := LinearMap.map_smul _ _ _
  have e4 : (((ch q)⁻¹ : ℂˣ) : ℂ) = ((ch q : ℂˣ) : ℂ)⁻¹ := Units.val_inv_eq_inv_val (ch q)
  have e5 := coefExt_mul c hc F h κ hκ
  have e6 : c.ext F (h * κ) = c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q)) := hκq ▸ e5
  have s1 : pr (c.ρ h⁻¹ ((((ch q)⁻¹ : ℂˣ) : ℂ) • F ((finHom V).rangeRestrict h * q))) v =
      (((ch q)⁻¹ : ℂˣ) : ℂ) * pr (c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q))) v :=
    (congrArg (fun L : Dm →ₗ[ℂ] ℂ => L v) ((congrArg pr e2).trans e3)).trans (LinearMap.smul_apply _ _ _)
  have s2 : (((ch q)⁻¹ : ℂˣ) : ℂ) * pr (c.ρ h⁻¹ (F ((finHom V).rangeRestrict h * q))) v =
      ((ch q : ℂˣ) : ℂ)⁻¹ * c.toMap pr F v (h * κ) :=
    congrArg₂ (· * ·) e4 (congrArg (fun w => pr w v) e6.symm)
  exact e.trans (s1.trans s2)
end Formalism.IndefR.Eqv.Act
