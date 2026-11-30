-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Kill.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:34:55.326775+00:00
-- url     : https://prove2.me/submissions/f59417b8-1a4c-4577-91ad-cce48cf48f66

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Definitions.hex_66.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiplicationByPFactorsFrobeniusStatement
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Definitions.hex_ac.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowerSeriesPowPFrobeniusStatement
import Definitions.hex_a3.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaKernelDerivativeVanishes
import Theorems.hex_5f.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Kill_noConst_0x
import Theorems.hex_6d.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Kill_d_zero_pt
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_DerivEndo_cc_ev
import Theorems.hex_1a.hex_8f.Thm_GlobalTheory_DerivEndo_germPointsNoConstantTerm_first_zero
import Theorems.hex_85.hex_1a.Thm_PositivityTheory_HtPt_Ca_cc_ev
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_36.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_ev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Kill
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.DerivEndo
variable {R : Type} [CommRing R] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Kill
theorem _root_.solution (G : FGLaw R d) (w : Fin d → PS R 1 d)
    (h : ∀ j, ∑ k, w k * ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) (G.F k)) = 0) (k : Fin d) :
    w k = 0 := by
  classical
  let A : Matrix (Fin d) (Fin d) (PS R 1 d) :=
    fun k j => ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) (G.F k))
  have hA : A.map constantCoeff = 1 := by
    ext k j
    change constantCoeff (ev (n := 1) ![pt R d 0, 0] (pderiv R ((1 : Fin 2), j) (G.F k))) = _
    rw [GlobalTheory.DerivEndo.cc_ev germPointsNoConstantTerm_first_zero, ← GlobalTheory.DerivEndo.cc_ev noConst_0x, ← d_zero_pt, G.unit k]
    by_cases hk : k = j
    · subst hk
      simp
    · rw [pderiv_X_of_ne (by simpa using hk), Matrix.one_apply_ne hk, map_zero]
  have hdet : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have : (constantCoeff (σ := Fin 1 × Fin d) (R := R)).mapMatrix A = 1 := hA
    rw [this, Matrix.det_one]
    exact isUnit_one
  have hv : Matrix.vecMul w A = 0 := funext fun j => by
    simpa [Matrix.vecMul, dotProduct, A] using h j
  have hw : w = 0 := by
    have := congrArg (fun v => Matrix.vecMul v A⁻¹) hv
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet] using this
  exact congrFun hw k
end GlobalTheory.CompanionTheory.Ar.Kill
