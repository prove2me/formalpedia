-- Prove2me | solution 1 for GlobalTheory.AdTh.Fock.dRho_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:19:15.022762+00:00
-- url     : https://prove2.me/submissions/29b313c3-e456-425f-ac21-169bb0e342d1

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_db.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinates
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorOriginEqPolyDeriv
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxOfIsONFr
import Definitions.hex_62.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiHalfSymplecticOrthonormalFrameStatement
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_AdTh_RealCoord_zOf_coordinates
import Theorems.hex_95.hex_83.Thm_GlobalTheory_AdThSympl_psi_symplOH_eq_of_isONFr
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_04.hex_50.Thm_GlobalTheory_Ker_HeisDeriv_hasDerivAt_translate
import Theorems.hex_21.hex_7a.Thm_GlobalTheory_OrientedHeis_isLineAt_lineAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.Fock
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.Ker (gaussR)
variable {D : D7} {θ : InfFam D} {r g : ℕ}
variable {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D} {hr : W.rank = r} {X : Data D.host.E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {x : Frame X.Ψ r}

theorem solution (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (hV : V.gram = 1) (hn : Even V.rank)
    (hM : IsMod W hr X) (hS : IsSympl X bas) (hx0 : IsONFr X x) (hd : x ∈ X.dom) (G : WO V W → ℂ)
    (Φ : (Fin V.rank → Fin g → ℂ) → ℂ) (hΦ : Differentiable ℝ Φ)
    (hG : ∀ w : WO V W, w.map (finPart D) = 0 →
      G w = gaussR X bas idx x (zOf θ V W hr X idx x w) * Φ (zOf θ V W hr X idx x w))
    (τ : D.what₂.Tau) (z : Matrix (Fin W.rank) (Fin V.rank) ℂ) (u : Fin V.rank → Fin g → ℂ)
    (hu : zOf θ V W hr X idx x (lineAt θ τ z 1) = u) (w : WO V W) (hw : w.map (finPart D) = 0) :
    Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z G w =
      gaussR X bas idx x (zOf θ V W hr X idx x w) *
        (-(Real.pi * ∑ k, hx X bas idx x (u k) (zOf θ V W hr X idx x w k)) * Φ (zOf θ V W hr X idx x w) +
          fderiv ℝ Φ (zOf θ V W hr X idx x w) u) := by
  obtain ⟨-, hadd, hline, -⟩ := GlobalTheory.AdTh.RealCoord.zOf_coordinates D ψ θ V W r g hr X bas idx hψ hθ hV hn hM hS x
  have hsym := GlobalTheory.AdThSympl.psi_symplOH_eq_of_isONFr D ψ θ V W r g hr X bas idx hψ hθ hV hn hM hS x hx0
  have hs := (GlobalTheory.Dict.hx_laws _ _ X g bas idx V.rank hS hn _ hd).1
  rw [← (GlobalTheory.Ker.HeisDeriv.hasDerivAt_translate X bas idx x hs Φ hΦ (zOf θ V W hr X idx x w) u).deriv,
    Formalism.IndefR.Datum.dRho]
  congr 1
  funext t
  have hz : zOf θ V W hr X idx x (lineAt θ τ z t) = t • u := by
    rw [hline, hu]; rfl
  have hreal : (w + lineAt θ τ z t).map (finPart D) = 0 := by
    have h2 := (GlobalTheory.OrientedHeis.isLineAt_lineAt hθ τ z).2.1 t
    ext i j
    have a1 := congrFun (congrFun hw i) j
    have a2 := congrFun (congrFun h2 i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at a1 a2 ⊢
    rw [Matrix.add_apply, (finPart D).map_add, a1, a2, add_zero]
  rw [heisO, hsym w _ hw, hG _ hreal, hadd, hz, Complex.im_sum]
