-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.FieldNormOne.piE_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:15.083384+00:00
-- url     : https://prove2.me/submissions/59aff044-84e1-4ddf-aedd-b659540db367

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_74.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalNormAtInertPlaceStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_f7.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalThetaCentralCharacter
import Definitions.hex_f2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldCoefficientNormOneTwist
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_CompanionTheory_WeilPiRep_wPiRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.FieldNormOne
open Ad3.K.GL2LocalData
namespace GlobalTheory.CompanionTheory.FexTheta.FieldNormOne
theorem _root_.solution : ForEF fun F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ χ σ η =>
    ∀ (c : Eˣ →* ℂˣ), ∀ Φ ∈ SBc F E c, ∀ (g : GL (Fin 2) F) (u : Eˣ), Algebra.norm F (u : E) = 1 →
      ∀ y : E, piE E χ σ η c g Φ (y * (u : E)) * ((c u : ℂˣ) : ℂ) = piE E χ σ η c g Φ y := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 E _ _ _ _ _ _ _ hd hc σ hσ η hη c Φ hΦ g u hu y
  by_cases h : ∃ t : Eˣ, Algebra.norm F (t : E) = (g.val).det
  · have hS := (GlobalTheory.CompanionTheory.WeilPiRep.wPiRep F χ hχ hχ1 E hd hc σ hσ η hη c Φ hΦ 1 g h).2
    rw [hS.2.2 u hu y]
    have hcu : (((c u)⁻¹ : ℂˣ) : ℂ) * ((c u : ℂˣ) : ℂ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    linear_combination (piE E χ σ η c g Φ y) * hcu
  · show piG _ _ _ _ _ _ _ _ * _ = piG _ _ _ _ _ _ _ _
    rw [piG, piG, dif_neg h, zero_mul, dif_neg h]
end GlobalTheory.CompanionTheory.FexTheta.FieldNormOne
