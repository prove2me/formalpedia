-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatProdFormula.nf_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:07:15.200483+00:00
-- url     : https://prove2.me/submissions/3d33abec-914e-49a5-8806-247ba100dda2

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_f2.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaModulusRational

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatProdFormula
namespace GlobalTheory.CompanionTheory.RatProdFormula
theorem _root_.solution (α : ℚˣ) (v : Pl) : 0 < nf α v :=
  norm_pos_iff.2 (IdeleGroup.finite_ne_zero (pri α) v)
end GlobalTheory.CompanionTheory.RatProdFormula
