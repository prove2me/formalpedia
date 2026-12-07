-- Prove2me | solution 1 for GlobalTheory.T.split_coefficient_vanishes_at_large_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:16:18.333993+00:00
-- url     : https://prove2.me/submissions/8abe8883-e7d9-49e7-848e-a02d0aecfbdf

import Mathlib
import Definitions.hex_cc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrder
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_9d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCoefficientVanishesAtLargeOrderStatement
import Theorems.hex_2b.hex_f3.Thm_GlobalTheory_CompanionTheory_FexSupport_fL_eq_zero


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → L.IsSp → ∀ (g : GL (Fin 2) (Qv v)) (κ : Kˣ), ∃ N : ℕ, ∀ k : ℤ, (N : ℤ) < |k| → ∀ u ∈ unQ v,
    fL L g (κ : K) (unifUnit (Qv v) ^ k * u) = 0 := by
  first | exact @GlobalTheory.CompanionTheory.FexSupport.fL_eq_zero | exact GlobalTheory.CompanionTheory.FexSupport.fL_eq_zero | (intros; apply GlobalTheory.CompanionTheory.FexSupport.fL_eq_zero <;> assumption)
end _root_.GlobalTheory.T
