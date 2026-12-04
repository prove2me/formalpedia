-- Prove2me | Definitions.hex_05.hex_80.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_AdelicThetaSumNormLePolynomialScale
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_AdelicThetaSumNormLePolynomialScale
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T17:03:31.093949+00:00
-- url     : https://prove2.me/theorems/0580d038-d49a-51f0-b724-92e668c5ab2e
-- title:
--   Adelic Theta Sum Norm Le Polynomial Scale
-- statement:
--   Definitions and structural lemmas for Adelic Theta Sum Norm Le Polynomial Scale, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/AdelicThetaSumNormLePolynomialScale.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace PositivityTheory.ThKF0.LatSum
open mixedEmbedding
noncomputable abbrev latPi (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    Submodule ℤ (κ → mixedSpace F) :=
  Submodule.span ℤ (Set.range (Pi.basis (fun _ : κ => latticeBasis F)))
end PositivityTheory.ThKF0.LatSum
namespace PositivityTheory.ThKF0.LatSum
open mixedEmbedding
end PositivityTheory.ThKF0.LatSum
namespace PositivityTheory.ThKF0
end PositivityTheory.ThKF0


