-- Prove2me | Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionIsotropicSplitSmoothRealPoints
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionIsotropicSplitSmoothRealPoints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:54:25.250544+00:00
-- url     : https://prove2.me/theorems/634e0ca1-a50d-57de-80b9-3b04d682149c
-- title:
--   Theta Restriction Isotropic Split Smooth Real Points
-- statement:
--   Definitions and structural lemmas for Theta Restriction Isotropic Split Smooth Real Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaRestrictionIsotropicSplitSmoothRealPoints.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_13.hex_10.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfAeFundamentalDomain
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TowerSmooth
open GlobalTheory.WeilVacMove
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {k : ℕ}
def rayHom (v : Fin k → ℝ) : ℝ →+ (Fin k → ℝ) where
  toFun s := s • v
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b v
def coordC (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
end GlobalTheory.TowerSmooth
namespace GlobalTheory.TowerSmooth
open GlobalTheory.WeilVacMove
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {k : ℕ}
end GlobalTheory.TowerSmooth
namespace GlobalTheory.TowerSmooth
open GlobalTheory.WeilVacMove
end GlobalTheory.TowerSmooth


