-- Prove2me | Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearTraceFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:59:16.099873+00:00
-- url     : https://prove2.me/theorems/69873c6e-cac4-51d8-83d2-5f6633a0655c
-- title:
--   Invariant Bilinear Trace Formula
-- statement:
--   Definitions and structural lemmas for Invariant Bilinear Trace Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearTraceFormula.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_Toroidal_IsToricChart_forms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
namespace GlobalTheory.UnitInvBilin
open Matrix
def phase {r : ℕ} (k : Fin r) : Matrix (Fin r) (Fin r) ℂ :=
  diagonal fun i => if i = k then Complex.I else 1
def rot {r : ℕ} (a c : Fin r) (x y : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  1 + single a a ((x : ℂ) - 1) + single c c ((x : ℂ) - 1) + single a c (y : ℂ) + single c a (-(y : ℂ))
section forms
variable {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ)
end forms
end GlobalTheory.UnitInvBilin


