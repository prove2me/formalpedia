-- Prove2me | Definitions.hex_ef.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GSmMin
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GSmMin
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:06:23.926129+00:00
-- url     : https://prove2.me/theorems/efec15e8-3f76-5900-8800-3708f9fd44cb
-- title:
--   GSm Min
-- statement:
--   Definitions and structural lemmas for GSm Min, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GSmMin.lean

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
namespace SmoothMinimalSupport
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
def Xk (k : ℤ) (y : HS L N) : ℝ := Real.smoothTransition (zed ((4 : ℝ) ^ k) y - 1)
def Tk (k : ℤ) (y : HS L N) : ℝ := (4 : ℝ) ^ k * (Xk k y - Xk (k - 1) y)
def nu (y : HS L N) : ℝ := ∑ᶠ k : ℤ, Tk k y
def qc (v : Lat L N) : HS L N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (UpperTheory.V.KT.ev v)
def ZF (F : ℤ → Finset (Lat L N)) (j : ℤ) (y : HS L N) : ℝ :=
  ∑ v ∈ F j, rho (qc v y / (4:ℝ) ^ j)
def GF (F : ℤ → Finset (Lat L N)) (m : ℤ) (y : HS L N) : ℝ :=
  ∑ k ∈ Finset.Icc (m - 1) (m + 2),
    (4:ℝ) ^ k * (Real.smoothTransition (ZF F k y - 1) - Real.smoothTransition (ZF F (k - 1) y - 1))
end SmoothMinimalSupport
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


