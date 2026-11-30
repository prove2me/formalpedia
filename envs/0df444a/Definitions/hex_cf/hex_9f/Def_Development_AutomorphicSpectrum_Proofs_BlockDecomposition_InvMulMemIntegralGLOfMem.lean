-- Prove2me | Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:51:23.696181+00:00
-- url     : https://prove2.me/theorems/cf9fc8b5-458e-5b5f-9843-2594630963a5
-- title:
--   Inv Mul Mem Integral GLOf Mem
-- statement:
--   Definitions and structural lemmas for Inv Mul Mem Integral GLOf Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvMulMemIntegralGLOfMem.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
namespace GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
section Hecke
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
end Hecke
end GlobalTheory.CompanionTheory.SatakeBound
end


