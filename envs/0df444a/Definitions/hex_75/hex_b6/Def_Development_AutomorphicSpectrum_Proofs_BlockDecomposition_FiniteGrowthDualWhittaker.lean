-- Prove2me | Definitions.hex_75.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGrowthDualWhittaker
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteGrowthDualWhittaker
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:50:17.373552+00:00
-- url     : https://prove2.me/theorems/75b602bc-db73-5454-a4d6-535c95ce2c50
-- title:
--   Finite Growth Dual Whittaker
-- statement:
--   Definitions and structural lemmas for Finite Growth Dual Whittaker, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteGrowthDualWhittaker.lean

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.GL2Factorization.DualGauge
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem tinv_mul (g h : GL (Fin 3) F) : GL2LocalData.tinv (g * h) = GL2LocalData.tinv g * GL2LocalData.tinv h := by
  apply Units.ext
  show ((g * h)⁻¹ : GL (Fin 3) F).valᵀ = (g⁻¹ : GL (Fin 3) F).valᵀ * (h⁻¹ : GL (Fin 3) F).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
def tinvHom : GL (Fin 3) F →* GL (Fin 3) F := MonoidHom.mk' GL2LocalData.tinv tinv_mul
end Local
end GlobalTheory.CompanionTheory.GL2Factorization.DualGauge


