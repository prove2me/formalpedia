-- Prove2me | Definitions.hex_e7.hex_69.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenFlagSlopeBound
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenFlagSlopeBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T12:18:50.473259+00:00
-- url     : https://prove2.me/theorems/e7695a75-7900-5661-b25e-6568da943601
-- title:
--   Eigen Flag Slope Bound
-- statement:
--   Definitions and structural lemmas for Eigen Flag Slope Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenFlagSlopeBound.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_f6.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LmuNumNonneg
import Definitions.hex_db.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConjugateEigenSubDegreeEqStatement
import Definitions.hex_d1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDualStatement
import Definitions.hex_5e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DegreeSumEigenSubDegreesStatement
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg
noncomputable def endAct {K : Type} [Field K] {O : Type} [CommRing O] {d : ℕ}
    (ρ : O →+* Matrix (Fin d) (Fin d) K) : O →+* Module.End K (Fin d → K) where
  toFun a := Matrix.toLin' (ρ a)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]
  map_zero' := by simp
  map_add' a b := by simp
end GlobalTheory.CompanionTheory.Ar.Crv.LmuDeg


