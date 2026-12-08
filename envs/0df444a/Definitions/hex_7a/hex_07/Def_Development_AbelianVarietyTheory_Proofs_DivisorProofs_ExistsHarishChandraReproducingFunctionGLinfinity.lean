-- Prove2me | Definitions.hex_7a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarishChandraReproducingFunctionGLinfinity
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T04:10:13.471466+00:00
-- url     : https://prove2.me/theorems/7a070b78-951e-58aa-9024-1fe7ed53c5f6
-- title:
--   Exists Harish Chandra Reproducing Function GLinfinity
-- statement:
--   Definitions and structural lemmas for Exists Harish Chandra Reproducing Function GLinfinity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarishChandraReproducingFunctionGLinfinity.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConvolutionEqDerivativeStatement
import Definitions.hex_7d.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinitStatement
import Definitions.hex_ed.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
namespace GlobalTheory.HCAlphaGLC
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable (E : Type) [Field E] [NumberField E] (a : ℕ)
def topE : glG E a ≃ₜ* GL (Fin a) (Cinf E) where
  toMulEquiv := Subgroup.topEquiv
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _
end
end GlobalTheory.HCAlphaGLC
end


