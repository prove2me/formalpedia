-- Prove2me | Definitions.hex_93.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModeMatrixDetEqAdjointDet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:26:46.116319+00:00
-- url     : https://prove2.me/theorems/9357b0c7-26b2-5f1a-87f9-8244779a4700
-- title:
--   Mode Matrix Det Eq Adjoint Det
-- statement:
--   Definitions and structural lemmas for Mode Matrix Det Eq Adjoint Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModeMatrixDetEqAdjointDet.lean

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open GlobalTheory.PsCo.PcEG
noncomputable section
open Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev OmP Mode dM dZ barM sg)
open ReciprocityTheory.ChartRestriction.DS.TRGap (physDet IsPhys)
namespace GlobalTheory.PsCo.PcEF.OmegaDeterminant
variable {n : ℕ}
def AP (ε : Fin n → Bool) : Matrix (Mode ε) (Mode ε) (Poly n) :=
  fun x y => if x.1.2 = y.1.2 then MvPolynomial.X (Sum.inl (x.1.1, y.1.1)) else 0
end OmegaDeterminant
end GlobalTheory.PsCo.PcEF
end


