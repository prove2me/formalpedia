-- Prove2me | Definitions.hex_f2.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqHilbertDegreeOfIsChowForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeEqHilbertDegreeOfIsChowForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:50:38.473636+00:00
-- url     : https://prove2.me/theorems/f2e6aed5-1ff6-5de6-9c08-491a7aee55ed
-- title:
--   Degree Eq Hilbert Degree Of Is Chow Form
-- statement:
--   Definitions and structural lemmas for Degree Eq Hilbert Degree Of Is Chow Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeEqHilbertDegreeOfIsChowForm.lean

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
namespace GlobalTheory.ChowDegree
attribute [local instance] MvPolynomial.gradedAlgebra
end GlobalTheory.ChowDegree


