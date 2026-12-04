-- Prove2me | Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorValuedLiftFieldChange
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:20:37.183656+00:00
-- url     : https://prove2.me/theorems/545baaae-1a3d-55ba-a200-9b4819123faf
-- title:
--   Vector Valued Lift Field Change
-- statement:
--   Definitions and structural lemmas for Vector Valued Lift Field Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorValuedLiftFieldChange.lean

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_46.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemOfForallLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FieldBC
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IoExtend
section Coef
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K') {σ τ : Type}
def cf (φ : K' →+ K) (P : MvPolynomial σ K') : MvPolynomial σ K :=
  ∑ m ∈ P.support, monomial m (φ (P.coeff m))
end Coef
section Int
variable {K K' : Type} [Field K] [Field K'] [NumberField K] [NumberField K'] (j : K →+* K')
end Int
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {c c' : Coeff l} (hle : c.F ≤ c'.F) {n : ℕ}
end Main
end GlobalTheory.IoExtend


