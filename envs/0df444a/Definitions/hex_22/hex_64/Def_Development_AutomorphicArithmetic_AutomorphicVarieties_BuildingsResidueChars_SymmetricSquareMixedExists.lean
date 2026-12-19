-- Prove2me | Definitions.hex_22.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSquareMixedExists
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_SymmetricSquareMixedExists
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:41:37.102739+00:00
-- url     : https://prove2.me/theorems/2264a43b-e53e-55cd-b313-726c01d23f40
-- title:
--   Symmetric Square Mixed Exists
-- statement:
--   Definitions and structural lemmas for Symmetric Square Mixed Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/SymmetricSquareMixedExists.lean

import Definitions.hex_2f.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_QuadSplit
import Definitions.hex_4f.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IndTwo
import Definitions.hex_21.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IndSymp
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Sd.S2 Matrix
section
variable {k : Type} [Field k]
def Pm (a b : k) : Matrix (Fin 2 ⊕ Fin 2) (Fin 4) k :=
  Matrix.of (Sum.elim ![![0, a, 0, a], ![b, 0, -b, 0]] ![![0, -1, 0, 1], ![1, 0, 1, 0]])
def Qm (a b : k) : Matrix (Fin 4) (Fin 2 ⊕ Fin 2) k :=
  Matrix.of ![Sum.elim ![0, (2 * b)⁻¹] ![0, 2⁻¹], Sum.elim ![(2 * a)⁻¹, 0] ![-2⁻¹, 0],
    Sum.elim ![0, -(2 * b)⁻¹] ![0, 2⁻¹], Sum.elim ![(2 * a)⁻¹, 0] ![2⁻¹, 0]]
def J4 (k : Type) [Field k] : M4 k := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
end


