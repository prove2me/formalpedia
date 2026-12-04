-- Prove2me | Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMul
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecoratedLatticeDiagonalBasePointMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:05:51.184365+00:00
-- url     : https://prove2.me/theorems/51dfa78b-240c-5e95-94f8-b74feef31218
-- title:
--   Decorated Lattice Diagonal Base Point Mul
-- statement:
--   Definitions and structural lemmas for Decorated Lattice Diagonal Base Point Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DecoratedLatticeDiagonalBasePointMul.lean

import Mathlib
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetStab
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
noncomputable section
namespace GlobalTheory.Mem.Col2.DiaPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end GlobalTheory.Mem.Col2.DiaPt


