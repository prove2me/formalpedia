-- Prove2me | Definitions.hex_75.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteField
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:54:21.11172+00:00
-- url     : https://prove2.me/theorems/75172384-8544-51c4-9dff-b7acc7e722ec
-- title:
--   Is Cuspidal Character Iff Is Cuspidal GLn Finite Field
-- statement:
--   Definitions and structural lemmas for Is Cuspidal Character Iff Is Cuspidal GLn Finite Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCuspidalCharacterIffIsCuspidalGLnFiniteField.lean

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_4b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChiIdemMulLvlIdemBaseNeZero
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial
noncomputable section
namespace GlobalTheory.CuspCharRep
open Formalism.IrreducibleCountingLemmas.TYPES GlobalTheory.GLq GlobalTheory.FiniteGL
variable {g : ℕ} [Fact g.Prime]
def cb (d a : ℕ) : Fin d → Fin 2 := fun i => if (i : ℕ) < a then 0 else 1
end GlobalTheory.CuspCharRep
namespace GlobalTheory.CuspCharRep
open Formalism.IrreducibleCountingLemmas.TYPES GlobalTheory.GLq GlobalTheory.FiniteGL
end GlobalTheory.CuspCharRep


