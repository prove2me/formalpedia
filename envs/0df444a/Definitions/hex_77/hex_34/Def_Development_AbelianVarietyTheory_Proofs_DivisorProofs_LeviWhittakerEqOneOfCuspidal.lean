-- Prove2me | Definitions.hex_77.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerEqOneOfCuspidal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:41:18.771058+00:00
-- url     : https://prove2.me/theorems/7734720f-8c5d-5550-96b5-e27e96aeedc4
-- title:
--   Levi Whittaker Eq One Of Cuspidal
-- statement:
--   Definitions and structural lemmas for Levi Whittaker Eq One Of Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviWhittakerEqOneOfCuspidal.lean

import Mathlib
import Definitions.hex_db.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigCongr
import Definitions.hex_de.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColumnCharacterEigenSubmoduleNeBotStatement
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviWhittakerColumnCharacterEigenVecMulNeBotStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockTriVecMulEqSinglePredStatement
import Definitions.hex_61.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCommOfIrreducibleMultiplicityLeOneStatement
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCommonFixedLeOneOfCommutingHeckeStatement
import Definitions.hex_fd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOneStatement
import Definitions.hex_66.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FinGL.LeviWh
open Formalism.L2.DIV Module Matrix
variable {F : Type} [Field F] {r : ℕ}
section Nonvanishing
variable {V : Type} [AddCommGroup V] [Module ℂ V] {b : Fin r → ℕ}
end Nonvanishing
section Embedding
variable {d d' : ℕ}
def incl (F : Type) [Field F] (f : Fin d → Fin r) : Matrix (Fin r) (Fin d) F :=
  (1 : Matrix (Fin r) (Fin r) F).submatrix id f
variable (b : Fin r → ℕ) (c : ℕ)
end Embedding
section Main
variable {V : Type} [AddCommGroup V] [Module ℂ V] {b : Fin r → ℕ}
end Main
end GlobalTheory.FinGL.LeviWh


