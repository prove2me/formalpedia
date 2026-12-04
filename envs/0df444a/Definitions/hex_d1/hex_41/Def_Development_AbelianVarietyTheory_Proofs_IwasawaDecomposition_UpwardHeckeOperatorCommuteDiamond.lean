-- Prove2me | Definitions.hex_d1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamond
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamond
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:21:13.722492+00:00
-- url     : https://prove2.me/theorems/d141a0a6-b72a-53c4-8af1-c73361cafade
-- title:
--   Upward Hecke Operator Commute Diamond
-- statement:
--   Definitions and structural lemmas for Upward Hecke Operator Commute Diamond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UpwardHeckeOperatorCommuteDiamond.lean

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Theorems.hex_b0.hex_ba.Thm_GlobalTheory_LevelHecke_Pr_dil_dil
import Theorems.hex_aa.hex_e8.Thm_GlobalTheory_LevelHecke_Pr_dil_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
namespace GlobalTheory.LevelHecke.UpDia
section Local
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
def dilEquiv {a : k} (ha : a ≠ 0) : Pr R V k ≃ Pr R V k where
  toFun q := q.dil a
  invFun q := q.dil a⁻¹
  left_inv q := by
    show (q.dil a).dil a⁻¹ = q
    rw [Pr.dil_dil, inv_mul_cancel₀ ha, Pr.dil_one]
  right_inv q := by
    show (q.dil a⁻¹).dil a = q
    rw [Pr.dil_dil, mul_inv_cancel₀ ha, Pr.dil_one]
end Local
end GlobalTheory.LevelHecke.UpDia


