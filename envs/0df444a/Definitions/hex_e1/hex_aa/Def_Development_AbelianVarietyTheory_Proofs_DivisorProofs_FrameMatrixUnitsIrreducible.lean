-- Prove2me | Definitions.hex_e1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixUnitsIrreducible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMatrixUnitsIrreducible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:04:00.724231+00:00
-- url     : https://prove2.me/theorems/e1aa2be1-bc57-556b-a569-f4ddac46697f
-- title:
--   Frame Matrix Units Irreducible
-- statement:
--   Definitions and structural lemmas for Frame Matrix Units Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMatrixUnitsIrreducible.lean

import Mathlib
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLPath
open Polynomial
def line {L : Type} [Field L] {m : ℕ} (A : Matrix (Fin m) (Fin m) L) : Matrix (Fin m) (Fin m) L[X] :=
  (1 - X : L[X]) • (1 : Matrix (Fin m) (Fin m) L[X]) + (X : L[X]) • A.map C
end GlobalTheory.GLPath
namespace GlobalTheory.GLPath
open Polynomial
end GlobalTheory.GLPath


