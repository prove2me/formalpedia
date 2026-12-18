-- Prove2me | Definitions.hex_b3.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSubQEx
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSubQEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:21:48.589707+00:00
-- url     : https://prove2.me/theorems/b32d96ec-5aaf-597d-b711-51acba946954
-- title:
--   PSub QEx
-- statement:
--   Definitions and structural lemmas for PSub QEx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSubQEx.lean

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
namespace UpperTheory.Gal.productCup_of_system.SubquotientExact
variable {κ : Type} [LinearOrder κ] {d : ℕ}
def eps (e : Fin d ↪o κ) (b : Finset κ) (j : Fin d) : ℤ := (-1) ^ (b.filter (· < e j)).card
def psi (e : Fin d ↪o κ) (b : Finset κ) (L : Finset (Fin d)) : ℤ := ∏ j ∈ L, eps e b j
def emb (e : Fin d ↪o κ) (b : Finset κ) (L : Finset (Fin d)) : Finset κ := b ∪ L.map e.toEmbedding
def pre (e : Fin d ↪o κ) (s : Finset κ) : Finset (Fin d) := Finset.univ.filter fun j => e j ∈ s
end UpperTheory.Gal.productCup_of_system.SubquotientExact


