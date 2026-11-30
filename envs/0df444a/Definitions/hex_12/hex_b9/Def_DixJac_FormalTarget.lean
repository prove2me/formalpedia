-- Prove2me | Definitions.hex_12.hex_b9.Def_DixJac_FormalTarget
-- name    : DixJac_FormalTarget
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:04:30.412128+00:00
-- url     : https://prove2.me/theorems/12b902ff-c421-59fb-8da6-517f922a4835
-- title:
--   Formal Target
-- statement:
--   Definitions and structural lemmas for Formal Target, from Zayn Blore (zblore/fc-dixmier-jacobian; definitions and statements reused under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and source headers)'s pinned The Dixmier conjecture implies the Jacobian conjecture and is false in dimension 3 and above development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/FormalTarget.lean

module
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
public import Theorems.hex_a2.hex_ac.Thm_DixJac_jacobianConjectureProp_of_bijective
public import Theorems.hex_5a.hex_e8.Thm_DixJac_not_jacobianConjectureProp

set_option autoImplicit false
@[expose] public section
@[expose] public section
open JacobianConjecture
namespace Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K]
theorem dixmier_conjecture.variants.jacobian_implication (n : ℕ)
    (h : DixmierConjectureFor K n) : JacobianConjectureProp K (Fin n) :=
  DixJac.jacobianConjectureProp_of_bijective h
theorem dixmier_conjecture.variants.dimension_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ¬ DixmierConjectureFor K n := fun h =>
  DixJac.not_jacobianConjectureProp hn (dixmier_conjecture.variants.jacobian_implication n h)
theorem dixmier_conjecture.variants.dimension_three : ¬ DixmierConjectureFor K 3 :=
  dixmier_conjecture.variants.dimension_ge_three 3 le_rfl
theorem dixmier_conjecture : ¬ ∀ n, DixmierConjectureFor K n := fun h =>
  dixmier_conjecture.variants.dimension_three (h 3)
end Arxiv.«math.0608009»
namespace DixmierConjecture
open JacobianConjecture Arxiv.«math.0608009»
variable {K : Type*} [Field K] [CharZero K]
theorem dixmier_conjecture : ¬ ∀ n, DixmierConjectureFor K n :=
  Arxiv.«math.0608009».dixmier_conjecture
theorem dixmier_conjecture.variants.dimension_three : ¬ DixmierConjectureFor K 3 :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three
theorem dixmier_conjecture.variants.dimension_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ¬ DixmierConjectureFor K n :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three n hn
theorem dixmier_conjecture.variants.jacobian_implication (n : ℕ)
    (h : DixmierConjectureFor K n) : JacobianConjectureProp K (Fin n) :=
  Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication n h
end DixmierConjecture
section
universe w
example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.{w} :=
  rfl
example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_three.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.dimension_three.{w} :=
  rfl
example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.dimension_ge_three.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.dimension_ge_three.{w} :=
  rfl
example : type_of% @Arxiv.«math.0608009».dixmier_conjecture.variants.jacobian_implication.{w} =
    type_of% @DixmierConjecture.dixmier_conjecture.variants.jacobian_implication.{w} :=
  rfl
end


