-- Prove2me | Definitions.hex_be.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmaDet
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DGmaDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:51.822722+00:00
-- url     : https://prove2.me/theorems/be55c1ab-05f8-578b-a0ee-e29922343b3a
-- title:
--   DGma Det
-- statement:
--   Definitions and structural lemmas for DGma Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DGmaDet.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_d0.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DExtPoly
import Definitions.hex_66.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DCorner
import Definitions.hex_ee.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DTrCoeff
import Definitions.hex_9e.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_BcChiTmul
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
noncomputable def rS {n : ℕ} {A E S : Type} [CommRing A] [Ring E] [Algebra A E] [CommRing S] [Algebra A S]
    (r : E →ₐ[A] Matrix (Fin n) (Fin n) S) : S ⊗[A] E →ₐ[S] Matrix (Fin n) (Fin n) S :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) r fun s _ => Algebra.commute_algebraMap_left s _
def adapted {n : ℕ} {E : Type} [Ring E] (e : Fin n → E) (he : ∀ i, IsIdempotentElem (e i)) : Submonoid E where
  carrier := {x | x = 1 ∨ ∃ i j, e i * x * e j = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | ⟨i, j, hx⟩) hy
    · simpa using hy
    rcases hy with rfl | ⟨k, l, hy⟩
    · exact Or.inr ⟨i, j, by simpa using hx⟩
    have h1 : e i * x = x := by rw [← hx, ← mul_assoc, ← mul_assoc, (he i).eq]
    have h2 : y * e l = y := by rw [← hy, mul_assoc, (he l).eq]
    exact Or.inr ⟨i, l, by rw [← mul_assoc, h1, mul_assoc, h2]⟩


