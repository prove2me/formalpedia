-- Prove2me | Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:23.310995+00:00
-- url     : https://prove2.me/theorems/95afe9d4-13f5-494f-8ffd-10480ec84954
-- title:
--   Finite Subgroup Killed Near Point Of Fibre
-- statement:
--   Definitions and structural lemmas for Finite Subgroup Killed Near Point Of Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteSubgroupKilledNearPointOfFibre.lean

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FiniteKilled
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} (jU : Spec A ⟶ S') {Z : Over S'}
  (jW : Spec B ⟶ Z.left) (φ : A ⟶ B)
def tst {R : CommRingCat.{0}} (χ : A ⟶ R) : Over S' := Over.mk (Spec.map χ ≫ jU)
def tmap {R R' : CommRingCat.{0}} {χ : A ⟶ R} {χ' : A ⟶ R'} (σ : R ⟶ R') (h : χ ≫ σ = χ') :
    tst jU χ' ⟶ tst jU χ :=
  Over.homMk (Spec.map σ) (by simp [tst, ← h, Spec.map_comp])
variable {jU jW φ}
def pt (hc : Spec.map φ ≫ jU = jW ≫ Z.hom) {R : CommRingCat.{0}} {χ : A ⟶ R} (ψ : B ⟶ R)
    (h : φ ≫ ψ = χ) : tst jU χ ⟶ Z :=
  Over.homMk (Spec.map ψ ≫ jW) (by
    simp only [tst, Over.mk_hom, Category.assoc, ← hc, ← Spec.map_comp_assoc, h])
end GlobalTheory.FiniteKilled
end
noncomputable section
namespace GlobalTheory.FiniteKilled
noncomputable def powAlg {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (ε : B →ₐ[A] A)
    (Δ : B →ₐ[A] B ⊗[A] B) (n : ℕ) : B →ₐ[A] B :=
  Nat.rec ((Algebra.ofId A B).comp ε)
    (fun _ a => (Algebra.TensorProduct.lift a (AlgHom.id A B) (fun _ _ => Commute.all _ _)).comp Δ) n
variable {S' : Scheme.{0}} {A B : CommRingCat.{0}} {jU : Spec A ⟶ S'} {Z : Over S'}
  {jW : Spec B ⟶ Z.left} {φ : A ⟶ B}
end GlobalTheory.FiniteKilled
end
namespace GlobalTheory.FiniteKilled
end GlobalTheory.FiniteKilled
namespace GlobalTheory.FiniteKilled
end GlobalTheory.FiniteKilled


