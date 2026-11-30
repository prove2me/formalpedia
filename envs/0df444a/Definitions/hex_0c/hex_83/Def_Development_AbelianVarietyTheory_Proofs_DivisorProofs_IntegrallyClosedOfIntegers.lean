-- Prove2me | Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedOfIntegers
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:54:10.226295+00:00
-- url     : https://prove2.me/theorems/0c836d4c-204a-58d4-b3b8-d47b93979aaf
-- title:
--   Integrally Closed Of Integers
-- statement:
--   Definitions and structural lemmas for Integrally Closed Of Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedOfIntegers.lean

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d2.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAinfSandwichDatumBlockSumStatement
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
namespace GlobalTheory.SumDatum
section Linear
variable {R X X₁ X₂ : Type*} [Semiring R] [AddCommMonoid X] [AddCommMonoid X₁] [AddCommMonoid X₂]
  [Module R X] [Module R X₁] [Module R X₂]
def splitEquiv (a₁ : X₁ →ₗ[R] X) (a₂ : X₂ →ₗ[R] X) (b₁ : X →ₗ[R] X₁) (b₂ : X →ₗ[R] X₂)
    (h₁ : ∀ x, b₁ (a₁ x) = x) (h₂ : ∀ x, b₂ (a₂ x) = x) (h₁₂ : ∀ x, b₂ (a₁ x) = 0)
    (h₂₁ : ∀ x, b₁ (a₂ x) = 0) (h : ∀ x, a₁ (b₁ x) + a₂ (b₂ x) = x) : X ≃ₗ[R] X₁ × X₂ :=
  LinearEquiv.ofLinear (b₁.prod b₂) (a₁.coprod a₂)
    (LinearMap.ext fun ⟨x, y⟩ => by simp [h₁, h₂, h₁₂, h₂₁])
    (LinearMap.ext fun x => by simp [h])
end Linear
section Fin
variable {R : Type*} [Semiring R]
variable (R) in

def appendEquiv (m n : ℕ) : ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) where
  toFun x := Fin.append x.1 x.2
  invFun z := (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j))
  map_add' x y := by
    funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  map_smul' c x := by
    funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
  left_inv x := by simp
  right_inv z := Fin.append_castAdd_natAdd
end Fin
end GlobalTheory.SumDatum
namespace GlobalTheory.SumDatum
section Groups
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G G₁ G₂ : PDivGroup p O}
  (i₁ : G₁ ⟶ G) (i₂ : G₂ ⟶ G) (q₁ : G ⟶ G₁) (q₂ : G ⟶ G₂)
end Groups
section Datum
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p} {h₁ h₂ : ℕ}
  {D : Datum ε (h₁ + h₂) ℤ_[p]} {D₁ : Datum ε h₁ ℤ_[p]} {D₂ : Datum ε h₂ ℤ_[p]}
variable (D₁ D₂) in

def quotProj : (Fin (h₁ + h₂) → O) →ₗ[O] ((Fin h₁ → O) ⧸ D₁.Fil) × ((Fin h₂ → O) ⧸ D₂.Fil) :=
  (D₁.Fil.mkQ.prodMap D₂.Fil.mkQ) ∘ₗ (appendEquiv O h₁ h₂).symm.toLinearMap
end Datum
end GlobalTheory.SumDatum
namespace GlobalTheory.SumDatum
section Pairing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O] {ε : PreTilt O p}
  (hε : IsPrimitiveSystem ε) {h₁ h₂ : ℕ} {G G₁ G₂ : PDivGroup p O}
end Pairing
end GlobalTheory.SumDatum
namespace GlobalTheory.SumDatum
end GlobalTheory.SumDatum


