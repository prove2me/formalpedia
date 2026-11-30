-- Prove2me | Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:00:59.786662+00:00
-- url     : https://prove2.me/theorems/135bd085-2060-49ad-9870-e0ea4a953244
-- title:
--   Exists Continuous Unitriangular Section
-- statement:
--   Definitions and structural lemmas for Exists Continuous Unitriangular Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousUnitriangularSection.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
namespace GlobalTheory.UnitriSection
open Matrix
section Alg
variable {A : Type} [CommRing A] {n : ℕ} (s : A →+* A) (J : Matrix (Fin n) (Fin n) A)
def row (u : Fin n → A) : Fin n → A := Matrix.vecMul (s ∘ u) J
def eich (u w : Fin n → A) (c : A) : Matrix (Fin n) (Fin n) A :=
  1 + Matrix.vecMulVec w (row s J u) + Matrix.vecMulVec u (c • row s J u - row s J w)
end Alg
section Frame
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {r : ℕ}
def coef (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E) (b a : Fin (r + 1)) :
    R ⊗[F] E := if h : a < b then x ⟨(a, b), h⟩ else 0
def yv (P : Frame E n r) (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
    (b : Fin (r + 1)) : Fin n → R ⊗[F] E :=
  ∑ a, coef R x b a • ratV (F := F) R (F0 P a)
def wv (P : Frame E n r) (T : F) (b : Fin (r + 1)) : Fin n → R ⊗[F] E :=
  Fin.lastCases (inclR (F := F) R (algebraMap F E T⁻¹) • ratV (F := F) R P.z)
    (fun i => (-1 : R ⊗[F] E) • ratV (F := F) R (P.f i)) b
def cc (T : F) (b : Fin (r + 1)) : R ⊗[F] E :=
  Fin.lastCases (inclR (F := F) R (algebraMap F E (2 * T)⁻¹)) (fun _ => 0) b
end Frame
section Facts
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
local notation "hA" => Formalism.UG.hform (sigR R σ) (JR R J)
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
end Facts
section Product
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
def Mb (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E) (b : Fin (r + 1)) :
    Matrix (Fin n) (Fin n) (R ⊗[F] E) :=
  eich (sigR R σ) (JR R J) (yv R P x b) (wv R P T b) (cc R T b)
def Pm (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E) (k : ℕ) :
    Matrix (Fin n) (Fin n) (R ⊗[F] E) :=
  Nat.rec (motive := fun _ => Matrix (Fin n) (Fin n) (R ⊗[F] E)) 1
    (fun k M => (if h : k < r + 1 then Mb R σ J P T x ⟨k, h⟩ else 1) * M) k
variable {R σ J P T}
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
end Product
section Units
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {R σ J}
theorem inv_mul_of_unitary (hdet : IsUnit (JR (F := F) R J).det) (M : Matrix (Fin n) (Fin n) (R ⊗[F] E))
    (hM : Formalism.UG.cT (sigR R σ) M * JR (F := F) R J * M = JR (F := F) R J) :
    (JR (F := F) R J)⁻¹ * Formalism.UG.cT (sigR R σ) M * JR (F := F) R J * M = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Formalism.UG.cT (sigR R σ) M), hM,
    Matrix.nonsing_inv_mul _ hdet]
def uOf (hdet : IsUnit (JR (F := F) R J).det) (M : Matrix (Fin n) (Fin n) (R ⊗[F] E))
    (hM : Formalism.UG.cT (sigR R σ) M * JR (F := F) R J * M = JR (F := F) R J) : GL (Fin n) (R ⊗[F] E) where
  val := M
  inv := (JR (F := F) R J)⁻¹ * Formalism.UG.cT (sigR R σ) M * JR (F := F) R J
  val_inv := mul_eq_one_comm.1 (inv_mul_of_unitary hdet M hM)
  inv_val := inv_mul_of_unitary hdet M hM
def mkHA (hdet : IsUnit (JR (F := F) R J).det) (M : Matrix (Fin n) (Fin n) (R ⊗[F] E))
    (hM : Formalism.UG.cT (sigR R σ) M * JR (F := F) R J * M = JR (F := F) R J) : HA R σ J :=
  (⟨uOf hdet M hM, hM⟩ : HR R σ J)
end Units
end GlobalTheory.UnitriSection


