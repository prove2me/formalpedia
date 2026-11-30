-- Prove2me | Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:18:03.998062+00:00
-- url     : https://prove2.me/theorems/dcca68ac-41d6-5a74-996d-4ed43414c4a0
-- title:
--   Lie Lattice Vector Bundle Of Smooth
-- statement:
--   Definitions and structural lemmas for Lie Lattice Vector Bundle Of Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
section Alg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {g : ℕ}
def IsCoord (d : Fin g → Derivation A B B) (w : Fin g → B →₀ B) : Prop :=
  (∀ i k, (w i).sum (fun b a => a * d k b) = if k = i then 1 else 0) ∧
  ∀ (T M : Type) [CommRing T] [AddCommGroup M] [Module T M] (ε : B →+* T) (δ : B →+ M),
    (∀ a b, δ (a * b) = ε a • δ b + ε b • δ a) → (∀ a, δ (algebraMap A B a) = 0) →
    ∀ b, δ b = ∑ k, ε (d k b) • (w k).sum (fun b' a => ε a • δ b')
end Alg
section Rep
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
variable (J J₀) in

def IsChart : Prop := J ≫ G.hom = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ J₀
variable (J x ε) in

def IsUnitIn : Prop := Spec.map (CommRingCat.ofHom ε) ≫ J = (1 : Over.mk x ⟶ G).left
variable (A ε) in

def Lifts (f : B →+* TrivSqZeroExt T M) : Prop :=
  (∀ b, (f b).fst = ε b) ∧ ∀ a, (f (algebraMap A B a)).snd = 0
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}
variable (ε w) in

def yco (δ : B → M) (i : Fin g) : M := (w i).sum fun b a => ε a • δ b
variable (A J ε w) in

def Co (v : LieEx.ob x M ⟶ G) (y : Fin g → M) : Prop :=
  ∃ f : B →+* TrivSqZeroExt T M, v.left = Spec.map (CommRingCat.ofHom f) ≫ J ∧ Lifts A ε f ∧
    ∀ i, y i = yco ε w (fun b => (f b).snd) i
def defo (d : Fin g → Derivation A B B) (ε : B →+* T) (y : Fin g → M) : B →+* TrivSqZeroExt T M where
  toFun b := TrivSqZeroExt.inl (ε b) + TrivSqZeroExt.inr (∑ k, ε (d k b) • y k)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp [add_smul, Finset.sum_add_distrib]
  map_mul' a b := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
end Rep
section Main
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B} {ε : B →+* Ω}
end Main
end GlobalTheory.CompanionTheory.Ar.LieVB
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
end GlobalTheory.CompanionTheory.Ar


