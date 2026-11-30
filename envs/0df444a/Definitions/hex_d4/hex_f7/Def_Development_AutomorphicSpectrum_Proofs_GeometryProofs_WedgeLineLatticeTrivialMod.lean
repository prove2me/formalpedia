-- Prove2me | Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:00:56.401477+00:00
-- url     : https://prove2.me/theorems/d4f7d1f7-9845-4331-b2a1-64f640213f50
-- title:
--   Wedge Line Lattice Trivial Mod
-- statement:
--   Definitions and structural lemmas for Wedge Line Lattice Trivial Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WedgeLineLatticeTrivialMod.lean

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
section Alg
variable {Ω : Type} [Field Ω]
def UnitIn (R : Subring Ω) (a : Ω) : Prop := a ≠ 0 ∧ a ∈ R ∧ a⁻¹ ∈ R
def IntM (R : Subring Ω) {m n : Type} (M : Matrix m n Ω) : Prop := ∀ i j, M i j ∈ R
def CongM (R : Subring Ω) (ϖ : Ω) {m n : Type} (M N : Matrix m n Ω) : Prop :=
  ∀ i j, ∃ c ∈ R, M i j - N i j = ϖ * c
def frameDet {p q : ℕ} (J : Matrix (Fin (p + q)) (Fin p) Ω) (T : Matrix (Fin (p + q)) (Fin q) Ω) : Ω :=
  (fromCols (J.submatrix finSumFinEquiv id) (T.submatrix finSumFinEquiv id)).det
section Det
variable {p q : ℕ}
end Det
end Alg
section Lin
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
def Mat {N r : ℕ} (Jl : E →ₗ[Ω] (Fin N → Ω)) (v : Fin r → E) : Matrix (Fin N) (Fin r) Ω :=
  fun k i => Jl (v i) k
end Lin
section Pt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
structure Loc (A B : Lat ξ E) (ϖ : Ω) {N p q : ℕ} (J J' : Cpt ξ → (E →ₗ[Ω] (Fin N → Ω))) (x : Cpt ξ)
    (v : Fin p → E) (w : Fin q → E) (T : Matrix (Fin N) (Fin q) Ω) (y : Cpt ξ) : Prop where
  fa : A.IsFrameAt v y
  fb : B.IsFrameAt w y
  sa : SplitModAt A ϖ J x y
  sb : SplitModAt B ϖ J' x y
  orth : ∀ e ∈ A y, ∀ e' ∈ B y, dotProduct (J x e) (J' x e') / ϖ ∈ regAt ξ y
  ti : IntM (regAt ξ y) T
  tc : CongM (regAt ξ y) ϖ ((Mat (J' x) w)ᵀ * T) 1
section
variable {A B : Lat ξ E} {ϖ : Ω} {p q : ℕ} {J J' : Cpt ξ → (E →ₗ[Ω] (Fin (p + q) → Ω))}
  {x y : Cpt ξ} {v : Fin p → E} {w : Fin q → E} {T : Matrix (Fin (p + q)) (Fin q) Ω}
end
end Pt
section Main
end Main
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv


