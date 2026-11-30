-- Prove2me | Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
-- name    : Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:50:54.647628+00:00
-- url     : https://prove2.me/theorems/6ca3e2e8-5151-49c0-bdb0-3abafdb14fad
-- title:
--   Ker Incl On
-- statement:
--   Definitions and structural lemmas for Ker Incl On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/KerInclOn.lean

import Mathlib
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
def TwoTerm (A x : ℝ) : Prop := hsDev D u ≤ A * (d0 D u : ℝ) ^ 2 / D.what₂.Dstar + x * (d0 D u : ℝ)
def mfL (L : ℝ) : ℝ := (D.R.m : ℝ) ^ 5 * D.R.f * L
def kfk : ℝ := (D.R.k : ℝ) * D.R.f * Real.log D.R.k
def SDiag (L C : ℝ) : Prop :=
  TwoTerm D u (4 * (Real.exp (C * mfL D L) + 1)) (4 * Real.exp (-(kfk D / 2)) + 2 * Real.exp (-kfk D))
def Small (L C : ℝ) : Prop := (d0 D u : ℝ) ≤ D.what₂.Dstar * Real.exp (-(2 * C * mfL D L))
def eDiag (L C : ℝ) : ℝ := 8 * Real.exp (-(C * mfL D L)) + 6 * Real.exp (-(kfk D / 2))
def RankMu : Prop :=
  (d0 D u : ℝ) = ((D.mem u).A.duStar : ℝ) * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f
def Road1At : Prop := ∃ e δ : ℝ, DiagS D u e ∧ KerIncl D u ∧ RamBig D u δ ∧ 2 * e < 1 - δ
def cK : ℝ := (c0 D.s u * c0 D.s u) ^ (-(1 / 2 : ℝ))
def KerInclOn (Rw : Submodule ℂ D.s.HH) : Prop :=
  ∃ FF : (D.mem u).A.Mram →ₗ[ℂ] D.s.Cu u, Function.Injective FF ∧
    ∀ φ : (D.mem u).A.Mram, PhiC (D.mem u).C (D.mem u).A (D.mem u).P φ = 0 → ∀ y ∈ Rw, ⟪y, D.s.Pu u (FF φ)⟫_ℂ = 0
def BadMass (Rw : Submodule ℂ D.s.HH) (η : ℝ) : Prop :=
  cK D u * hsNormSq ((Rwᗮ).starProjection.comp (D.s.Pu u)) ≤ η * (d0 D u : ℝ)
def Road2At : Prop :=
  ∃ (Rw : Submodule ℂ D.s.HH) (e η δ : ℝ), 0 ≤ e ∧ 0 ≤ η ∧ DiagS D u e ∧ BadMass D u Rw η ∧ KerInclOn D u Rw ∧ RamBig D u δ ∧
    2 * (Real.sqrt e + Real.sqrt η) ^ 2 < 1 - δ
namespace Pts
variable (F : Pts)
def EvSome (Q : ℝ → ∀ D : D7, D.what₂.Word → Prop) : Prop := ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ i : F.Ix x, ∃ u, Q x (F.D x i) u
def EvAll (Q : ℝ → ∀ D : D7, D.what₂.Word → Prop) : Prop := ∃ x₀ : ℝ, ∀ x, x₀ ≤ x → ∀ (i : F.Ix x) u, Q x (F.D x i) u
end Pts
end GlobalTheory.Core.Rk
end


