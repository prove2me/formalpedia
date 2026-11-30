-- Prove2me | Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:20:30.255437+00:00
-- url     : https://prove2.me/theorems/899c9320-2fb1-56ed-b4d7-9c2a4cf2b988
-- title:
--   Kernel Inverse Symmetry
-- statement:
--   Definitions and structural lemmas for Kernel Inverse Symmetry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelInverseSymmetry.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
def cK (k : I → ℕ) : ℝ := ∏ v, ((k v : ℝ) - 1) / (4 * Real.pi)
def T (k : I → ℕ) (p : X I × Gf) (γ : PG F) (y : D.Y) : ℂ :=
  D.ee ((D.rep y.1)⁻¹ * (D.j γ.out)⁻¹ * p.2) * (qq k p.1 (D.act γ.out y.2) * D.J k γ.out y.2)
def xH (_D : Dat F I Gf) (p : X I × Gf) : _D.Om := (p.2 : Gf ⧸ _D.H)
def zX (_D : Dat F I Gf) (p : X I × Gf) : _D.Xs := p.1
def invEquiv (ω x : D.Om) : {γ : PG F // γ • ω = x} ≃ {δ : PG F // δ • x = ω} where
  toFun γ := ⟨γ.1⁻¹, by rw [inv_smul_eq_iff, γ.2]⟩
  invFun δ := ⟨δ.1⁻¹, by rw [inv_smul_eq_iff, δ.2]⟩
  left_inv γ := Subtype.ext (inv_inv _)
  right_inv δ := Subtype.ext (inv_inv _)
end UpperTheory.Esk.KernelInverseSymmetry


