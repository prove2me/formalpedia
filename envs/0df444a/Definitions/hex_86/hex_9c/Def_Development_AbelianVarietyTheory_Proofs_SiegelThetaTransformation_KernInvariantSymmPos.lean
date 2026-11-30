-- Prove2me | Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:35.007176+00:00
-- url     : https://prove2.me/theorems/869c50a1-71e8-5732-8382-08d57b05168f
-- title:
--   Kern Invariant Symm Pos
-- statement:
--   Definitions and structural lemmas for Kern Invariant Symm Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.KernSym
noncomputable section
section Matrices
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ
def cj (M : Mat) : Mat := M.map conj
def mix (p : ℕ) (M N : Mat) : Mat := Matrix.of fun a c => if (a : ℕ) < p then M a c else N a c
def ptZ (κ : ℂ) (G S A : Mat) : Mat := (κ / 4) • ((A⁻¹ * S * A)ᵀ * G)
def expM (κ : ℂ) (G S A B : Mat) : Mat :=
  (-(κ / 2) * (κ / 2)) • (A⁻¹ᵀ * G * (imH (ptZ κ G S A))⁻¹ * G * B⁻¹)
end Matrices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
def mixV (τ : X.Ψ) (z w : Fin g → ℂ) : Fin r → ℂ := fun a =>
  if (a : ℕ) < X.p0 then z (idx.symm (τ, a)) else w (idx.symm (τ, a))
def kM (x₁ x₂ : Frame X.Ψ r) (τ : X.Ψ) : Matrix (Fin r) (Fin r) ℂ :=
  expM (τ.1 X.κ0) (X.Gm.map τ.1) (-sgnM X) (aLin X x₁ x₂ τ) (aAnti X x₁ x₂ τ)
def letterCoord (l : Harm.Var X.Ψ q0 X.p0 (Fin n)) : (Fin n → Fin g → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ)
    (idx.symm (rowOf X hr (l.1, l.2.1)))).comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin g → ℂ) l.2.2)
end
end GlobalTheory.SW.KernSym
namespace GlobalTheory.SW
end GlobalTheory.SW


