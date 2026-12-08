-- Prove2me | Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInvariantLogarithm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T06:55:45.516737+00:00
-- url     : https://prove2.me/theorems/38e75cf9-15ce-5183-a612-f81e2049fcae
-- title:
--   Exists Invariant Logarithm
-- statement:
--   Definitions and structural lemmas for Exists Invariant Logarithm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsInvariantLogarithm.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_bf.hex_12.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SCoordStatementPf
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul mat hermC sgn)
open ReciprocityTheory.ChartRestriction.G
open scoped ComplexOrder
namespace GlobalTheory.FrameLog
variable {N : ℕ}
def Par (p : ℕ) (g : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  g.det ≠ 0 ∧ ∀ a c : Fin N, (c : ℕ) < p → ¬ (a : ℕ) < p → g a c = 0
section Keeps
open scoped Matrix.Norms.Elementwise
variable {p : ℕ} {Ω : Set (Matrix (Fin N) (Fin N) ℂ)} {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
end Keeps
section Ring
variable {A : Type} [Ring A] {e y m b m' : A}
end Ring
def pr (N p : ℕ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun a => if (a : ℕ) < p then 1 else 0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (X : Data E N)
def Good (τ : X.Ψ) (m : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  m.det ≠ 0 ∧ ∀ v : Fin N → ℂ, v ≠ 0 → (∀ a : Fin N, ¬ (a : ℕ) < X.p0 → v a = 0) →
    0 < (hermC τ.1 X.Gm (m *ᵥ v) (m *ᵥ v)).re
variable {X}
def graph (p : ℕ) (y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (1 - pr N p) * y * (pr N p * y * pr N p + (1 - pr N p))⁻¹ * pr N p
section Hol
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {U : Set V} {M M' : V → Matrix (Fin N) (Fin N) ℂ}
def HolOn (M : V → Matrix (Fin N) (Fin N) ℂ) (U : Set V) : Prop := ∀ i j, DifferentiableOn ℂ (fun x => M x i j) U
end Hol
def ofMat (m : X.Ψ → Matrix (Fin N) (Fin N) ℂ) : Frame X.Ψ N := fun τ i j => m τ i j
end GlobalTheory.FrameLog


