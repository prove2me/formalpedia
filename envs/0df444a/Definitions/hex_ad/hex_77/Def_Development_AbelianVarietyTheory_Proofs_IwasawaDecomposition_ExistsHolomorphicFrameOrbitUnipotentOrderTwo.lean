-- Prove2me | Definitions.hex_ad.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitUnipotentOrderTwo
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitUnipotentOrderTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:18:05.256888+00:00
-- url     : https://prove2.me/theorems/ad77c73d-5a5e-59fe-a7c2-12bde6f7b74b
-- title:
--   Exists Holomorphic Frame Orbit Unipotent Order Two
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Frame Orbit Unipotent Order Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameOrbitUnipotentOrderTwo.lean

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_af.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlaneStatement
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open scoped Matrix
namespace GlobalTheory.ShFam.OrbitUnip
def LinGrowth {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ v w : Fin N → ℂ, w ≠ 0 → ∃ L : (Fin N → ℂ) →ₗ[ℂ] ℂ, L w ≠ 0 ∧ ∃ C : ℝ, ∀ k : ℕ, ‖L (A ^ k *ᵥ v)‖ ≤ C * (1 + k)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} {X : Data E N} {T : ℝ} {M : ℕ}
  {γ : GL (Fin N) E} {x : ℂ → Frame X.Ψ N}
end GlobalTheory.ShFam.OrbitUnip


