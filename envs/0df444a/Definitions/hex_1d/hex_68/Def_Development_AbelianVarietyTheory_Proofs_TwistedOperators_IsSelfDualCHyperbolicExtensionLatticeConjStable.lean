-- Prove2me | Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T13:35:59.060492+00:00
-- url     : https://prove2.me/theorems/1d68e637-f9c9-5d20-b216-32c04eb3207b
-- title:
--   Is Self Dual CHyperbolic Extension Lattice Conj Stable
-- statement:
--   Definitions and structural lemmas for Is Self Dual CHyperbolic Extension Lattice Conj Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HypLattice
section General
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def idealSum (Y : HSpace E) {ρ : ℕ} (v : Fin ρ → Y.V) (J : Fin ρ → FractionalIdeal (𝓞 E)⁰ E) :
    Submodule (𝓞 E) Y.V :=
  ⨆ i : Fin ρ, (J i : Submodule (𝓞 E) E).map ((LinearMap.toSpanSingleton E Y.V (v i)).restrictScalars (𝓞 E))
variable {Y : HSpace E} {ρ : ℕ}
structure IsHyp (Y : HSpace E) (U : Submodule E Y.V) (e f : Fin ρ → Y.V) : Prop where
  ee : ∀ i j, Y.hT (e i) (e j) = 0
  ff : ∀ i j, Y.hT (f i) (f j) = 0
  fe : ∀ i j, Y.hT (f i) (e j) = if i = j then 1 else 0
  mem : ∀ y, y ∈ U ↔ ∀ i, Y.hT (e i) y = 0 ∧ Y.hT (f i) y = 0
variable {U : Submodule E Y.V} {e f : Fin ρ → Y.V}
end General
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents Formalism.L2.Herm
variable {D : D7}
end GlobalTheory.HypLattice


