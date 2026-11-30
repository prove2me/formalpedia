-- Prove2me | Definitions.hex_e5.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeSupport
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:45:56.758135+00:00
-- url     : https://prove2.me/theorems/e5614e8d-d0c5-5052-880c-584a3d7c047d
-- title:
--   Unipotent Hecke Support
-- statement:
--   Definitions and structural lemmas for Unipotent Hecke Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeSupport.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Topology
namespace GlobalTheory.CompanionTheory.QuotU
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def coset (U : Subgroup G) (r : G) : Set G := {x | r⁻¹ * x ∈ U}
def conjSet (H U : Subgroup G) (r : G) : Set H := {h | r⁻¹ * (h : G) * r ∈ U}
variable [MeasurableSpace G] [BorelSpace G]
noncomputable def rho {H : Subgroup G} (μH : Measure H) (U : Subgroup G) (Rp : Set G) (g : G) :
    ℝ≥0∞ :=
  ∑' r : Rp, (coset U (r : G)).indicator (fun _ => (μH (conjSet H U r))⁻¹) g
end Abstract
end GlobalTheory.CompanionTheory.QuotU


