-- Prove2me | Definitions.hex_ee.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms
-- name    : GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LatticePointPairForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:33:54.613549+00:00
-- url     : https://prove2.me/theorems/eeacf561-5c30-55df-ba0e-582ab58692d6
-- title:
--   Lattice Point Pair Forms
-- statement:
--   Definitions and structural lemmas for Lattice Point Pair Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/LatticePointPairForms.lean

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_a2.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_POneBlockStandard
import Definitions.hex_5a.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LineDegreeBundleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open NumberField Matrix TensorProduct ComplexAt
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K]
def stdLatticeWith (K : Type) [Field K] [NumberField K] (i : ℕ) (H : (K →+* ℂ) → Matrix (Fin i) (Fin i) ℂ)
    (hH : ∀ σ, (H σ).PosDef) (hc : ∀ σ, H (ComplexEmbedding.conjugate σ) = (H σ).map (starRingEnd ℂ)) :
    HermLattice K i where
  lattice := (HermLattice.standard K i).lattice
  fg := (HermLattice.standard K i).fg
  span_eq := (HermLattice.standard K i).span_eq
  metric := H
  posDef := hH
  conj := hc
def pairForms {d i N : ℕ} (om : Module.Basis (Fin d) ℤ (𝓞 K)) (e : Fin d × Fin i ≃ Fin (N + 1)) :
    Fin (N + 1) → Fin i → K :=
  fun b ↦ Pi.single (e.symm b).2 (om (e.symm b).1 : K)
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close


