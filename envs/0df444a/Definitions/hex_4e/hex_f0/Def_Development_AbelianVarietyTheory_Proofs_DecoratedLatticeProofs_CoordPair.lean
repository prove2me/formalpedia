-- Prove2me | Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoordPair
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoordPair
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:44:30.695794+00:00
-- url     : https://prove2.me/theorems/4ef0c633-52e3-5b6f-bfd9-ae53c475e208
-- title:
--   Coord Pair
-- statement:
--   Definitions and structural lemmas for Coord Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CoordPair.lean

import Mathlib
import Definitions.hex_81.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HermCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory.SWC
noncomputable section
namespace GlobalTheory.HermSD
def coordPair {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
    (σ : E →ₐ[F] E) (n : ℕ) (x y : (Fin n → R) × ({p : Fin n × Fin n // p.1 < p.2} → R ⊗[F] E)) : R :=
  ∑ a, x.1 a * y.1 a + ∑ p, Algebra.trace R (R ⊗[F] E) (sigR R σ (x.2 p) * y.2 p)
end GlobalTheory.HermSD


