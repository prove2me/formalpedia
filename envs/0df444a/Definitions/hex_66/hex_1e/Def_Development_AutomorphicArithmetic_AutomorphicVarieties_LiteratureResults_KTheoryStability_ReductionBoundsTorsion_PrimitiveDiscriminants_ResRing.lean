-- Prove2me | Definitions.hex_66.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_ResRing
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_ResRing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:32:43.365306+00:00
-- url     : https://prove2.me/theorems/661e5cfb-c53f-4e09-aeda-350ec003e0c7
-- title:
--   Res Ring
-- statement:
--   Definitions and structural lemmas for Res Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PrimitiveDiscriminants/ResRing.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Kronecker
namespace PositivityTheory.KB.LargePrimeDiscriminant
variable {R S : Type} [CommRing R] [CommRing S]
noncomputable def resRing (d n : ℕ) (ρ : S →+* Matrix (Fin d) (Fin d) R) :
    Matrix (Fin n) (Fin n) S →+* Matrix (Fin (d * n)) (Fin (d * n)) R :=
  ((Matrix.reindexAlgEquiv R R ((Equiv.prodComm (Fin n) (Fin d)).trans finProdFinEquiv)).toRingEquiv.toRingHom.comp
    (Matrix.compRingEquiv (Fin n) (Fin d) R).toRingHom).comp ρ.mapMatrix
noncomputable def res (d n : ℕ) (ρ : S →+* Matrix (Fin d) (Fin d) R) :
    GL (Fin n) S →* GL (Fin (d * n)) R :=
  Units.map (resRing d n ρ).toMonoidHom
end PositivityTheory.KB.LargePrimeDiscriminant


