-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.KFin.Flag.mem_pullLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:49.075694+00:00
-- url     : https://prove2.me/submissions/127c33e4-bb7a-43c7-8f71-11781ecd6dcd

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
theorem solution {𝔬 : Subring R} {p : V ≃ₗ[R] V} {L : Submodule 𝔬 V} {z : V} :
    z ∈ pullLat 𝔬 p L ↔ p z ∈ L := by 
  exact Iff.rfl
