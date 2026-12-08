-- Prove2me | solution 4 for GlobalTheory.CompanionTheory.KFin.Flag.mem_pullLat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:30.525575+00:00
-- url     : https://prove2.me/submissions/756992f5-7352-4479-9014-7a02d98075df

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold pullLat; first | tauto | simp_all | grind | aesop)
