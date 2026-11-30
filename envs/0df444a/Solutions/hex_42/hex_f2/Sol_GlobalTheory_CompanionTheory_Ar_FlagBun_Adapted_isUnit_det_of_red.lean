-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.isUnit_det_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:03:01.160553+00:00
-- url     : https://prove2.me/submissions/998f0384-1858-4b39-ab20-601484302fca

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral
import Theorems.hex_1e.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Adapted_exists_isUnit_det_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
open IsLocalRing
variable {K : Type} [Field K] (R : Subring K) [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
theorem _root_.solution {r : ℕ} (v : Fin r → Fin r → R)
    (h : LinearIndependent (ResidueField R) (fun a i => residue R (v a i))) :
    IsUnit (Matrix.of (fun i a => v a i)).det := by
  obtain ⟨Q, hQ⟩ := exists_isUnit_det_mul R v h
  rw [Matrix.det_mul] at hQ
  exact isUnit_of_mul_isUnit_right hQ
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
