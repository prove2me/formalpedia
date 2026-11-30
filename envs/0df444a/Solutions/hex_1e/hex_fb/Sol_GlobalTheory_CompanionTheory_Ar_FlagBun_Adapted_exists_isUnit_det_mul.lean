-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted.exists_isUnit_det_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:45.602915+00:00
-- url     : https://prove2.me/submissions/35536de5-0f6d-46e2-8dfe-dee3433c703b

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegral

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
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (v : ι → Fin r → R)
    (h : LinearIndependent (ResidueField R) (fun a i => residue R (v a i))) :
    ∃ Q : Matrix ι (Fin r) R, IsUnit (Q * Matrix.of (fun i a => v a i)).det := by
  classical
  let Mb : Matrix (Fin r) ι (ResidueField R) := Matrix.of fun i a => residue R (v a i)
  have hker : LinearMap.ker (Matrix.toLin' Mb) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    rw [Matrix.toLin'_apply] at hm
    have hsum : ∑ a, m a • (fun i => residue R (v a i)) = 0 := by
      funext i
      have hmi := congrFun hm i
      simp only [Matrix.mulVec, dotProduct, Mb, Matrix.of_apply, Pi.zero_apply] at hmi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      calc ∑ a, m a * residue R (v a i) = ∑ a, residue R (v a i) * m a :=
            Finset.sum_congr rfl fun a _ => mul_comm _ _
        _ = 0 := hmi
    funext a
    exact Fintype.linearIndependent_iff.mp h m hsum a
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' Mb) hker
  have hQM : LinearMap.toMatrix' g * Mb = 1 := by
    rw [← LinearMap.toMatrix'_toLin' Mb, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  choose Q hQ using fun a i => IsLocalRing.residue_surjective (LinearMap.toMatrix' g a i)
  refine ⟨Matrix.of Q, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
  have e1 : (Matrix.of Q).map (residue R) = LinearMap.toMatrix' g := by
    ext a i
    simp [hQ]
  have e2 : (Matrix.of fun i a => v a i).map (residue R) = Mb := by
    ext i a
    simp [Mb]
  rw [e1, e2, hQM, Matrix.det_one]
  exact one_ne_zero
end GlobalTheory.CompanionTheory.Ar.FlagBun.Adapted
