-- Prove2me | solution 1 for GlobalTheory.ThA.OrbSq.hs_orbJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:38:56.961161+00:00
-- url     : https://prove2.me/submissions/8242f9a0-7a6b-4ae0-95cf-06393a5fd4e1

import Mathlib
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ThresholdProductsBounded
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_16.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsOrbQuotWithDensity
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Theorems.hex_2a.hex_b4.Thm_GlobalTheory_ThA_OrbSq_hs_Cin
import Theorems.hex_a9.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_pt
import Theorems.hex_34.hex_84.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_stabilizer_decomp_unitary_mul_unipotent
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_2c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z_prime
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_70.hex_f2.Thm_Formalism_FourierDecayAlt_P_exists_isotropic_frame
import Theorems.hex_f8.hex_b8.Thm_Formalism_FourierDecayAlt_P_fibre_orbit_description
import Theorems.hex_ca.hex_3c.Thm_Formalism_FourierDecayAlt_P_isotropic_vectors_linear_indep
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.MainNotions.S GlobalTheory.ThA Formalism.QuantumDeterminants MeasureTheory Matrix
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.OrbSq
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.OrbJ
variable {k r : ℕ} (L : LocBessel k r) (Bs : B.RealPlaceData k r L.Wp L.Wq)
namespace GlobalTheory.ThA.OrbSq
theorem _root_.solution {ν' : Fin (2 * r + k + 1) → ℂ} {m₀ : B.Mat k r} (hb : D.IsBaseFrame Bs ν' m₀)
    (F : B.Mat k r → (L.Wq →L[ℂ] L.Wp)) (p : C.LPt) (hp : D.IsLocPt p (r + 1))
    (hG : 0 < D.ptG (Tz k r Bs.z * Tz k r Bs.z') r p) {g : B.Mat k r} (hg : g ∈ B.GV k r)
    (hZ : Zhat k r Bs.z Bs.z' g = D.ptMatN p (r + 1)) :
    ‖B.hsVec (D.orbJ Bs g (D.muR Bs g (hp.2 ▸ D.ptPerm p)) F)‖ ^ 2 = ‖B.hsVec (D.vecV Bs ν' m₀ F p)‖ ^ 2 := by
  obtain ⟨g₀, hg₀, hZ₀, hD₀⟩ := exists_isotropic_frame k r _ _ Bs ν' m₀ p hb hp hG
  rw [isotropic_vectors_linear_indep k r _ _ Bs ν' m₀ F p hp g₀ hb hG hg₀ hZ₀ hD₀]
  have hpos : 0 < Gf k r Bs.z Bs.z' g₀ := by
    rw [← ptG_spec k r Bs.z Bs.z' p _ hp hZ₀]; exact hG
  obtain ⟨s, hs, s', hs', hγs⟩ := fibre_orbit_description k r Bs.z Bs.z'
    ⟨Bs.k_pos, VV.std_vector_z Bs, VV.std_vector_z_prime Bs⟩ _ hg₀ g hg hpos (hZ₀.trans hZ.symm)
  obtain ⟨hA, hhA, nA, hnA, hfA, rfl⟩ := VV.stabilizer_decomp_unitary_mul_unipotent (VV.std_vector_z Bs) hs
  obtain ⟨hB, hhB, nB, hnB, hfB, rfl⟩ := VV.stabilizer_decomp_unitary_mul_unipotent (VV.std_vector_z_prime Bs) hs'
  subst hγs
  rw [← VV.orbJ_pt Bs p hp hg₀ hZ₀ hpos hhA hnA hfA hhB hnB hfB F, hs_Cin Bs hhA hhB]
end GlobalTheory.ThA.OrbSq
