-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_proof_65b2910f11fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:30.332534+00:00
-- url     : https://prove2.me/submissions/305e4f09-b692-43d1-95cf-4c80d2a309d0

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
import Theorems.hex_ae.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483
import Theorems.hex_da.hex_67.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_dcc69e1217c6
import Theorems.hex_77.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_iff_966c71e2db1f
import Theorems.hex_e5.hex_34.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_smul_eq_zero_iff_177125101808
import Theorems.hex_08.hex_38.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_yFl_grFlV_fa3cc7d2daa2
import Theorems.hex_aa.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261
import Theorems.hex_9d.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_genLead_det_ne_zero_52410e766557
import Theorems.hex_24.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_minor_a29c537bcc59
import Theorems.hex_bf.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_image_eq_bf066ed7f80d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
theorem _root_.solution : FlagImageGrass.Statement := by
  intro Ψ _ _ N j hj hjN
  have hN : j + (N - j) = N := by omega
  rw [image_eq]
  ext F
  simp only [GroundTheory.Heights₂.Heights.grassIdeal, mCoordIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mConeMap_apply, Function.comp_apply]

  have ha : ∀ F : MvPolynomial (Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) ℤ,
      eval₂ (Int.castRingHom _) (fun p => C (yFl Ψ N (grFlV Ψ N j hj hjN p)) * X p.1 :
        _ → MvPolynomial (Fin (Fintype.card Ψ)) (ΩFl Ψ N)) F = 0 ↔
      eval₂ (Int.castRingHom _) (fun p => C (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det * X p.1 :
        _ → MvPolynomial (Fin (Fintype.card Ψ)) (MvPolynomial (Ψ × Fin N × Fin N) ℚ)) F = 0 := by
    intro F
    simp only [yFl_grFlV Ψ N j hN hj hjN]
    exact cone_map_eq_zero_iff (algebraMap (MvPolynomial (Ψ × Fin N × Fin N) ℚ) (ΩFl Ψ N))
      (IsFractionRing.injective _ _)
      (fun p : (Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) =>
        (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det) F

  have hb : ∀ F : MvPolynomial (Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) ℤ,
      eval₂ (Int.castRingHom _) (fun p => C (GroundTheory.Heights₂.Heights.grassCoord (Fintype.card Ψ) j (N - j) p) * X p.1 :
        _ → MvPolynomial (Fin (Fintype.card Ψ)) (GroundTheory.Heights₂.Heights.GrassField (Fintype.card Ψ) j (N - j))) F = 0 ↔
      eval₂ (Int.castRingHom _) (fun p => C (GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j) p) * X p.1 :
        _ → MvPolynomial (Fin (Fintype.card Ψ))
          (MvPolynomial (Fin (Fintype.card Ψ) × Fin j × Fin (N - j)) ℚ)) F = 0 :=
    fun F => cone_map_eq_zero_iff
      (algebraMap (MvPolynomial (Fin (Fintype.card Ψ) × Fin j × Fin (N - j)) ℚ)
        (GroundTheory.Heights₂.Heights.GrassField (Fintype.card Ψ) j (N - j)))
      (IsFractionRing.injective _ _) (GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j)) F
  rw [ha, hb]
  constructor
  · intro h
    have h' := cone_map_eq_zero (toOnePipe Ψ N j hN).toRingHom _ F h
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toOnePipe_minor] using h'
  · intro h
    have h' := cone_map_eq_zero (toFlag Ψ N j hN).toRingHom _ F h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toFlag_minor Ψ N j hN hj hjN] at h'
    rw [← ha]
    exact (cone_smul_eq_zero_iff (fun t => (genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t)).det⁻¹)
      (fun _ => inv_ne_zero (genLead_det_ne_zero Ψ N j hN _)) _ F).mp h'
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
