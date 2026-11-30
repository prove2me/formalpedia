-- Prove2me | solution 1 for section5_dyadic_integer_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:17:26.482096+00:00
-- url     : https://prove2.me/submissions/177158cd-7539-4b9a-b880-4a4d15f93285

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_76.hex_f6.Def_Section5Verified_Section5FixedPointQuantization
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_f8.hex_33.Def_Section5Verified_Section5PhaseRecovery
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_a9.hex_b3.Def_Section5Verified_Section5QuantizedReconstruction
import Mathlib
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
import Theorems.hex_95.hex_a2.Thm_section5_integer_scaled_candidate
import Theorems.hex_d3.hex_e2.Thm_section5_power_column_estimator
import Theorems.hex_9c.hex_7d.Thm_section5_power_column_magnitude_bounds
import Theorems.hex_3a.hex_fb.Thm_section5_uniform_power_output_quantization
import Theorems.hex_d1.hex_5a.Thm_section5_unnormalized_real_recovery
section
set_option autoImplicit false

open ContinuousLinearMap InnerProductSpace

/-! Statistical operator error implies the real, sign-ambiguous direction guarantee
used by Theorem 5.6. This is the reconstruction guarantee; no efficient measurement
or classical eigenvector algorithm is assumed to have been constructed here. -/

theorem section5_complexify_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖section5_complexify w‖=‖w‖ := by
  have hs : ‖section5_complexify w‖^2=‖w‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,section5_complexify,WithLp.ofLp_toLp,
      Complex.norm_real]
  nlinarith [norm_nonneg w,norm_nonneg (section5_complexify w)]



end
section
set_option autoImplicit false

/-! Passing from a powered matrix column to its larger real/imaginary part needs
no square root in the algorithm. Normalization is used only in the guarantee. -/











theorem section5_power_real_reconstruction {n : ℕ} (hn : 1 ≤ n)
    (L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hL : IsSelfAdjoint L)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (k : ℕ)
    (hprec : 400*(n:ℝ)/ε ≤ (2:ℝ)^(k+1))
    (j : Fin n) (hmax : ∀ i, ‖(L^(k+1)) (section5_coordinate_ket i)‖ ≤
      ‖(L^(k+1)) (section5_coordinate_ket j)‖)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (herror : ‖L-InnerProductSpace.rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤ ε/1000) :
    let r := section5_larger_real_part ((L^(k+1)) (section5_coordinate_ket j))
    r ≠ 0 ∧ (‖NormedSpace.normalize r-w‖ ≤ ε/6 ∨ ‖NormedSpace.normalize r+w‖ ≤ ε/6) := by
  obtain ⟨hy,ζ,hζ,hclose⟩ := section5_power_column_estimator hn L hL ε hε hε' k hprec j hmax
    (section5_complexify w) (by rwa [section5_complexify_norm]) herror
  exact section5_unnormalized_real_recovery _ hy w hw ζ ε hε hε' hclose

end
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (A : Section5IntegerMatrix n) (q k f : ℕ)
    (hA : IsSelfAdjoint (A.dyadicOperator q))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hiter : 800*(n:ℝ)/ε ≤ (2:ℝ)^(k+1))
    (hbits : 144*(n:ℝ)^2*(4:ℝ)^(k+1)/ε ≤ (2:ℝ)^f)
    (j : Fin n)
    (hmax : ∀ i, (A.power (k+1)).columnScore i ≤ (A.power (k+1)).columnScore j)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (herror : ‖A.dyadicOperator q-rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤ ε/2000) :
    let r := ((2:ℝ)^((q+1)*(k+1)))⁻¹ •
      (WithLp.toLp 2 (fun i => ((A.power (k+1)).realCandidateAt j i:ℝ)))
    section5_quantize_vector f r ≠ 0 ∧
      (‖NormedSpace.normalize (section5_quantize_vector f r)-w‖ ≤ ε/6 ∨
        ‖NormedSpace.normalize (section5_quantize_vector f r)+w‖ ≤ ε/6) := by
  dsimp only
  rw [section5_integer_scaled_candidate]
  have hmax' := section5_dyadic_max_score_column A q (k+1) j hmax
  have hhalf : 0 < ε/2 := by positivity
  have hhalf' : ε/2 < 1 := by linarith
  have hiter' : 400*(n:ℝ)/(ε/2) ≤ (2:ℝ)^(k+1) := by
    convert hiter using 1; ring
  have herror' : ‖A.dyadicOperator q-rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤
      (ε/2)/1000 := by convert herror using 1; ring
  obtain ⟨hr0,hclose⟩ := section5_power_real_reconstruction hn (A.dyadicOperator q) hA
    (ε/2) hhalf hhalf' k hiter' j hmax' w hw herror'
  obtain ⟨hlo,hhi⟩ := section5_power_column_magnitude_bounds hn (A.dyadicOperator q) hA
    (section5_complexify w) (by rwa [section5_complexify_norm]) (ε/2000)
    (by positivity) (by linarith) herror k j hmax'
  obtain ⟨hz0,hround⟩ := section5_uniform_power_output_quantization hn _ (k+1) f
    hlo hhi ε hε hε' hbits
  refine ⟨hz0,?_⟩
  let r := section5_larger_real_part
    ((A.dyadicOperator q^(k+1)) (section5_coordinate_ket j))
  have hnorm : NormedSpace.normalize (((2:ℝ)^(k+1))⁻¹ • r)=NormedSpace.normalize r :=
    NormedSpace.normalize_smul_of_pos (by positivity) r
  change ‖NormedSpace.normalize (section5_quantize_vector f (((2:ℝ)^(k+1))⁻¹ • r))-
    NormedSpace.normalize (((2:ℝ)^(k+1))⁻¹ • r)‖ ≤ ε/24 at hround
  rw [hnorm] at hround
  rcases hclose with hminus | hplus
  · left
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (NormedSpace.normalize (section5_quantize_vector f (((2:ℝ)^(k+1))⁻¹ • r)))
      (NormedSpace.normalize r) w
    change ‖NormedSpace.normalize r-w‖ ≤ (ε/2)/6 at hminus
    linarith
  · right
    have htriangle := norm_sub_le_norm_sub_add_norm_sub
      (NormedSpace.normalize (section5_quantize_vector f (((2:ℝ)^(k+1))⁻¹ • r)))
      (NormedSpace.normalize r) (-w)
    simp only [sub_neg_eq_add] at htriangle
    change ‖NormedSpace.normalize r+w‖ ≤ (ε/2)/6 at hplus
    linarith
