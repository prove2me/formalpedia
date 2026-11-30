-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.lastLine_of_massAndDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:17:37.306616+00:00
-- url     : https://prove2.me/submissions/f72e9954-d1c0-48ff-b0e4-31fb89c8eb69

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_e4.hex_03.Def_Formalism_GL3MeanSquares_GenusMassVolumeResults
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Theorems.hex_52.hex_54.Thm_Formalism_MainNotions_StandardLattice_line_param_strictAnti
import Theorems.hex_fc.hex_83.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_pos_of_strictAnti
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_StandardLattice_local_index_nonneg
import Theorems.hex_a8.hex_c3.Thm_Formalism_MainNotions_StandardLattice_volume_eq_mass_at_rank
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (C3 : ℝ) (h2v : VolumeEqMass₂ D) (h3 : PointsLemma D C3) : DstarLowerFromGap D C3 := by
  intro hgap
  unfold DstarLow DstarD DstarP
  rw [volume_eq_mass_at_rank D h2v]
  have hm : 0 < massI D D.R.r := by rw [← volume_eq_mass_at_rank D h2v]; exact D.vol_pos _
  have hI : 0 ≤ idxSig D (D.host.g 0) (D.host.g 1) := by
    unfold idxSig idxRowLoc
    exact mul_nonneg (pow_nonneg (local_index_nonneg _ _ _) _) (pow_nonneg (local_index_nonneg _ _ _) _)
  have hr : Real.exp (-(D.R.r : ℝ)) ≤ 1 / 3 := by
    have h2 : (2 : ℝ) ≤ D.R.r := by
      have := D.R.k_ge; have := D.R.r_eq; have := D.R.two_le_m
      exact_mod_cast (by omega : 2 ≤ D.R.r)
    have h5 : (3 : ℝ) ≤ Real.exp (D.R.r : ℝ) := by
      have := Real.add_one_le_exp (D.R.r : ℝ); linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h5
  have hp : (2 / 3 : ℝ) ^ D.R.f * ∏ ρ, dimV (rowLam D ρ) ≤ ∏ ρ, D.dsig ρ := by
    rw [← D.what₂.card_Tau, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun ρ _ => mul_nonneg (by norm_num) (dim_weyl_pos_of_strictAnti _ (line_param_strictAnti D ρ)).le) fun ρ _ => ?_
    have := (h3 (1 / 3) hr (by norm_num) ρ (hgap ρ)).1
    linarith
  calc (2 / 3 : ℝ) ^ D.R.f * massI D D.R.r * idxSig D (D.host.g 0) (D.host.g 1) * ∏ ρ, dimV (rowLam D ρ)
      = massI D D.R.r * idxSig D (D.host.g 0) (D.host.g 1) * ((2 / 3 : ℝ) ^ D.R.f * ∏ ρ, dimV (rowLam D ρ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (mul_nonneg hm.le hI)
end Formalism.MainNotions.StandardLattice
