-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.formalDegreeBound_of_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:29:28.21992+00:00
-- url     : https://prove2.me/submissions/bb314a69-d42d-4c9f-8c73-dc3a1e0fddf3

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
import Theorems.hex_56.hex_a4.Thm_Formalism_MainNotions_StandardLattice_formal_degree_of_eq
import Theorems.hex_01.hex_96.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_finCast
import Theorems.hex_de.hex_a7.Thm_Formalism_MainNotions_StandardLattice_formal_degree_finCast
import Theorems.hex_94.hex_54.Thm_Formalism_MainNotions_StandardLattice_abs_param_sup_finCast
import Theorems.hex_cd.hex_c2.Thm_Formalism_MainNotions_StandardLattice_count_plus_finCast
import Theorems.hex_35.hex_41.Thm_Formalism_MainNotions_StandardLattice_count_minus_finCast
import Theorems.hex_df.hex_1c.Thm_Formalism_MainNotions_StandardLattice_gapAtLeast_finCast
import Theorems.hex_75.hex_02.Thm_Formalism_MainNotions_StandardLattice_param_vector_eq_line_param
import Theorems.hex_7a.hex_80.Thm_Formalism_MainNotions_StandardLattice_sign_vector_eq_line_sign
import Theorems.hex_3b.hex_a1.Thm_Formalism_MainNotions_StandardLattice_count_plus_line_sign
import Theorems.hex_7b.hex_fe.Thm_Formalism_MainNotions_StandardLattice_count_minus_line_sign
import Theorems.hex_c7.hex_bf.Thm_Formalism_MainNotions_StandardLattice_line_param_harish_chandra
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_67.hex_60.Thm_Formalism_MainNotions_StandardLattice_dimV_eq_fdegHC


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
open Formalism.MainNotions.S MeasureTheory
open scoped InnerProductSpace
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (C3 : ℝ) : TowerRallisLemma D C3 := by
  intro hAll hT hEx ep0 he1 he2 ρ hgap
  obtain ⟨H, i1, i2, σ, hDS, hF⟩ := hEx ρ
  have hcs : CompleteSpace H := hDS.1
  have hnt : Nontrivial H := hDS.2.1
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hHC := line_param_harish_chandra D ρ
  have hdt := (hT _ (epsSH D.R) (lamSH D.R (D.hc ρ)) hHC H σ hDS).2
  have hp : ((Finset.univ.filter (fun a => epsSH D.R a = true)).card : ℝ) = (pY D : ℝ) := by
    have : (Finset.univ.filter (fun a => epsSH D.R a = true)).card = nPlus (epsSH D.R) := rfl
    rw [this, sign_vector_eq_line_sign, count_plus_finCast, count_plus_line_sign]
  have hq : ((Finset.univ.filter (fun a => epsSH D.R a = false)).card : ℝ) = (qY D : ℝ) := by
    have : (Finset.univ.filter (fun a => epsSH D.R a = false)).card = nMinus (epsSH D.R) := rfl
    rw [this, sign_vector_eq_line_sign, count_minus_finCast, count_minus_line_sign]
  have hN : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) = (D.R.r : ℝ) := by rw [dimS_eq]
  have hg' : Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamSH D.R (D.hc ρ)) (gap3 D C3 ep0) := by
    rw [sign_vector_eq_line_sign, param_vector_eq_line_param]; exact gapAtLeast_finCast _ _ _ _ hgap
  have key := hAll _ (epsSH D.R) (lamSH D.R (D.hc ρ)) ep0 (gap3 D C3 ep0) H σ w hHC hg'
    (by rw [hN]; exact he1) he2
    (by rw [hp, hq, hN]; unfold gap3; rw [Nat.cast_min]) hDS hw
  rw [formal_degree_of_eq _ σ _ hF w hw, hp, hq, hN, hdt] at key
  rw [← dimV_eq_fdegHC _ hHC.1] at key
  rw [sign_vector_eq_line_sign, param_vector_eq_line_param, dim_weyl_finCast, formal_degree_finCast, abs_param_sup_finCast] at key
  refine ⟨key.1, ?_⟩
  have e : ((pY D : ℝ) * (qY D : ℝ)) = ((pY D * qY D : ℕ) : ℝ) := by push_cast; rfl
  rw [e, Real.rpow_natCast] at key
  exact key.2
end Formalism.MainNotions.StandardLattice
