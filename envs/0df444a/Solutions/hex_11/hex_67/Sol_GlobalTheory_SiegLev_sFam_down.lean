-- Prove2me | solution 1 for GlobalTheory.SiegLev.sFam_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:36:56.926751+00:00
-- url     : https://prove2.me/submissions/3f7beb22-956e-4aff-92b0-be8f8ef27ca4

import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInclusionCyclotomicAwayRingFiniteEtaleStatement
import Definitions.hex_6e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelLevelLoweringQuotientFamilyStatement
import Definitions.hex_98.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelQuotientFamilyLocalPointsEqOfObjectStatement
import Definitions.hex_7d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelLoweringQuotientRepresentsReducedStatement
import Definitions.hex_44.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySiegelFamilyOfDivisorLevelSamePrimes
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_a5.hex_60.Thm_GlobalTheory_T_exists_inclusion_cyclotomicAwayRing_finite_etale
import Theorems.hex_93.hex_41.Thm_GlobalTheory_T_nonempty_siegelLevelLoweringQuotientFamily
import Theorems.hex_8d.hex_bd.Thm_GlobalTheory_T_siegelLevelLoweringQuotient_represents_reduced
import Theorems.hex_57.hex_29.Thm_GlobalTheory_T_siegelQuotientFamily_local_points_eq_of_object
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegLev
namespace GlobalTheory.SiegLev
theorem _root_.solution : ∀ h n N : ℕ, 3 ≤ n → Odd N → n ∣ N → (∃ a, N ∣ n ^ a) → Nonempty (SFam h N (zetaAway N)) →
    Nonempty (SFam h n (zetaAway n)) := by
  intro h n N hn hN hnN hpow ⟨F⟩
  have hN0 : N ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hN)
  obtain ⟨j, hinj, hζ, hfes⟩ := GlobalTheory.T.exists_inclusion_cyclotomicAwayRing_finite_etale n N hN0 hnN
  obtain ⟨hfin, het, hsurj⟩ := hfes hpow
  obtain ⟨Q⟩ := GlobalTheory.T.nonempty_siegelLevelLoweringQuotientFamily h n N F j hn hN hnN hζ hfin het
  exact ⟨{
    X := Q.X
    s := Q.s
    smooth := Q.smooth
    qproj := Q.qproj
    univ := Q.univ
    princ := Q.princ
    rep := fun S s' c hred hdense hpr =>
      GlobalTheory.T.siegelLevelLoweringQuotient_represents_reduced h n N F j Q hn hN hnN hinj hζ hfin het hsurj S s' c hred hdense hpr
    inj := fun R _ _ x y s' c hs h₁ h₂ =>
      GlobalTheory.T.siegelQuotientFamily_local_points_eq_of_object h n N _ _ (zetaAway n) (zetaAway N) F j Q R x y s' c hs h₁ h₂ }⟩
end GlobalTheory.SiegLev
