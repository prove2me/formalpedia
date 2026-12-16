-- Prove2me | solution 1 for GlobalTheory.TwFam.Witness.exists_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:43:23.468075+00:00
-- url     : https://prove2.me/submissions/db9cf95c-2218-4707-9abb-58f45a8531c4

import Mathlib
import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ed.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOneBis
import Theorems.hex_df.hex_4a.Thm_GlobalTheory_TwFam_Small_hasAdicSum_self
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_TwFam_ExpandsIn_iff_expandsAt
import Theorems.hex_48.hex_de.Thm_GlobalTheory_TwFam_Witness_of_integral
import Theorems.hex_34.hex_a4.Thm_GlobalTheory_TwFam_Witness_exists_secE
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_TwFam_Witness_finite_of_expandsAt
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_1f.hex_7c.Thm_GlobalTheory_ThetaSectionTest_exists_isTheta_of_dvr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_61.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_integral_exp
import Theorems.hex_70.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_leading_expansion_term_ne_zero
import Theorems.hex_b0.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_nonzero_of_isTheta
import Theorems.hex_03.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_terms_vanish
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwFam
variable {R : Type} [CommRing R] [IsDomain R]
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
open GlobalTheory.TwFam.Witness
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
namespace GlobalTheory.TwFam.Witness
theorem _root_.solution {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (maximalIdeal V)} {A : PolAV (Sp (FractionRing V))} {G : Over (Sp V)} [GrpObj G] [IsCommMonObj G]
    (U : Unif (maximalIdeal V) D A G) (a : D.toPre.P.A ⟶ D.toPre.P.A) (h h' : D.toPre.X →+ D.toPre.X) :
    ∃ f : ∀ β, SecT D.toPre a (1 : ℕ) 0 β, HasAdicSum (maximalIdeal V) (w := id) f f ∧ TFE h h' f ∧
      ¬ Van (maximalIdeal V) (f 0) 0 ∧ ∀ (e : ℕ) (b : thickObj V (maximalIdeal V) e G ⟶ thickObj V (maximalIdeal V) e G),
        ∃ τ : SecE U.toUnifPre b (1 : ℕ) 0, ExpandsIn U.toUnifPre τ (w := id) f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨ϑ, hϑ, -⟩ := GlobalTheory.ThetaSectionTest.exists_isTheta_of_dvr GlobalTheory.allSixLaws.1 V D A G U
  obtain ⟨F, g, -, x, f⟩ := integral_exp rfl U ϑ
  have hv := terms_vanish hϖ rfl F g f
  have h1 : Out.scal (DegPre.BF D.toPre (FractionRing V)).hom (1 : V) = 1 := by unfold Out.scal; rw [map_one, map_one]
  let Φ : Mum.IntFam (maximalIdeal V) D.toPre 1 := ⟨F, g, fun α => h1 ▸ f α, fun e => finite_of_expandsAt U.toUnifPre (x e)⟩
  obtain ⟨s, hs, hw, hsm, hfe⟩ := of_integral Φ a h h'
  have hn : ¬ Mum.VanMod (maximalIdeal V) (g 0) 0 := leading_expansion_term_ne_zero rfl U ϑ (nonzero_of_isTheta rfl U hϑ) g (x 0) hv
  refine ⟨s, hsm.hasAdicSum_self, hfe, fun H => hn ((hw 0 0).1 H), fun e b => ?_⟩
  obtain ⟨τ, hτ⟩ := exists_secE U.toUnifPre b ϑ
  exact ⟨τ, (ExpandsIn.iff_expandsAt U.toUnifPre e 1 b a ϑ g τ hτ s hs).2 (x e)⟩
end GlobalTheory.TwFam.Witness
