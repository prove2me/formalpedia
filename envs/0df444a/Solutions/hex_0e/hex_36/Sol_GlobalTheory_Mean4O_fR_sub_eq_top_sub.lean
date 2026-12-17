-- Prove2me | solution 1 for GlobalTheory.Mean4O.fR_sub_eq_top_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:51.337483+00:00
-- url     : https://prove2.me/submissions/6a674657-9dfc-4d54-94aa-ebd717995341

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_Mean4O_MetricSwap_top_add_sub
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution : ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau) (T : Real0 Y) (B B' : ℝ) (c : Y.Comp) (u : GlobalTheory.Mean4.Wt Y) (s R : ℝ), (T.M c).Smooth ((T.F c).phR R u) → T.fR B c u s R - T.fR B' c u s R = (T.K B c).top (T.L B c u + s • T.a B c) - (T.K B' c).top (T.L B' c u + s • T.a B' c) := by
  intro D Y T B B' c u s R hg
  have hv : ∀ σ, LeviEq ((T.M c).A σ) ((T.K B c).c1 (T.L B c u + s • T.a B c) σ)
      ((T.K B' c).c1 (T.L B' c u + s • T.a B' c) σ) := by
    intro σ j y hy w
    rw [(T.K B c).isOneCochain_add _ _ σ j y hy w,
      Deg.leviAt_add _ ((T.K B c).firstChern_isPotential _ σ) ((T.K B c).firstChern_isPotential _ σ) j hy,
      (T.K B' c).isOneCochain_add _ _ σ j y hy w,
      Deg.leviAt_add _ ((T.K B' c).firstChern_isPotential _ σ) ((T.K B' c).firstChern_isPotential _ σ) j hy,
      T.c1_L B c u σ j y hy w, T.c1_L B' c u σ j y hy w,
      (T.K B c).firstChern_smul_leviEq _ _ σ j y hy w, (T.K B' c).firstChern_smul_leviEq _ _ σ j y hy w, Deg.leviAt_rsmul, Deg.leviAt_rsmul,
      T.firstChern_leviEq_constant B c σ j y hy w, T.firstChern_leviEq_constant B' c σ j y hy w]
  have key := MetricSwap.top_add_sub (T.K B c) (T.K B' c) _ _ _ hg hv
  unfold Real0.fR
  linarith
end GlobalTheory.Mean4O
