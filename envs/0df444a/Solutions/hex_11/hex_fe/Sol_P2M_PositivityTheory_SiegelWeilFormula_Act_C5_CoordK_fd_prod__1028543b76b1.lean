-- Prove2me | solution 1 for P2M_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_fd_prod__1028543b76b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:55:23.677784+00:00
-- url     : https://prove2.me/submissions/3b26f279-e6a6-4eef-b70f-d81e9fcf00ff

import Definitions.hex_8a.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ContinuousCA
import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
namespace PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
theorem _root_.solution {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    {Γ : AddSubgroup X} {Δ : AddSubgroup Y}
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {s : Set X} {t : Set Y}
    (hs : IsAddFundamentalDomain Γ s μ) (ht : IsAddFundamentalDomain Δ t ν) :
    IsAddFundamentalDomain (Γ.prod Δ) (s ×ˢ t) (μ.prod ν) := by
  refine ⟨hs.nullMeasurableSet.prod ht.nullMeasurableSet, ?_, ?_⟩
  · have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hs.ae_covers
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae ht.ae_covers
    filter_upwards [h1, h2] with p hp1 hp2
    obtain ⟨⟨g, hg⟩, hgs⟩ := hp1
    obtain ⟨⟨d, hd⟩, hdt⟩ := hp2
    exact ⟨⟨(g, d), AddSubgroup.mem_prod.2 ⟨hg, hd⟩⟩, hgs, hdt⟩
  · intro g h hgh
    have key : (g : X × Y).1 ≠ (h : X × Y).1 ∨ (g : X × Y).2 ≠ (h : X × Y).2 := by
      by_contra hc
      push_neg at hc
      exact hgh (Subtype.ext (Prod.ext hc.1 hc.2))
    rcases key with h1 | h2
    · have hg : (g : X × Y).1 ∈ Γ := (AddSubgroup.mem_prod.1 g.2).1
      have hh : (h : X × Y).1 ∈ Γ := (AddSubgroup.mem_prod.1 h.2).1
      have hd : AEDisjoint μ ((⟨_, hg⟩ : Γ) +ᵥ s) ((⟨_, hh⟩ : Γ) +ᵥ s) :=
        hs.aedisjoint (fun e => h1 (congrArg Subtype.val e))
      refine (hd.preimage Measure.quasiMeasurePreserving_fst).mono ?_ ?_
      · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
        exact Set.vadd_mem_vadd_set hy
      · rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
        exact Set.vadd_mem_vadd_set hy
    · have hg : (g : X × Y).2 ∈ Δ := (AddSubgroup.mem_prod.1 g.2).2
      have hh : (h : X × Y).2 ∈ Δ := (AddSubgroup.mem_prod.1 h.2).2
      have hd : AEDisjoint ν ((⟨_, hg⟩ : Δ) +ᵥ t) ((⟨_, hh⟩ : Δ) +ᵥ t) :=
        ht.aedisjoint (fun e => h2 (congrArg Subtype.val e))
      refine (hd.preimage Measure.quasiMeasurePreserving_snd).mono ?_ ?_
      · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
        exact Set.vadd_mem_vadd_set hy
      · rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
        exact Set.vadd_mem_vadd_set hy
end PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
