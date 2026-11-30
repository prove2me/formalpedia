-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.smul_AAp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:14.372949+00:00
-- url     : https://prove2.me/submissions/6d525afb-de4b-422b-bcad-f2cae9f90967

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_ab.hex_25.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_smul_Kl
import Theorems.hex_75.hex_a9.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_unifO_pow_eq
import Theorems.hex_4b.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ordA_unif_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hC : Q.InCurve) (e : ℕ) (m m' : PtsG G la → ℕ)
    (h : ∀ ζ, m' ζ ≤ m ζ + e * ep (unifO X la G.N) ζ) {x : WK X la G.w wF (a0 D j T)} (hx : x ∈ Q.AAp T m') :
    unifO X la G.N ^ e • x ∈ Q.AAp T m := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x0, ⟨hx0, hb0⟩, rfl⟩ := hx
    have hc := unifO_pow_eq (X := X) (G := G) (la := la) e
    set c : Kp X la G.N := algebraMap (Op X la G.N) (Kp X la G.N) (unifO X la G.N ^ e) with hcdef
    have hh : ∀ β, hasse X la G.w β ((c • x0 : ↥(HK X la G.w wF)) : Lw X la G.w) =
        c • hasse X la G.w β (x0 : Lw X la G.w) := fun β => by
      rw [hc]; exact hasse_smul_Kl β _ _
    have hx1 : ∀ β : Idx D j G.N →₀ ℕ, β.sum (fun _ n => n) ≤ a0 D j T - 1 →
        hasse X la G.w β ((c • x0 : ↥(HK X la G.w wF)) : Lw X la G.w) ∈ HK X la G.w wF := fun β hβ => by
      rw [hh]; exact (c • (⟨_, hx0 β hβ⟩ : ↥(HK X la G.w wF))).2
    refine Submodule.subset_span ⟨c • x0, ⟨hx1, fun β hβ ζ => ?_⟩, ?_⟩
    · rw [show (⟨hasse X la G.w β ((c • x0 : ↥(HK X la G.w wF)) : Lw X la G.w), hx1 β hβ⟩ : ↥(HK X la G.w wF)) =
        c • ⟨hasse X la G.w β (x0 : Lw X la G.w), hx0 β hβ⟩ from Subtype.ext (hh β), LinearMap.map_smul_of_tower,
        ordA_unif_smul Q hC]
      refine le_trans ?_ (add_le_add le_rfl (hb0 β hβ ζ))
      rw [← WithTop.coe_add]
      refine WithTop.coe_le_coe.2 ?_
      have := h ζ
      push_cast
      have h2 : ((m' ζ : ℕ) : ℤ) ≤ (m ζ : ℤ) + (e : ℤ) * (ep (unifO X la G.N) ζ : ℤ) := by exact_mod_cast this
      linarith
    · rw [LinearMap.map_smul_of_tower]
      rfl
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul r a _ ih => rw [smul_comm]; exact Submodule.smul_mem _ r ih
end Formalism.MainNotions.Gaps.EtaleWeightGaps
