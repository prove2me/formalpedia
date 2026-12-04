-- Prove2me | solution 1 for GlobalTheory.ZH.IntegralSum.hasSum_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:58:34.423389+00:00
-- url     : https://prove2.me/submissions/d83f03b3-70ce-43ee-9b73-c6ed0a35d220

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_c4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteValues
import Definitions.hex_cb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestFieldFiniteOverPadicStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_84.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelPoint
import Theorems.hex_c9.hex_bd.Thm_GlobalTheory_ZH_IntegralSum_mk_cpt
import Theorems.hex_c6.hex_39.Thm_P2M_GlobalTheory_ZH_IntegralSum_top_le_wchart__7a3532abc5ff
import Theorems.hex_ae.hex_5c.Thm_P2M_GlobalTheory_ZH_IntegralSum_level_O__a9c94c350561
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FormalValue_toStkA_map_valR
import Theorems.hex_a9.hex_c6.Thm_GlobalTheory_FormalValue_top_le_comp
import Theorems.hex_75.hex_0d.Thm_GlobalTheory_FormalValue_top_le_secChart
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_ZH_IntegralSum_hasSum_of_levels
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IntegralSum
open GlobalTheory.FormalValue Filter Topology ReciprocityTheory.ChartRestriction.G.DVR
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p} (u : ρ.UTest p y₀)
namespace GlobalTheory.ZH.IntegralSum
theorem _root_.solution (c : Sp (OO p) ⟶ u.G.left) (b₀ : Sp (OO p) ⟶ u.D.toPre.P.A.left)
    (ce : ∀ e, Sp (OO p ⧸ u.lev e) ⟶ (thickObj u.V (IsLocalRing.maximalIdeal u.V) e u.G).left)
    (hce : ∀ e, ce e ≫ fGl (IsLocalRing.maximalIdeal u.V) u.G e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ c)
    (hbe : ∀ e, ce e ≫ pGl u.U.toUnifPre e = spMap (Ideal.Quotient.mk (u.lev e)) ≫ b₀)
    {jL : u.U.LG.L.ι} (hL : ⊤ ≤ c ⁻¹ᵁ u.U.LG.L.U jL) (d : u.D.toPre.P.A.left → u.D.toPre.P.L.ι)
    (hd : ∀ y, y ∈ u.D.toPre.P.L.U (d y)) (x : u.D.toPre.X → OO p)
    (hx : ∀ e χ, Ideal.Quotient.mk (u.lev e) (x χ) = valR (ce e) _
      (((u.U.gt e).t χ).s (fun i => d ((b₀ ≫ u.D.toPre.Oφ (𝟙 _) χ i) (cpt _)))).val)
    (ω : PadicAlgCl p) (ωe : ℕ → OO p) (hω : Tendsto (fun e => (ωe e : PadicAlgCl p)) atTop (𝓝 ω))
    (hωe : ∀ e, Ideal.Quotient.mk (u.lev e) (ωe e) = wVal u.U.toUnifPre e (ce e) jL (d (b₀ (cpt _))))
    {k : ℕ} (σ : H0 u.U.LG.L k) (f : ∀ α, u.D.toPre.SecB k α) (hE : ∀ e, u.U.toUnifPre.ExpandsAt e k σ f) :
    HasSum (fun α => ((valR b₀ _ ((f α).f (fun i => d ((b₀ ≫ u.D.toPre.famφB α i) (cpt _)))) * x α : OO p) :
      PadicAlgCl p)) (ω ^ k * (secVal u.U.toUnifPre σ c jL : OO p)) := by
  obtain ⟨r, h0, h1, h2⟩ := exists_lev_norm u
  refine hasSum_of_levels h0 h1 _ (fun e => ((ωe e ^ k * secVal u.U.toUnifPre σ c jL : OO p) : PadicAlgCl p)) _
    ((hω.pow k).mul_const _) fun e => ?_
  obtain ⟨F, hF⟩ := expandsAt_val u.U.toUnifPre e k σ f (hE e)
  refine ⟨F, fun T hT => ?_⟩
  let J : (Sp (OO p ⧸ u.lev e) ⟶ u.D.toPre.P.A.left) → u.D.toPre.P.L.ι := fun ψ => d (ψ (cpt _))
  have hJ : Good u.D.toPre.P.L (cpt (OO p ⧸ u.lev e)) J := fun ψ => hd _
  have eJ : ∀ ψ : Sp (OO p) ⟶ u.D.toPre.P.A.left, J (spMap (Ideal.Quotient.mk (u.lev e)) ≫ ψ) = d (ψ (cpt _)) :=
    fun ψ => congrArg (fun y => d (ψ y)) (mk_cpt u e)
  have hM : ⊤ ≤ b₀ ⁻¹ᵁ u.D.toPre.P.L.U (d (b₀ (cpt _))) := (top_le_iff_cpt _ _).2 (hd _)
  obtain ⟨H₀, H₁⟩ := hF _ (ce e) (cpt _) J hJ
  have H := H₁ jL ((congrArg (fun q => q (cpt _) ∈ u.U.LG.L.U jL) (hce e)).mpr (top_le_comp hL _ trivial))
  rw [hbe e] at H₀
  rw [hbe e, hce e, eJ, Finset.sum_subset hT (fun α _ hα => by rw [H₀ α hα, zero_mul])] at H
  rw [← AddSubmonoidClass.coe_finset_sum, ← AddSubgroupClass.coe_sub]
  refine h2 e _ (Ideal.Quotient.eq.1 (toStkA_injective ?_))
  rw [map_mul, map_pow, hωe, map_mul, map_pow, map_sum, map_sum]
  refine (congrArg₂ (· * ·) ?_ (toStkA_map_valR _ c _ _ (top_le_secChart hL) _)).trans
    (H.trans (Finset.sum_congr rfl fun α _ => ?_))
  · rw [Units.val_pow_eq_pow_val]
    exact congrArg (· ^ k) (toStkA_valR _ _ _ (top_le_wchart' u c b₀ ce hce hbe hL hM e) _)
  · rw [map_mul, map_mul, hx e α,
      sval_of (f α) _ _ J (fun i => d ((b₀ ≫ u.D.toPre.famφB α i) (cpt _))) (fun i => by rw [Category.assoc, eJ]),
      val_of (tG u.U.toUnifPre e α) _ _ J (fun i => d ((b₀ ≫ u.D.toPre.Oφ (𝟙 _) α i) (cpt _)))
        (fun i => by rw [level_Oφ u b₀ _ (hbe e), eJ])]
    refine (congrArg₂ (· * ·) (toStkA_map_valR _ b₀ _ _ ((top_le_iff_cpt _ _).2
      (Set.mem_iInter.2 fun i => hd ((b₀ ≫ u.D.toPre.famφB α i) (cpt _)))) _) (toStkA_valR _ _ _ ((top_le_iff_cpt _ _).2
      (Set.mem_iInter.2 fun i => ?_)) _)).symm
    have := hJ (ce e ≫ Oφl u.U.toUnifPre e α i)
    rw [show J (ce e ≫ Oφl u.U.toUnifPre e α i) = _ by rw [level_Oφ u b₀ _ (hbe e), eJ]] at this
    exact this
end GlobalTheory.ZH.IntegralSum
