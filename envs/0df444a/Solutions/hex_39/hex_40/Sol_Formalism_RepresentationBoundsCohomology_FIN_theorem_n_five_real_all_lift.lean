-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.FIN.theorem_n_five_real_all_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:17.260164+00:00
-- url     : https://prove2.me/submissions/89e53000-ef13-4e87-9eb8-e3a192d1070d

import Definitions.hex_05.hex_0c.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapEverySecondPlace
import Definitions.hex_53.hex_45.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealLift
import Definitions.hex_f9.hex_70.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_TheoremNFiveAllForms
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
import Theorems.hex_47.hex_27.Thm_Formalism_RepresentationBoundsCohomology_FIN_theorem_n_five_real_all_second
import Theorems.hex_4a.hex_01.Thm_Formalism_RepresentationBoundsCohomology_FIN_row_tb_of_w
import Theorems.hex_55.hex_3f.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNO2
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
set_option maxHeartbeats 8000000
namespace Formalism.RepresentationBoundsCohomology.FIN
theorem _root_.solution : TheoremNFiveRealAllLift := by
  intro ℓ _ O _ _ _ _ _ _ _ _ _ X X' T T' Z p q b h1 h2 d _ _ R' _ _ _ _ _ hdet Tc _ _ _ _ Ek Ω _ _ _ _ _
    r χ E e₁ δ ι _ _ colIdx hinj
    Aw pl Av j e' hE2 he1 π' ρπ hρπ t ht bl hbl ρk hsurj hblk _ _ _ _ hcard1 sE tE δO what₂ qs s H0
    Sha uT wT sT mT dT UT hEsum cols eO cB vδ N h0 c1
    L _ _ _ _ _ _ tens v₁ κ V _ _ _ _ _ _ iL qV Ff κz F Vo VS Io IS ε T₁ T₂ _ _ _ _ _ _ _ ρ₁ ρ₂ inc π
    γ lam VT VT' _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dat uD huD vD hpD heD Fs Hf₁ I γQ ζ ζO nQ u rr gI s₀ u₁ y
    _ _ _ _ HfW Hf₂ gR Im
    Pe _ _ _ _ _ _ ince eve heve PE _ _ _ _ _ _ incE evE hevE Hfe₁ HfE₁ HfE₂ uz
    hinjO hO hFr hA hcyc hinc hur hAv hreal hs1 hs2 hε hδ hδO hrr hse hsE hincE hact huz hu hLe hLE hrat0 hb1 hb3 hb4
    hFix hRows hC hOne hrest
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := hOne
  exact theorem_n_five_real_all_second ℓ O X X' T T' Z p q b h1 h2 d R' hdet Tc Ek Ω r χ E e₁ δ ι colIdx hinj Aw pl Av j e' hE2 he1
    π' ρπ hρπ t ht bl hbl ρk hsurj hblk hcard1 sE tE δO what₂ qs s H0 Sha uT wT sT mT dT UT hEsum
    L tens v₁ κ V iL qV Ff κz F Vo VS Io IS ε T₁ T₂ ρ₁ ρ₂ inc π
    γ lam VT VT' Dat uD huD vD hpD heD Fs Hf₁ I γQ ζ ζO nQ u rr gI s₀ u₁ y HfW Hf₂
    Pe ince eve heve PE incE evE hevE Hfe₁ HfE₁ HfE₂ uz
    hinjO hO hFr hA hcyc hinc hur hAv hreal hs1 hs2 hε hδ hδO hrr hse hsE hincE hact huz hu
    (fun l => srcNO2 ℓ O _ _ _ _ _ _ (hLe l)) (fun l => srcNO2 ℓ O _ _ _ _ _ _ (hLE l)) hrat0 hb1 hb3 hb4
    hFix hRows
    (fun c hc => ⟨(hC c hc).1, (hC c hc).2.1, (hC c hc).2.2.1, (hC c hc).2.2.2.1,
      fun w hw => ⟨((hC c hc).2.2.2.2.1 w hw).1, ((hC c hc).2.2.2.2.1 w hw).2.1,
        row_tb_of_w ℓ _ r χ E _ _ _ _ _ _ _ _ _ ((hC c hc).2.2.2.2.1 w hw).2.2⟩, (hC c hc).2.2.2.2.2⟩)
    ⟨o1, o2, o3, o4, o5, o6, fun w hw => ⟨(o7 w hw).1, row_tb_of_w ℓ _ r χ E _ _ _ _ _ _ _ _ _ (o7 w hw).2⟩, o8⟩
    hrest
end Formalism.RepresentationBoundsCohomology.FIN
