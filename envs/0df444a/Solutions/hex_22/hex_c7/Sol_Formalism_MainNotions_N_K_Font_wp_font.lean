-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.wp_font
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:53:36.761245+00:00
-- url     : https://prove2.me/submissions/9ee43a78-5965-4639-a3eb-9ccdfb44f45a

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
import Theorems.hex_99.hex_8f.Thm_Formalism_MainNotions_N_K_Font_chiRat_cont
import Theorems.hex_96.hex_89.Thm_P2M_Formalism_MainNotions_N_K_Font_locC_cont__4c6c76f09fdb
import Theorems.hex_f8.hex_72.Thm_Formalism_MainNotions_N_K_Font_mrTw_eq
import Theorems.hex_24.hex_bc.Thm_Formalism_MainNotions_N_K_Font_decomp_at
import Theorems.hex_78.hex_db.Thm_Formalism_MainNotions_N_KOrb_loc_cont
import Theorems.hex_a1.hex_f3.Thm_Formalism_MainNotions_N_KOrb_msContW
import Theorems.hex_91.hex_56.Thm_Formalism_MainNotions_N_KOrb_wpO_cont
import Theorems.hex_9b.hex_4b.Thm_Formalism_MainNotions_N_K_Font_decomp_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Font
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf Formalism.MainNotions.N.KDim NumberField IsDedekindDomain Formalism.NG Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π)
    (hCont : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (hρ : Continuous fun g => rhoO D.nd i ρ π g)
    {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : w ∈ placesOver D.host.E (D.nd.l i)) :
    IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π))) ∧
      ∀ (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw) (a : ℤ), a < 0 →
        multV (Br.PD D.loc D.nbr i w hw) (matRep (Kf := Br.LL D.nbr i w hw) (TBa.MsW i r hw π)) τ a =
          multV (Br.PD D.loc D.nbr i w hw) (matRep (Br.loc D.nbr i w hw (WpO D.nd i ρ π))) τ a := by
  obtain ⟨e', he'⟩ := decomp_at i r ρ π hDec hw
  have hMsc : ∀ j, Continuous (MsC i hw j) := fun j => locC_cont' i _ (chiRat_cont i _) hw _
  have hWc : Continuous ⇑(Br.loc D.nbr i w hw (WpO D.nd i ρ π)) :=
    KOrb.loc_cont i hw _ (KOrb.wpO_cont i ρ π hρ)
  have hc0 := (hG2 _ hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).2 π
  rw [mrTw_eq] at hc0
  have hc : IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (Kf := Br.LL D.nbr i w hw) (TBa.MsW i r hw π)) := hc0
  have hJ : ∀ (j : Fin D.R.t) (τ : Br.Kw D.nbr i w hw →ₐ[ℚ_[D.nd.l i]] Br.LL D.nbr i w hw) (b : ℤ),
      IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsC i hw (id j))) τ b → 0 ≤ b := by
    intro j τ b hb
    have hj := j.2
    have h := ((hG2 _ hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).1.2.2.2.1 ((j : ℕ) + 1) (by omega) (by omega) τ b).1 hb
    rw [h]
    push_cast
    omega
  exact decomp_neg (O := Br.OLL D.nbr i w hw) (Br.PD D.loc D.nbr i w hw) (MsC i hw) (by exact hF _ hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)) hMsc
    (TBa.matG (TBa.MsW i r hw) (KOrb.msContW i r hCont hw) π)
    (TBa.matG (fun _ : Unit => Br.loc D.nbr i w hw (WpO D.nd i ρ π)) (fun _ => hWc) ()) id e' he' hc hJ
end Formalism.MainNotions.N.K.Font
