-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Font.negX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:55:44.395187+00:00
-- url     : https://prove2.me/submissions/29c592be-3b61-4797-89bd-cfb6fe35fbfd

import Definitions.hex_8d.hex_f1.Def_Formalism_AdmissibleDesigns_MultVZeroOfSubsingleton
import Definitions.hex_7c.hex_bc.Def_Formalism_AdmissibleDesigns_LocCont
import Definitions.hex_0b.hex_78.Def_Formalism_AdmissibleDesigns_MsContW
import Definitions.hex_16.hex_5b.Def_Formalism_AdmissibleDesigns_IsDROfWpIso
import Theorems.hex_a9.hex_4e.Thm_Formalism_MainNotions_N_K_Font_phiX_equiv
import Theorems.hex_f8.hex_72.Thm_Formalism_MainNotions_N_K_Font_mrTw_eq
import Theorems.hex_22.hex_c7.Thm_Formalism_MainNotions_N_K_Font_wp_font
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_71.hex_b6.Thm_Formalism_MainNotions_N_K_Font_multV_mat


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
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (g0 : GE D.nd)
  (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
namespace Formalism.MainNotions.N.K.Font
theorem _root_.solution (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) (hDec : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π)
    (hCont : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (hρ : Continuous fun g => rhoO D.nd i ρ π g)
    (hD : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0
      eB e₁ s Dd) (x' : Dd.X') (l : K.Col i dc) :
    KDim.NegX i dc Dd.r Dd.χ ρ π x' l := by
  intro τ a ha
  have h1 := multV_mat (Br.PD D.loc D.nbr i _ (col_over i dc l)) (MrTw i r (col_over i dc l) (Dd.p x')) _
    (phiL i Dd x' (col_over i dc l)) (phiX_equiv i dc r π g0 eB e₁ s Dd hD x' _ (col_over i dc l)) τ a
  have h2 := (hG2 _ (col_over i dc l) (TruncatedSeriesCountingIdentities.CoefExt.self i _ (col_over i dc l))).1.2.1 τ (Dd.p x') π a
  have h3 := (wp_font i r ρ π hF hG2 hDec hCont hρ (col_over i dc l)).2 τ a ha
  rw [← mrTw_eq] at h3
  exact h1.trans (h2.trans h3)
end Formalism.MainNotions.N.K.Font
