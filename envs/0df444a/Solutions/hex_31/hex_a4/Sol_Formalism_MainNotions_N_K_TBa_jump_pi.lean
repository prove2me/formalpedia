-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.jump_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:56:00.565187+00:00
-- url     : https://prove2.me/submissions/321f94bd-2ae9-47d4-ba50-dbf8c9a7479c

import Definitions.hex_f5.hex_13.Def_Formalism_AdmissibleDesigns_YtRepZero
import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Theorems.hex_7f.hex_67.Thm_Formalism_MainNotions_N_K_TBa_msW_eq
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_N_K_TBa_fd_of_crys
import Theorems.hex_85.hex_05.Thm_Formalism_MainNotions_N_K_TBa_jump_of_mult
import Theorems.hex_5d.hex_62.Thm_Formalism_MainNotions_N_K_TBa_mult_pos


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (π : D.nd.X i)
  (Dd : Formalism.RepresentationBoundsCohomology.ringDataObjects.RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (Formalism.MainNotions.N.RepresentationBoundsCohomology.blk D.R))
variable {i dc r Dd}
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (hF : TruncatedSeriesCountingIdentities.FontaineAtPlacesOverL i) (hG2 : TruncatedSeriesCountingIdentities.admG2 i r ρ π) {w : HeightOneSpectrum (𝓞 D.host.E)}
    (hw : w ∈ placesOver D.host.E (D.nd.l i)) (hc : MsContW i r hw) (x : D.nd.X i) (τ) (a : ℤ)
    (hx : IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x)) τ a) :
    IsJumpV (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw π)) τ a := by
  have hFs := hF w hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)
  have hMs : ∀ y, IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw y)) := fun y => by
    rw [msW_eq]
    exact (hG2 w hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).2 y
  have hfd : FiniteDimensional ↥(TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL.1
      ↥(DdR (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x))) :=
    fd_of_crys (Br.PD D.loc D.nbr i w hw) hFs (matG (O := ↥(OL (TruncatedSeriesCountingIdentities.CoefExt.self i w hw).LL)) (MsW i r hw) hc x) (hMs x)
  have hp := mult_pos (Br.PD D.loc D.nbr i w hw) (matRep (MsW i r hw x)) τ a hx
  have heqm := (hG2 w hw (TruncatedSeriesCountingIdentities.CoefExt.self i w hw)).1.2.1 τ x π a
  rw [← msW_eq, ← msW_eq] at heqm
  exact jump_of_mult _ _ τ a (by rw [← heqm]; exact hp.ne')
end Formalism.MainNotions.N.K.TBa
