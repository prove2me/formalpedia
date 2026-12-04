-- Prove2me | solution 1 for Formalism.MainNotions.N.KTate.finX_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:08:10.274758+00:00
-- url     : https://prove2.me/submissions/c6eb5228-370a-499f-9dcb-62f761d8d38c

import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Definitions.hex_cd.hex_be.Def_Formalism_AdmissibleDesigns_CohomZeroEquivContinuous
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
import Definitions.hex_32.hex_49.Def_Formalism_AdmissibleDesigns_MemIntegralSpanIffImage
import Theorems.hex_a8.hex_63.Thm_Formalism_MainNotions_N_KTate_finDim_of_tate
import Theorems.hex_85.hex_2c.Thm_Formalism_MainNotions_N_KTate_compact_G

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
open Classical Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.NG
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KTate
open Formalism.MainNotions.N.KHf
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.NG
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
namespace Formalism.MainNotions.N.KTate
theorem _root_.solution (hFin : LargeLevelLemmas.tateH1FinitenessAtPlacesOver i) (hO : Formalism.MainNotions.N.LitGoodO) (x' : X') (l : K.Col i dc)
    (hc : KDim.ContX i dc r χ x' l) : KDim.FinX i dc r χ x' l := by
  letI := evalModO i (R' := R') x'
  haveI := evalTower i (R' := R') x'
  have hn := KDim.col_over i dc l
  obtain ⟨⟨_, hdvr, hfr⟩, -, -, htop, hopen⟩ := hO (D.nd.l i) (D.nbr i _ hn).LL
  haveI := hdvr
  haveI := hfr
  haveI := htop
  haveI := compact_G i hn
  exact finDim_of_tate (KDim.grepX i dc r χ x' l hc) hopen
    (fun LA => hFin _ hn (TruncatedSeriesCountingIdentities.CoefExt.self i _ hn) _ LA) (Br.PD D.loc D.nbr i _ hn)
end Formalism.MainNotions.N.KTate
