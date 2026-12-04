-- Prove2me | solution 1 for Formalism.IndefR.FWT.thF_of_pins
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:49:40.708256+00:00
-- url     : https://prove2.me/submissions/90c02ca7-e2b1-49cd-b612-3c07de0ffd2f

import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.Datum Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
  {K' : Type} [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ)
namespace Formalism.IndefR.FWT
theorem _root_.solution {t : T0} {Cl : Type} [Fintype Cl] {h : Cl → GA D (Vc D i)} {c0' : VsV D i K' →ₛₗ[σ'] (R.cV i).W}
    {v₀ : (R.MW i (sg0 D A)).Vec} {thAd : (Cl → VsV D i K') → AutQ (Wc D i) → ℂ} (hP : PlaceEx R i t h c0')
    (hT : ThAdIs R i t h c0' v₀ thAd) (x₀ : A.fam.amb.FL i t) :
    ∃ x, Place R i t h c0' (jVx R i t x₀) x ∧ thAd x = onQ (Wc D i) (R.thF i t (jVx R i t x₀) v₀) :=
  (hP x₀).imp fun x hx => ⟨hx, hT (jVx R i t x₀) x hx⟩
end Formalism.IndefR.FWT
