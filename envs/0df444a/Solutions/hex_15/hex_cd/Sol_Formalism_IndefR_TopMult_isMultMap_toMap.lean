-- Prove2me | solution 1 for Formalism.IndefR.TopMult.isMultMap_toMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:02:33.471337+00:00
-- url     : https://prove2.me/submissions/2c88acb0-6a02-4598-8deb-5065edfd396c

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_ba.hex_4b.Thm_Formalism_IndefR_TopMult_lift_symm_toMap_apply
import Theorems.hex_bc.hex_e7.Thm_Formalism_IndefR_TopMult_isAutFunDef_phiF
import Theorems.hex_2c.hex_d4.Thm_Formalism_IndefR_TopMult_toMap_lev
import Theorems.hex_41.hex_9d.Thm_Formalism_IndefR_TopMult_toMap_equiv
import Theorems.hex_43.hex_8d.Thm_Formalism_IndefR_TopMult_toMap_cont
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
open Classical
namespace Formalism.IndefR.TopMult
theorem _root_.solution (hc : c.Is) (hpr : IsDualPair θ M c pr) (hθ : IsInfFam θ) (hsm : AutFunDefIffSm D)
    (hsig : V.SigOK) (hdef : V.IsDefinite)
    (hani : ∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), ¬ IsIsoFrame V C)
    (hfd : ∀ τ, FiniteDimensional ℂ (M.H τ)) (hU : OpenLev V J' χ') {J : Set (GA D V)} {χ : GA D V → ℂ}
    (hlev : ∀ k ∈ J, k ∈ GfC V ∧ ∃ hk : (finHom V).rangeRestrict k ∈ J', χ k = χ' ⟨_, hk⟩)
    (hF : F ∈ Bridge.AdForms (Bridge.ratF V) c.coef.ρ J' χ') :
    IsMultMap θ M J χ (PiTensorProduct.lift.symm (c.toMap pr F)) := by
  have e : ∀ v, PiTensorProduct.lift.symm (c.toMap pr F) v = phiF (pr := pr) F (PiTensorProduct.tprod ℂ v) :=
    lift_symm_toMap_apply F
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun τ g hg v w hw => ?_, toMap_cont hfd F⟩
  · rw [e]; exact (hsm θ hθ V hsig hdef _).1 (isAutFunDef_phiF hc hU hF _)
  · intro r C hC; exact (hani r C hC).elim
  · rw [e]; exact toMap_lev hc hF hlev _
  · rw [e, e]; funext x; exact toMap_equiv hpr τ g hg v w hw x
end Formalism.IndefR.TopMult
