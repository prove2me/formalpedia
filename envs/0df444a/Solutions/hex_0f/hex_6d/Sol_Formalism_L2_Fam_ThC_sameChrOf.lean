-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.sameChrOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:16:29.836967+00:00
-- url     : https://prove2.me/submissions/04c68a10-73b4-4b17-9888-aeb217decb79

import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaC
import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_52.hex_e7.Def_Formalism_LocalToGlobal_JointCharacters_TauEEqEmbTau
import Definitions.hex_ef.hex_a8.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCX
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_8f.hex_39.Thm_Formalism_L2_Fam_ThC_cmpAt_incA
import Theorems.hex_64.hex_c3.Thm_Formalism_L2_Fam_ThC_fam_eq
import Theorems.hex_d0.hex_e1.Thm_Formalism_L2_JoinChr_plOf_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.Host Formalism.L2.JoinChr Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
variable {D : D7}
variable {C : CharFrame D} {nch : NChoice D} (Tp : TupTied D C nch)
variable (B : AdBC D)
variable {ψ : AddChar (AF D.host.F) ℂ} (Gc : ChrGaps B) (G : FormGaps D) (P : PerGaps ψ) (hE : ExpU D) (Om : WeilC ψ)
  (f : Free Om)
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hS : SpSig D) (hW : WittLow D) :
    SameChr (thetaCompatibilityOf G P hE Om (chrInOf Tp B Gc) f hS hW) (thetaChrOf Tp B Gc G P hE Om f) where
  idem := fun Q => ⟨B.Φ.symm (pairA D.host.E 0 (singleV D.host.E Q 1)), (B.idem Q _).2 (B.Φ.apply_symm_apply _)⟩
  fin := fun c Q e he k x hx => by
    classical
    have e1 : B.up x = localIdele D.host.E Q (atFin Q k) := by
      apply Units.ext
      show B.Φ (x : AE D) = _
      rw [hx, locE, RingEquiv.map_add, RingEquiv.map_mul, RingEquiv.map_sub, RingEquiv.map_one, B.inc, (B.idem Q e).1 he]
      refine Prod.ext ?_ ?_
      · show (1 : InfiniteAdeleRing D.host.E) + 0 * _ = 1
        rw [zero_mul, add_zero]
      · refine RestrictedProduct.ext _ _ fun v => ?_
        show (1 : v.adicCompletion D.host.E) + (Pi.single Q (1 : Q.adicCompletion D.host.E) : ∀ w : HeightOneSpectrum (𝓞 D.host.E),
            w.adicCompletion D.host.E) v * (algebraMap D.host.E (v.adicCompletion D.host.E) k - 1) =
          (Pi.mulSingle Q (algebraMap D.host.E (Q.adicCompletion D.host.E) k) : ∀ w : HeightOneSpectrum (𝓞 D.host.E),
            w.adicCompletion D.host.E) v
        by_cases h : v = Q
        · subst h
          rw [Pi.single_eq_same, Pi.mulSingle_eq_same, one_mul, add_sub_cancel]
        · rw [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h, zero_mul, add_zero]
    refine (B.toH_up c x).symm.trans ?_
    rw [e1]
    rfl
  inf := fun θ hθ c τ k x hx => by
    rw [plOf_eq hθ τ]
    obtain rfl := fam_eq hθ
    have e1 := B.up_inf τ (atInf (plE τ) k) x hx.1 hx.2.1 (hx.2.2.trans ((cmpAt_incA τ k).trans (embAt_alg τ k).symm))
    refine (B.toH_up c x).symm.trans ?_
    rw [e1]
    rfl
end Formalism.L2.Fam.ThC
