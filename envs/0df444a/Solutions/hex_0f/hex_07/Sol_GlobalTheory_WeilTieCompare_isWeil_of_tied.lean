-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.isWeil_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:14.156513+00:00
-- url     : https://prove2.me/submissions/cf529d31-5327-4cd4-925a-c240b5c38818

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_19.hex_a5.Thm_GlobalTheory_WeilTieCompare_actsBy_iff
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
import Theorems.hex_b0.hex_80.Thm_GlobalTheory_WeilTieCompare_impl_iff
import Theorems.hex_c6.hex_e8.Thm_GlobalTheory_WeilTieCompare_isChange_kap
import Theorems.hex_ce.hex_a3.Thm_GlobalTheory_WeilTieCompare_isDetAt_iff
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_WeilTieCompare_suppAt_iff
import Theorems.hex_55.hex_cf.Thm_GlobalTheory_WeilTieCompare_unit_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (Wl : WeilTied D X T) (hm : ExactModulus Wl) {A B : HSp D} (hr : A.rank < B.rank) {χA χB}
    (hs : SplittingKernelQuotients.IsSplitting A B (T.eChr χA) (T.eChr χB)) {E : X.Sch A B ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta Wl.ψ A B}
    (hE : ∀ Φ, Wl.evS A B Φ ∘ kap A B = E Φ) {N : SplittingKernelQuotients.Rep Wl.ψ A B}
    (hN : ∀ p Φ, E (Wl.om A B χA χB p Φ) = N p (E Φ)) : HeisenbergWeilMatrices.IsWeil Wl.ψ (T.eChr χA) (T.eChr χB) N := by
  have hκ := isChange_kap hr.le
  refine ⟨fun p => ?_, fun p f => ?_, fun f w => ?_, fun g hg h hh f => ?_, fun v e he p hg hh => ?_⟩
  · exact (impl_iff hκ hE (hN p) p.1 p.2).1 (Wl.om_heis A B χA χB hr.ne hs.resA hs.resB p.1 p.2)
  · obtain ⟨Φ, rfl⟩ := E.surjective f
    rw [← hN]
    exact (unit_iff hκ hE Wl.ψ_std.1 hr.le _ _).1 fun μ 𝓕 hμ hF =>
      Wl.om_unit A B χA χB hr.ne hs.resA hs.resB μ 𝓕 hμ hF p Φ
  · obtain ⟨Φ, rfl⟩ := E.surjective f
    refine (Wl.om_cont A B χA χB hr.ne hs.resA hs.resB Φ (kap A B w)).congr fun p => ?_
    rw [← hN, ← hE]; rfl
  · obtain ⟨Φ, rfl⟩ := E.surjective f
    rw [← hN]
    exact (ev_zero hE _).symm.trans ((Wl.om_aut A B χA χB hr.ne hs.resA hs.resB g hg h hh Φ).trans (ev_zero hE _))
  · obtain ⟨g, h⟩ := p
    rw [scalar_eq hr.le]
    exact (actsBy_iff hκ hE (hN _) e _).1 (hm A B χA χB hr hs.resA hs.resB v e he g h ((suppAt_iff he A g).2 hg)
      ((suppAt_iff he B h).2 hh) _ _ ((isDetAt_iff he.idem A g _).2 rfl) ((isDetAt_iff he.idem B h _).2 rfl))
end GlobalTheory.WeilTieCompare
