-- Prove2me | solution 1 for GlobalTheory.GSep.FrameExpEx.exists_frExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:10:09.484544+00:00
-- url     : https://prove2.me/submissions/2a66c937-5e2f-41ba-9434-88e616cd75e2

import Mathlib
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistAtEach
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_bf.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumFCompEquiv
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_30.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrExp
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigTorsFrame
import Definitions.hex_7c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsTermsDividingGroupLabelStatement
import Definitions.hex_42.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelKilledCharOfTorusLabelStatement
import Definitions.hex_f0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFramesSectionValuesRatioRootOfUnity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberTorusCharacterUniqueStatement
import Definitions.hex_1d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberLiesOverRescaleFramesStatement
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberExistsFrameExponent
import Theorems.hex_d3.hex_9a.Thm_GlobalTheory_GSep_FrameExpEx_torsFrame_ratio
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_10.hex_22.Thm_GlobalTheory_GSep_TwistTranslate_eq_yK_zeta_pow
import Theorems.hex_82.hex_e7.Thm_GlobalTheory_GSep_TwistTranslate_exists_rig_torsFrame
import Theorems.hex_51.hex_d7.Thm_GlobalTheory_GSep_TwistTranslate_over_translate
import Theorems.hex_97.hex_79.Thm_GlobalTheory_GSep_TwistTranslate_x_add
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d3.hex_ab.Thm_GlobalTheory_Poinc_Tors_Translate_over_translate
import Theorems.hex_7e.hex_f9.Thm_GlobalTheory_T_exists_level_killed_char_of_torus_label
import Theorems.hex_82.hex_d9.Thm_GlobalTheory_T_thetaMember_exists_terms_dividing_group_label
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_T_thetaMember_lies_over_rescale_frames
import Theorems.hex_98.hex_64.Thm_GlobalTheory_T_thetaMember_torus_character_unique
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_TorusExt_isTorusPtF_iff_eq
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_TorusExt_isTorusPtF_torusPt
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_UT_ThetaAverage_val_translate
import Theorems.hex_1e.hex_b3.Thm_GlobalTheory_UT_isTor_iff
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep
open GlobalTheory.UT.CoefBasic
open GlobalTheory GlobalTheory.GSep GlobalTheory.GSep.FrameExpEx
open GlobalTheory.GSep.TwistTranslate
attribute [local instance] GlobalTheory.TorusExt.gtGroup
namespace GlobalTheory.GSep.FrameExpEx
theorem _root_.solution : ∀ (I : Type) (X₁ : GlobalTheory.GSep.GSet) (z₁ : X₁.M.Z) (act : I → (X₁.ρ.P.A ⟶ X₁.ρ.P.A)) (x₀ : X₁.S.Gam), X₁.M.Div X₁.S.th x₀ z₁ → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (ev : X₁.M.Z.presheaf.stalk z₁ →+* V) (Y : Type) [AddCommGroup Y] (t : Y → V) (δ : I → Y → Y) (𝔪 : GlobalTheory.GSep.GMem X₁ z₁ act V ev Y t δ), ∀ a ∈ X₁.S.HH X₁.M z₁, ∀ τ ∈ X₁.S.TT X₁.M z₁, ∃ e : ℕ, GlobalTheory.GSep.TransTerms.FrExp 𝔪 a τ e := by
  intro I X₁ z₁ act x₀ hdiv V _ _ _ ev Y _ t δ 𝔪 a ha τ hτ
  obtain ⟨T, hT⟩ := GlobalTheory.T.thetaMember_exists_terms_dividing_group_label I X₁ z₁ act x₀ hdiv V ev Y t δ 𝔪 a ha
  obtain ⟨x, fr, th, w₀, s, g', w, hx, hfr, hth, hw₀, hs, hc, -⟩ := hT
  obtain ⟨χ₀, hχ₀, hyp⟩ := GlobalTheory.T.exists_level_killed_char_of_torus_label I X₁ z₁ act V ev Y t δ 𝔪 τ hτ
  have hT₀ : GlobalTheory.GSep.TransTerms.TorChar 𝔪 τ χ₀ := ⟨hχ₀, hyp⟩
  obtain ⟨ρA, hρA, htors⟩ := exists_rig_torsFrame 𝔪 x fr hx hfr
  have hg₀ : IsTor χ₀ (GlobalTheory.TorusExt.torusPt 𝔪.D.toPre (FractionRing V) (Additive.ofMul χ₀)) :=
    (isTor_iff _ _).2 (GlobalTheory.TorusExt.isTorusPtF_torusPt χ₀)
  obtain ⟨p, xτ, hpy, hpg, hq, hxτ⟩ := hyp _ hg₀
  have hadd := (GlobalTheory.TorusExt.isAdd_iff_eq (g' ()) (GlobalTheory.TorusExt.torusPt 𝔪.D.toPre (FractionRing V) (Additive.ofMul χ₀)) _).2 rfl
  have hb := (GlobalTheory.UT.ThetaAverage.val_translate hg₀ hadd).1
  obtain ⟨w₂, hw₂g, hw₂v⟩ : ∃ w₂ : Frm 𝔪.D.toPre (FractionRing V) 1 (g' () + GlobalTheory.TorusExt.torusPt 𝔪.D.toPre (FractionRing V) (Additive.ofMul χ₀)).b,
      w₂.IsGen ∧ ∀ z J, val w₂ (𝟙 _) z J = val (w ()) (𝟙 _) z J := by
    revert hb
    generalize (g' () + GlobalTheory.TorusExt.torusPt 𝔪.D.toPre (FractionRing V) (Additive.ofMul χ₀)).b = b
    rintro rfl
    exact ⟨w (), (hc ()).2.1, fun _ _ => rfl⟩
  obtain ⟨e₂, he₂, hov⟩ := over_translate 𝔪 w₀ hw₀ ρA hρA (x a) (fr a) (htors _)
    (g' ()) (w ()) (hc ()).1 (hc ()).2.1 (hc ()).2.2 χ₀ hχ₀ _ hg₀ p xτ hpy hpg hq _ hadd w₂ (fun z J _ => hw₂v z J)
    (x (a + τ)) (x_add 𝔪 x hx a τ xτ hxτ)
  have hN : 1 ≤ X₁.S.r * X₁.S.N := Nat.mul_pos X₁.S.r_pos (by have := X₁.S.N_ge; omega)
  obtain ⟨l, hl, hlv⟩ := torsFrame_ratio V 𝔪.A ρA hρA _ hN _ _ _ he₂ (htors (a + τ))
  obtain ⟨e, he⟩ := eq_yK_zeta_pow 𝔪 l hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at hl
    exact zero_ne_one hl
  refine ⟨e, ⟨χ₀, hT₀⟩, x, fr, th, w₀, s, g' (), w (), hx, hfr, hth, hw₀, hs, (hc ()).1, (hc ()).2.1, (hc ()).2.2, ?_⟩
  intro χ hχ g₀ hg₀' g'' hadd'' w'' _ hval
  obtain rfl : χ₀ = χ := GlobalTheory.T.thetaMember_torus_character_unique I X₁ z₁ act V ev Y t δ 𝔪 τ χ₀ χ hT₀ hχ
  obtain rfl : g₀ = GlobalTheory.TorusExt.torusPt 𝔪.D.toPre (FractionRing V) (Additive.ofMul χ₀) :=
    (GlobalTheory.TorusExt.isTorusPtF_iff_eq g₀ χ₀).1 ((isTor_iff _ _).1 hg₀')
  obtain rfl := (GlobalTheory.TorusExt.isAdd_iff_eq _ _ _).1 hadd''
  refine GlobalTheory.T.thetaMember_lies_over_rescale_frames I X₁ z₁ act V ev Y t δ 𝔪 w₀ _ w₂ w'' (x (a + τ)) e₂ (fr (a + τ)) l hl0 hlv (fun z J hJ => ?_) hov
  rw [hw₂v, hval z J hJ, he]
end GlobalTheory.GSep.FrameExpEx
