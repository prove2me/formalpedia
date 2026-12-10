-- Prove2me | Definitions.hex_2e.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_GramExponentArithmetic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:52:34.453754+00:00
-- url     : https://prove2.me/theorems/2e462957-1c72-5e40-ac1a-75a2b1d0c4e4
-- title:
--   Gram Exponent Arithmetic
-- statement:
--   Definitions and structural lemmas for Gram Exponent Arithmetic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/GramExponentArithmetic.lean

import Definitions.hex_37.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickCore
import Definitions.hex_b4.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Imports
import Definitions.hex_99.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_BinomCombFOnFinset
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
import Definitions.hex_79.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SizeStep
import Definitions.hex_90.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_JointEIntList
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f9.hex_fd.Thm_Formalism_GM_DimensionMonotonicity_GlW_chain
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
section Mk
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
abbrev segmentLetterCount : ZMod Fr.J → ℕ := fun j => (Fr.LLset (segZ j)).card
variable (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]
def mkDt (dPl : TL Fr.J (segmentLetterCount Fr) r → ℕ) (th : ∀ j : ZMod Fr.J, Fin (segmentLetterCount Fr j + 1) → ℝ) (thL : ZMod Fr.J → Fin r → ℝ)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) (cP : ℕ) (hcP : 1 ≤ cP)
    (ga : (TL Fr.J (segmentLetterCount Fr) r × Fin r →₀ ℕ) → O) (hu : ∀ al, IsUnit (ga al))
    (hdig : ∀ k : ℕ, 1 ≤ k → ∀ ε : Bool, ∃ lam : (TL Fr.J (segmentLetterCount Fr) r × Fin r →₀ ℕ) →₀ O,
        (∀ m ∈ lam.support, (m.sum fun _ e => e) ≤ 6 * k) ∧
        ∀ al : TL Fr.J (segmentLetterCount Fr) r × Fin r →₀ ℕ,
          geQ (vK p ((if ε then algebraMap O (KK O) (ga al) else (algebraMap O (KK O) (ga al))⁻¹) -
            binomCombF (K := KK O) lam al)) (k : ℝ)) :
    SignedChainData p O r Fr.J where
  nL := segmentLetterCount Fr
  sgn := fun j l => decide (Even (llPos Fr (segZ j) l.val))
  d := dPl
  gP := fun j _ => (Fr.fr (segZ j + 1) (r - 1) - Fr.fr (segZ j) (r - 1)).toNat
  nch := fun j => segmentLetterCount Fr j + 1
  chain := fun j i => {x | x.isRight} ∪ {x | ∃ l : Fin (segmentLetterCount Fr j), x = Sum.inl l ∧ l.val < i.val}
  chain_mono := by
    intro j a b hab
    have hab' : a.val < b.val := hab
    refine ⟨?_, ?_⟩
    · rintro x (hx | ⟨l, rfl, hl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨l, rfl, lt_trans hl hab'⟩
    · intro h
      have hb := b.isLt
      have ha : a.val < segmentLetterCount Fr j := by omega
      have := h (Or.inr ⟨⟨a.val, ha⟩, rfl, hab'⟩ : Sum.inl ⟨a.val, ha⟩ ∈ _)
      rcases this with hx | ⟨l, hl, hl2⟩
      · simp at hx
      · have : l = ⟨a.val, ha⟩ := (Sum.inl.inj hl).symm
        subst this
        exact lt_irrefl _ hl2
  chain_w := fun j i m => Or.inl rfl
  th := th
  sl := fun j i => 3 / 8 * slU Fr p deg Y k (segmentLetterCount Fr) j i.val
  thL := thL
  thL_pos := hthL
  ga := ga
  ga_unit := hu
  ga_dig := hdig
  c := cP
  one_le_c := by exact_mod_cast hcP
end Mk
section Mk2
variable {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) [NeZero Fr.J] (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ)
  (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : ℕ} [NeZero K]
def JPOK' {J : ℕ} [NeZero J] (nL : ZMod J → ℕ) (LL : Letters (TL J nL r)) (dNo : TL J nL r → ℕ)
    (ka : ZMod J → ℕ → Fin K → ℤ) (e : Module.End (KK O) (MvPolynomial (TL J nL r × Fin K) (KK O))) : Prop :=
  IsJProj (fun i : (Σ j : ZMod J, Fin (nL j + r + 1)) => glOps (KK O) K LL (NSet nL i.1 i.2.val))
    {fun i => ka i.1 i.2.val} e ∧
  (∀ F G, fock (e F) G = fock F (e G)) ∧
  (∀ F ∈ Pol (KK O) K dNo, e F ∈ Pol (KK O) K dNo ∧
    (InBB (O := O) p F → InBB (O := O) p (((p : KK O) ^ DnoOf (K := K) p nL dNo) • e F))) ∧
  ∀ F (i : (Σ j : ZMod J, Fin (nL j + r + 1))), e F ∈ isoSub (glOps (KK O) K LL (NSet nL i.1 i.2.val)) (ka i.1 i.2.val)
def updTh {J : ℕ} (Dt : SignedChainData p O r J) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) : SignedChainData p O r J :=
  { Dt with th := th, thL := thL, thL_pos := hthL }
end Mk2
end Formalism.MainNotions.Proposition5Numerics


