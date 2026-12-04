-- Prove2me | solution 1 for SameDiaZero.dnDiaSame0F_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:12:17.888506+00:00
-- url     : https://prove2.me/submissions/83c8e1f7-b975-410d-bd99-5f1435343670

import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
import Definitions.hex_00.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
import Definitions.hex_46.hex_92.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaFun
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Definitions.hex_23.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_DnDiaSame0FHolds
import Theorems.hex_c5.hex_90.Thm_SameDiaZero_inv_mulVec_self
import Theorems.hex_97.hex_cf.Thm_SameDiaZero_dn_same_one
import Theorems.hex_95.hex_46.Thm_CrossDiaZero_dniEquiv_prk
import Theorems.hex_03.hex_77.Thm_CrossDiaZero_dni_exists_one
import Theorems.hex_67.hex_79.Thm_CrossDiaZero_dnk_tld
import Theorems.hex_8f.hex_09.Thm_CrossDiaZero_dualSigma_apply
import Theorems.hex_10.hex_7a.Thm_CrossDiaZero_pr_congr
import Theorems.hex_cd.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_lattice_transport
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_87.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_diaFun_same
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SameDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal CrossDiaZero
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
namespace SameDiaZero
theorem _root_.solution (T : Forms0 D u) : DnDiaSame0F T := by
  intro v a k hk δ hδ c γd hγd κd hrel
  obtain ⟨hLc, hLd⟩ := diamond_lattice_transport T v k δ hδ c ((D.fm u).dil 0 v a c) γd hγd κd hrel

  obtain ⟨z, hz⟩ := dni_exists_one T v ((D.fm u).dil 0 v a c)
  have hw : (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1 ∈ Ld D u 0 (Nat.zero_le _) c := dni_mem_of _ hLd z.2
  have hz2 : ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1) ∈ Ld D u 0 (Nat.zero_le _) ((D.fm u).dil 0 v a c) := by
    rw [inv_mulVec_self]; exact z.2
  have hdf := diaFun_same T v k δ hδ c _ γd κd hrel _ hw hz2
  rw [pr_congr T v _ ⟨_, hz2⟩ z (inv_mulVec_self γd z.1), hz] at hdf
  set φ : (D.fm u).lk 0 v ((D.fm u).dil 0 v a c) ≃ₗ[(D.mem u).A.Fv v] (D.fm u).lk 0 v c :=
    (dniEquiv T v ((D.fm u).dil 0 v a c) c γd hLc hLd).trans (LinearEquiv.smulOfUnit a) with hφdef
  have hφ : ∀ w, φ w = ((k : ℤ) : (D.mem u).A.Fv v) • dniEquiv T v ((D.fm u).dil 0 v a c) c γd hLc hLd w := by
    intro w; rw [hk]; rfl
  have h1 : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • z.1 ∈ Lk T.atT 0 (Nat.zero_le _) v ((D.fm u).dil 0 v a c) :=
    Submodule.mem_sup_left (dnk_tld T _ z.1 z.2)
  have hTw : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1) ∈ Lk T.atT 0 (Nat.zero_le _) v c :=
    Submodule.mem_sup_left (dnk_tld T c _ hw)
  have hkw : (D.fm u).fv 0 v c (T.lv0.pr v c (k • (⟨_, hw⟩ : ↥(Ld D u 0 (Nat.zero_le _) c)))) = 1 := by
    rw [map_zsmul, map_zsmul]; exact hdf.symm
  have hTkw : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (k • (⟨_, hw⟩ : ↥(Ld D u 0 (Nat.zero_le _) c))).1 ∈
      Lk T.atT 0 (Nat.zero_le _) v c :=
    Submodule.mem_sup_left (dnk_tld T c _ (k • (⟨_, hw⟩ : ↥(Ld D u 0 (Nat.zero_le _) c))).2)
  have hte : φ ((D.fm u).te 0 v ((D.fm u).dil 0 v a c)) = (D.fm u).te 0 v c := by
    rw [← T.lv0.te v _ z hz h1, ← T.lv0.te v c _ hkw hTkw, hφ, dniEquiv_prk]
    have e : (⟨(((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (k • (⟨_, hw⟩ : ↥(Ld D u 0 (Nat.zero_le _) c))).1, hTkw⟩ :
        ↥(Lk T.atT 0 (Nat.zero_le _) v c)) = k • (⟨_, hTw⟩ : ↥(Lk T.atT 0 (Nat.zero_le _) v c)) := by
      apply Subtype.ext
      show (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • (k • ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1)) =
        k • ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1))
      exact smul_comm _ _ _
    rw [e, map_zsmul, ← Int.cast_smul_eq_zsmul ((D.mem u).A.Fv v)]
    refine congrArg (fun t => ((k : ℤ) : (D.mem u).A.Fv v) • T.lv0.prk v c t) (Subtype.ext ?_)
    show (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ ((((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • z.1) =
      (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ z.1)
    exact Matrix.mulVec_smul _ _ _
  have hne0 : ∀ {c0 : (D.mem u).C.cls 0} (x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c0)),
      x ((D.fm u).te 0 v c0) = 1 → x ≠ 0 := by
    intro c0 x hx h0
    rw [h0, LinearMap.zero_apply] at hx
    exact zero_ne_one hx
  choose γ1 η1 κ1 hs1 hr1 hl1 hf1 ht1 using fun x : {x : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) //
    x ((D.fm u).te 0 v c) = 1} => T.down_natural_level_zero v c x.1 (hne0 x.1 x.2)
  choose γ2 η2 κ2 hs2 hr2 hl2 hf2 ht2 using fun x : {x : Module.Dual ((D.mem u).A.Fv v)
    ((D.fm u).lk 0 v ((D.fm u).dil 0 v a c)) // x ((D.fm u).te 0 v ((D.fm u).dil 0 v a c)) = 1} =>
    T.down_natural_level_zero v ((D.fm u).dil 0 v a c) x.1 (hne0 x.1 x.2)
  refine ⟨dualSigma φ _ _ hte, η1, η2,
    fun x => ⟨γ1 x, κ1 x, hs1 x, hr1 x, fun h => ?_⟩, fun x => ⟨γ2 x, κ2 x, hs2 x, hr2 x, fun h => ?_⟩, fun x => ?_⟩
  · funext s
    rw [ht1 x h s _ (is_translate_inverse T (γ1 x) s), Units.val_inv_eq_inv_val]
    rfl
  · funext s
    rw [ht2 x h s _ (is_translate_inverse T (γ2 x) s), Units.val_inv_eq_inv_val]
    rfl
  · exact dn_same_one T v a k hk δ hδ c _ _ _ γd hγd κd hrel hLc hLd x.1 _
      (fun w => by rw [dualSigma_apply, hφ, map_smul]) (γ1 x) (γ2 _) (η1 x) (η2 _) (κ1 x) (κ2 _) (hs1 x) (hs2 _)
      (hr1 x) (hr2 _) (hl1 x) (hl2 _) (hf1 x) (hf2 _)
end SameDiaZero
