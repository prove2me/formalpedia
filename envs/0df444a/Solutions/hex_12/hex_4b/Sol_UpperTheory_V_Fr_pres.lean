-- Prove2me | solution 1 for UpperTheory.V.Fr.pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:20:22.926626+00:00
-- url     : https://prove2.me/submissions/586896db-0217-4aff-8b1f-29016a737545

import Definitions.hex_b1.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_DefIso
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Definitions.hex_65.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LocRho
import Definitions.hex_7b.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ConjVal
import Definitions.hex_17.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrOpen
import Definitions.hex_da.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBstab
import Definitions.hex_23.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBdim
import Definitions.hex_ca.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrBrig
import Definitions.hex_6a.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCfix
import Definitions.hex_d5.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrDual
import Definitions.hex_67.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrGood
import Definitions.hex_e6.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrRes
import Definitions.hex_c6.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCount
import Definitions.hex_62.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrSetlift
import Definitions.hex_dc.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LcMatrix
import Definitions.hex_9e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_BorelProjectionIsTwoCocycle
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrCocv
import Definitions.hex_15.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ValSubOneMap
import Definitions.hex_f7.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrTsurj
import Definitions.hex_d0.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_GgMapOfGL
import Definitions.hex_0a.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_TanFinite
import Definitions.hex_1c.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PrMazur
import Definitions.hex_b5.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_HasObs
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ae.hex_df.Thm_UpperTheory_V_Fr_borelProjection_isTwoCocycle
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_48.hex_0d.Thm_UpperTheory_V_Fr_def_iso
import Theorems.hex_cd.hex_58.Thm_UpperTheory_V_Fr_flag
import Theorems.hex_58.hex_de.Thm_UpperTheory_V_Fr_loc_rho
import Theorems.hex_79.hex_e2.Thm_UpperTheory_V_Fr_pr_bdim
import Theorems.hex_76.hex_07.Thm_UpperTheory_V_Fr_pr_box
import Theorems.hex_b3.hex_4b.Thm_UpperTheory_V_Fr_pr_brig
import Theorems.hex_bd.hex_b3.Thm_UpperTheory_V_Fr_pr_bstab
import Theorems.hex_12.hex_73.Thm_UpperTheory_V_Fr_pr_cfix
import Theorems.hex_d5.hex_9e.Thm_UpperTheory_V_Fr_pr_cocv
import Theorems.hex_6a.hex_25.Thm_UpperTheory_V_Fr_pr_count
import Theorems.hex_ca.hex_60.Thm_UpperTheory_V_Fr_pr_dual
import Theorems.hex_f5.hex_d0.Thm_UpperTheory_V_Fr_pr_good
import Theorems.hex_f3.hex_2e.Thm_UpperTheory_V_Fr_pr_mazur
import Theorems.hex_4a.hex_24.Thm_UpperTheory_V_Fr_pr_obs
import Theorems.hex_cb.hex_df.Thm_UpperTheory_V_Fr_pr_omk
import Theorems.hex_7b.hex_02.Thm_UpperTheory_V_Fr_pr_open
import Theorems.hex_c4.hex_71.Thm_UpperTheory_V_Fr_pr_res
import Theorems.hex_5f.hex_94.Thm_UpperTheory_V_Fr_pr_setlift
import Theorems.hex_78.hex_29.Thm_UpperTheory_V_Fr_pr_tan
import Theorems.hex_a8.hex_af.Thm_UpperTheory_V_Fr_pr_tor
import Theorems.hex_7d.hex_f4.Thm_UpperTheory_V_Fr_pr_tsurj
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ (x : Ideal S.A) (L : S.Loc x), L.Pres := by
  intro l _ O _ _ _ _ F C₀ n hF hn S x L
  haveI : CharP (ResidueField O) l := IsCoef.char
  haveI : IsNoetherianRing L.O' := inferInstance
  haveI : IsAdicComplete (maximalIdeal L.O') L.O' := IsCoef.complete
  haveI : Finite (ResidueField L.O') := IsCoef.fin
  haveI : CharP (ResidueField L.O') l := IsCoef.char
  have hU : NRep.Univ L.O' L.ρ := by
    refine ⟨(loc_rho hF hn S x L).1, ?_⟩
    intro C _ _ _ ρ' hc hb
    exact def_iso hF hn S x L C ρ' hc hb
  obtain ⟨B, hBo, hBc⟩ := pr_box hF L.R (maximalIdeal L.R) L.ρ (loc_rho hF hn S x L).1 (fun v => flag hF hn S L.R (L.ι : S.A →+* L.R) v)
  obtain ⟨φ, hφ⟩ := (pr_res hF hn S x L).1
  have hG := pr_good hF hn (ResidueField L.O') φ _ hφ
  haveI : Module.Finite (ResidueField L.O') (Tan L.O' L.R) := (pr_tan L.O' L.R).1
  have hBo' := hBo.map (res L.O' L.R : L.R →+* ResidueField L.O')
  have hres := pr_res hF hn S x L
  have hcount := pr_count (K := ResidueField L.O') F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b
    ((Box.tanCo L.O' B).comp (Tan L.O' L.R).subtype)
    (fun v Y hY => pr_brig (ResidueField L.O') _ (Box.bar L.O' B) hBo' hG.1 v Y hY)
    (fun z hz => by
      obtain ⟨D, hD, X, hX⟩ := pr_tsurj hF L.O' L.R L.ρ B hU hBo hBc hG.1 z hz
      exact ⟨⟨D, hD⟩, X, hX⟩)
  obtain ⟨D₀, hD₀, hD₀s⟩ := pr_tor hF L.O' L.R L.ρ B hU hBo hBc hG.1 hG.2.2
  have h1 := hcount.2 _ ⟨D₀, hD₀⟩ hG.2.1 hD₀s
  have hec := hF.ec (ResidueField L.O') (Matrix (Fin n) (Fin n) (ResidueField L.O')) (Box.bar L.O' B).ad (Box.bar L.O' B).b
    (pr_open hF L.O' L.R B hBc).2.1
    (fun v s X hX => pr_bstab _ (Box.bar L.O' B) v s X hX)
    (fun f hf => pr_dual hF hn (ResidueField L.O') φ _ (Box.bar L.O' B) hBo' hφ hres.2 f hf)
  have h2K : (2 : ResidueField L.O') ≠ 0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff (ResidueField L.O') l 2).1 (by exact_mod_cast h)
    have hl := (Fact.out : l.Prime)
    have h4 := Nat.le_of_dvd (by norm_num) hd
    have h5 := hl.two_le
    have h6 := hF.l_odd
    omega
  have hκ : ∀ w : F.Inf, Module.finrank (ResidueField L.O') ((Box.bar L.O' B).ad (F.cw w) - 1).ker = (n * n - n) / 2 := by
    intro w
    have hsq : (Box.bar L.O' B).r (F.cw w) * (Box.bar L.O' B).r (F.cw w) = 1 := by
      rw [← map_mul, hF.cw_sq w, map_one]
    have hr : ((Box.bar L.O' B).r (F.cw w)).right = -1 := by
      rw [(Box.bar L.O' B).nu, hF.del_cw w]
    have key : 2 * Module.finrank (ResidueField L.O') ((Box.bar L.O' B).ad (F.cw w) - 1).ker + n = n * n :=
      pr_cfix (ResidueField L.O') n _ h2K hsq hr
    have hle : n ≤ n * n := Nat.le_mul_self n
    omega
  have hβ : ∀ v : F.V, Module.finrank (ResidueField L.O') ((Box.bar L.O' B).b v) = (n * n - n) / 2 + n := by
    intro v
    have key : 2 * Module.finrank (ResidueField L.O') ((Box.bar L.O' B).b v) = n * (n + 1) :=
      pr_bdim (ResidueField L.O') n ((Box.bar L.O' B).g v)
    have hle : n ≤ n * n := Nat.le_mul_self n
    have e : n * (n + 1) = n * n + n := by ring
    omega
  have hsum1 : ∑ v : F.V, F.dv v * Module.finrank (ResidueField L.O') ((Box.bar L.O' B).b v) = F.d * ((n * n - n) / 2) + F.d * n := by
    rw [Finset.sum_congr rfl (fun v _ => by rw [hβ v]), ← Finset.sum_mul]
    show F.d * ((n * n - n) / 2 + n) = _
    ring
  have hsum2 : ∑ w : F.Inf, Module.finrank (ResidueField L.O') ((Box.bar L.O' B).ad (F.cw w) - 1).ker = F.d * ((n * n - n) / 2) := by
    simp only [hκ, Finset.sum_const, Finset.card_univ, smul_eq_mul, hF.card_inf]
  have hT : Module.finrank (ResidueField L.O') (coneH2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b) + n * F.d + 1 ≤ Module.finrank (ResidueField L.O') (Tan L.O' L.R) := by
    have e := hec.2
    rw [hsum1, hsum2] at e
    have : n * F.d = F.d * n := Nat.mul_comm _ _
    omega
  have hobs : HasObs L.O' L.R (coneH2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b) := by
    intro C' _ _ _ p hp hm
    obtain ⟨D⟩ := pr_setlift hF L.O' C' L.R p B hp hm hBc
    have hZ : ∀ u, D.co u ∈ continuousCocycles2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b := by
      intro u
      obtain ⟨_, _, hlc1, hlc2⟩ := pr_omk hF L.O' C' L.R p B D hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hlc1.comp (fun M => M.map (evK (RingHom.ker p) u))
      · intro v
        exact (hlc2 v).comp (fun M => M.map (evK (RingHom.ker p) u))
      · intro s t r
        exact borelProjection_isTwoCocycle hF L.O' C' L.R p B D u hm s t r
      · intro v s t
        exact pr_cocv hF L.O' C' L.R p B D u hm v s t
    refine ⟨(Submodule.mkQ _).comp (LinearMap.codRestrict _ D.co hZ), ?_⟩
    intro u hu C'' _ _ _ q p'' hc hq hk
    refine pr_obs hF L.O' L.R L.ρ B hU hBo hBc hG.1 C' p D u hm ?_ C'' q p'' hc hq hk
    have h' : (⟨D.co u, hZ u⟩ : continuousCocycles2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b) ∈
        Submodule.comap (continuousCocycles2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b).subtype (continuousCoboundaries2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b) :=
      (Submodule.Quotient.mk_eq_zero _).1 hu
    exact h'
  haveI : Module.Finite (ResidueField L.O') (coneH2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b) := hec.1
  have hobs' : HasObs L.O' L.R (coneH2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b ×
      (Fin (Module.finrank (ResidueField L.O') (Tan L.O' L.R) - (n * F.d + 1) -
        Module.finrank (ResidueField L.O') (coneH2 F.loc (Box.bar L.O' B).ad (Box.bar L.O' B).b)) → ResidueField L.O')) := by
    intro C' _ _ _ p hp hm
    obtain ⟨ob, hob⟩ := hobs C' p hp hm
    refine ⟨(LinearMap.inl _ _ _).comp ob, fun u hu => hob u ?_⟩
    simpa using hu
  obtain ⟨p, f, hs, hk⟩ := pr_mazur L.O' L.R _ hobs'
  refine ⟨_, _, p, f, ?_, hs, hk⟩
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  omega
end UpperTheory.V.Fr
