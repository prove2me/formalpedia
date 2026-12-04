-- Prove2me | solution 1 for GlobalTheory.DivLevel.isVtOver_conj_pull_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:13:58.98348+00:00
-- url     : https://prove2.me/submissions/32b1e128-aa49-4871-af3e-65fa01d015ac

import Mathlib
import Definitions.hex_28.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueTranslateAny
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedPullbackConjugateTranslateEqTranslateL
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicValueTranslateDivisorLevelIntegralChart
import Theorems.hex_a4.hex_b8.Thm_GlobalTheory_DivLevel_isVtOver_of_isNormPull_dvd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_d0.hex_0b.Thm_Formalism_L2_Pj_PiHalf_coprime
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_1e.hex_26.Thm_GlobalTheory_ConjPull_comp_act_natCast
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_c9.hex_ed.Thm_GlobalTheory_FrameGeo_IsExpOf_mul
import Theorems.hex_aa.hex_31.Thm_GlobalTheory_FrameGeo_IsExpOf_one
import Theorems.hex_48.hex_88.Thm_GlobalTheory_FramePull_ExpIntegral_add
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_b7.hex_77.Thm_GlobalTheory_LevelPoints_comp_act_natCast
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_62.hex_bd.Thm_GlobalTheory_PtTie_IsSymAct_pow_eq_one
import Theorems.hex_6e.hex_6d.Thm_GlobalTheory_PtTie_IsTransPull_pow_eq_one
import Theorems.hex_74.hex_25.Thm_GlobalTheory_PullGenG_hasGen_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e4.hex_de.Thm_GlobalTheory_TransPullEx_exists_isNormPull
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_d2.hex_cb.Thm_P2M_GlobalTheory_SecTie_Comparison__symm_78cd997e8c91
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.DivLevel
open GlobalTheory.ConjPull GlobalTheory.OneOrder GlobalTheory.AlphaForm
namespace GlobalTheory.DivLevel
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l), letI := H.starRing; ∀ (F : Type) [Field F] [IsAlgClosed F] (xF : Sp F ⟶ Xo.X) (α : 𝓞 E) (N k : ℕ), l.M = N * k → α * star α = (N : 𝓞 E) → l.Mb ≤ Ideal.span {star α} → ∀ (s : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L 1 (ptO Xo xF))) (b : ptO Xo xF ⟶ Xo.univ.t.G) (hh : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L (N : ℤ) (ptO Xo xF))), b ≫ Xo.univ.t.act.act (star α) = 1 → IsTransPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act α) N s b hh → ∃ Fs : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((l.M : ℤ) ^ 2) (ptO Xo xF)), IsNormPull Xo.univ.t.G Xo.univ.t.PP (Xo.univ.t.act.act ((k : 𝓞 E) * star α)) ((l.M : ℤ) ^ 2) (N : ℤ) hh Fs ∧ IsVtOver Xo.univ.t.G Xo.univ.t.PP l.M (KilledBy Xo (l.Mb ^ 2)) s (b ≫ Xo.univ.t.act.act α) Fs := by
  intro E _ _ _ H Dw l Xo F _ _ xF α N k hk hα hMb s b hh hb h
  letI := H.starRing
  have := UnivPol.isLocallyNoetherian Xo
  have hom := Xo.univ.t.act.hom
  have := hom α
  have := hom ((k : 𝓞 E) * star α)
  have hL := Xo.univ.t.PP.isLB
  have hβ' : ((k : 𝓞 E) * star α) * star ((k : 𝓞 E) * star α) = ((k * l.M : ℕ) : 𝓞 E) := by
    rw [star_mul, star_star, star_natCast, hk]
    push_cast
    rw [← hα]
    ring
  have hαβ : α * ((k : 𝓞 E) * star α) = (l.M : 𝓞 E) := by
    rw [hk]
    push_cast
    rw [← hα]
    ring
  have hM : 0 < l.M := l.odd.pos
  have hg := PullGenG.hasGen_pull Xo.univ.t.PP Xo.univ.t.cub Xo.univ.t.act.toRingAct H.w0 ((k : 𝓞 E) * star α)
    (k * l.M) hβ' (Xo.univ.t.adj _) Xo.univ.t.prim N
  have hMM : l.M * l.M = N * (k * l.M) := by rw [← _root_.mul_assoc, ← hk]
  obtain ⟨β, hβ⟩ := hg.gen hL (K' := Fin 2) ![𝟙 Xo.univ.t.G.left, (Xo.univ.t.act.act ((k : 𝓞 E) * star α)).left]
    ![(l.M : ℤ) ^ 2, -(N : ℤ)] (by rw [pow_two, ← Nat.cast_mul, hMM]; rfl)
  obtain ⟨Fs, hFs⟩ := TransPullEx.exists_isNormPull Xo.univ.t.PP (Xo.univ.t.act.act ((k : 𝓞 E) * star α)) _ _ β hβ hh
  refine ⟨Fs, hFs, ?_⟩
  have hbM : b ^ l.M = 1 := by
    rw [hk, pow_mul, h.pow_eq_one, one_pow]
  have hkill : ∀ x : 𝓞 E, star α ∣ x → b ≫ Xo.univ.t.act.act x = 1 := by
    rintro _ ⟨d, rfl⟩
    have := hom d
    rw [Xo.univ.t.act.mul, ← Category.assoc, hb, MonObj.one_comp]
  obtain ⟨-, I, -⟩ := Xo.univ.geom F xF (Spec.preimage (xF ≫ Xo.s)).hom (Spec.map_preimage _).symm
  obtain ⟨a, ha⟩ := (I.onto l.M hM b).1 hbM
  have hr : I.ev (l.M * l.M) a ^ l.M = b := (I.tower l.M l.M hM hM a).trans ha
  have hz : ∀ x : 𝓞 E, I.ev (l.M * l.M) a ≫ Xo.univ.t.act.act ((l.M : 𝓞 E) * x) = b ≫ Xo.univ.t.act.act x :=
    fun x => by rw [Xo.univ.t.act.mul, ← Category.assoc, comp_act_natCast, hr]
  obtain ⟨m, hm, e, he, hme⟩ := Submodule.mem_sup.1 (l.coprime.ge (Submodule.mem_top (x := (1 : 𝓞 E))))
  obtain ⟨t, ht, ho⟩ : ∃ t : ptO Xo xF ⟶ Xo.univ.t.G, t ≫ Xo.univ.t.act.act ((k : 𝓞 E) * star α) = b ∧
      KilledBy Xo (l.Mb ^ 2) t := by
    refine ⟨I.ev (l.M * l.M) a ≫ Xo.univ.t.act.act (α * e), ?_, fun x hx => ?_⟩
    · rw [Category.assoc, ← Xo.univ.t.act.mul, mul_right_comm, hαβ, hz]
      have h1 : b ≫ Xo.univ.t.act.act (m + e) = b := by rw [hme, Xo.univ.t.act.one, Category.comp_id]
      rwa [Xo.univ.t.act.add, MonObj.comp_mul, hkill m (Ideal.mem_span_singleton.1 (hMb hm)), _root_.one_mul] at h1
    · have h1 : e * x ∈ Ideal.span {(l.M : 𝓞 E) * star α} := by
        have h2 := Ideal.mul_mem_mul he hx
        rw [pow_two, ← _root_.mul_assoc, mul_comm (Ideal.map _ l.Mb) l.Mb, l.prod] at h2
        rw [← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mono_right hMb h2
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 h1
      rw [Category.assoc, ← Xo.univ.t.act.mul, _root_.mul_assoc, hd,
        show α * ((l.M : 𝓞 E) * star α * d) = (l.M : 𝓞 E) * (star α * (α * d)) by ring, hz]
      exact hkill _ ⟨_, rfl⟩
  have hN : Xo.univ.t.act.act ((k : 𝓞 E) * star α) ≫ Xo.univ.t.act.act α = 𝟙 _ ^ l.M := by
    rw [← Xo.univ.t.act.mul, mul_comm, hαβ, ← comp_act_natCast Xo.univ.t.act, Category.id_comp]
  have htM : t ^ l.M = b ≫ Xo.univ.t.act.act α := by
    rw [← ht, Category.assoc, hN, MonObj.comp_pow, Category.comp_id]
  rw [← htM]
  refine isVtOver_of_isNormPull_dvd Xo.univ.t.PP _ _ N l.M _ hMM hN _ t ho ?_ s hh Fs (ht.symm ▸ h) hFs
  rw [pow_mul, htM, ← MonObj.pow_comp, hbM, MonObj.one_comp]
end GlobalTheory.DivLevel
