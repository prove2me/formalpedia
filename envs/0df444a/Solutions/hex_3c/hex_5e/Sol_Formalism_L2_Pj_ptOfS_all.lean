-- Prove2me | solution 1 for Formalism.L2.Pj.ptOfS_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:47:07.304118+00:00
-- url     : https://prove2.me/submissions/be051c05-c015-47fb-901a-197a387b275b

import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_f3.hex_dc.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveUnit
import Definitions.hex_d2.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPfBC
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Theorems.hex_73.hex_3f.Thm_Formalism_L2_Pj_pos_factor
import Theorems.hex_8e.hex_3f.Thm_Formalism_L2_Pj_pos_evR
import Theorems.hex_24.hex_c5.Thm_Formalism_L2_Pj_pos_psiZ_alg
import Theorems.hex_3e.hex_6a.Thm_Formalism_L2_Pj_pos_sec_ne
import Theorems.hex_b5.hex_5e.Thm_Formalism_L2_Pj_pos_sec_eval
import Theorems.hex_2c.hex_15.Thm_Formalism_L2_Pj_phi_fraction_base_value
import Theorems.hex_4a.hex_9c.Thm_Formalism_L2_Pj_pos_natural
import Theorems.hex_a2.hex_0a.Thm_Formalism_L2_Pj_pos_birAt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_c7.Thm_Formalism_L2_Pj_CurveLoc_loc_of_bir
import Theorems.hex_94.hex_d7.Thm_Formalism_L2_Pj_curveInj
import Theorems.hex_1e.hex_d1.Thm_Formalism_L2_Pj_curveUnit_gF_inc
import Theorems.hex_34.hex_69.Thm_Formalism_L2_Pj_pos_frMap
import Theorems.hex_6a.hex_37.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toOsK_eq_zero_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Pj
theorem _root_.solution [Finite (Comp (T.Q.Xo j) T.Q.c)] (hS : ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeAnySt)
    (hTw : ReciprocityTheory.ChartRestriction.G.Out.SecTwistSt) (hFT : GenFromTest (T.Q.Xo j) T.Q.c hG) (hV : GenValInjSt h j hG)
    {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (hB : BIRSt h j hj hG G)
    (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO))
    (hC : ∀ Z, CurveLoc.CountQAt (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z)) :
    PtOfSBody h j hj hG G la := by
  classical
  have := Fintype.ofFinite (Comp (T.Q.Xo j) T.Q.c)
  intro L _ _ φ
  let ψ : ↥(Frac0 (recPlus h j hj) la G.w) →ₐ[Kp (recPlus h j hj) la G.N] L := φ.comp (toOsK (recPlus h j hj) la G.w)
  have hψ : ∀ f, ψ f = φ (toOsK (recPlus h j hj) la G.w f) := fun f => rfl
  have hQ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  have hJ : Jid (recPlus h j hj) la G.w ≤ RingHom.ker ψ := fun x hx => by
    rw [RingHom.mem_ker, hψ, (toOsK_eq_zero_iff (recPlus h j hj) la G.w x).2 hx, map_zero]
  have hinf : (Finset.univ : Finset (Comp (T.Q.Xo j) T.Q.c)).inf
      (fun Z => RingHom.ker (phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hFT Z) G.w)) ≤ RingHom.ker ψ := by
    intro f hf
    have hf' : ∀ Z, phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hFT Z) G.w f = 0 := fun Z =>
      RingHom.mem_ker.1 (Finset.inf_le (f := fun Z => RingHom.ker (phiZ (recPlus h j hj) la G.N (Om Z)
        (formsEvR j hG hFT Z) G.w)) (Finset.mem_univ Z) hf)
    rw [curveInj h j hj hG hFT hV G la f hf']
    exact Ideal.zero_mem _
  obtain ⟨Z, -, hZ⟩ := (Ideal.IsPrime.inf_le' hQ).1 hinf
  obtain ⟨χ, hχ⟩ := pos_factor (phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hFT Z) G.w) ψ
    (fun f hf => RingHom.mem_ker.1 (hZ (RingHom.mem_ker.2 hf))) (fun r => by
      obtain ⟨a, p, hp, hr⟩ := CurveLoc.loc_of_bir (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z)
        (pos_birAt h j hj hG hFT G hB Z) (hC Z) r
      exact ⟨a, p, fun h0 => hp _ hQ hJ hZ (RingHom.mem_ker.2 h0), hr⟩)
  have hgF : ∀ (u : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j u),
      formsEvR j hG hFT Z ((recPlus h j hj).inc u F) = evC hG Z (F : T.R j) := fun u F =>
    curveUnit_gF_inc h j hj hG hFT Z u F
  let alg : T.Q.c.F →+* L := (algebraMap (Kp (recPlus h j hj) la G.N) L).comp
    ((@algebraMap ((recPlus h j hj).Kl la) (Kp (recPlus h j hj) la G.N) _ _ (Kp.algKl (recPlus h j hj) la G.N)).comp
      (algebraMap T.Q.c.F ((recPlus h j hj).Kl la)))
  let _ : Algebra T.Q.c.F L := alg.toAlgebra
  let ι : Om Z →+* L := χ.toRingHom.comp (CurveLoc.psiZ (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z))
  have hι : ∀ a : T.Q.c.F, ι (algebraMap T.Q.c.F (Om Z) a) = alg a := fun a =>
    (congrArg χ (pos_psiZ_alg (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z) a)).trans (χ.commutes _)
  let ιA : Om Z →ₐ[T.Q.c.F] L := { ι with commutes' := hι }
  obtain ⟨y, hy⟩ := pos_frMap hS hTw ιA (genFr hG Z)
  have hval : ∀ {u : WeightFamilies.Wt D j} (F : (recB h.toLawsCore).Cusp j u),
      evR (T.Q.Xo j) T.Q.c (F : T.R j) y = ι (evC hG Z (F : T.R j)) := fun F =>
    pos_evR (h.evalWD j hj) _ (pos_natural h j F) ιA (genFr hG Z) (hFT Z) y hy
  have hF : ∀ {u : WeightFamilies.Wt D j} (F : (recB h.toLawsCore).Cusp j u),
      χ (CurveLoc.psiZ (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z)
        (formsEvR j hG hFT Z ((recPlus h j hj).inc u F))) = evR (T.Q.Xo j) T.Q.c (F : T.R j) y := fun F =>
    (congrArg (fun v => χ (CurveLoc.psiZ (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z) v)) (hgF _ F)).trans
      (hval F).symm
  have hs : χ (algebraMap (RZ (recPlus h j hj) la G.N (Om Z)) (RZs (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hFT Z) G.w)
      (rzMap (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hFT Z) (Formalism.MainNotions.Gaps.EtaleWeightGaps.sec (recPlus h j hj) la G.w 0))) =
      ∑ k, algebraMap (Kp (recPlus h j hj) la G.N) L
        (algebraMap (Op (recPlus h j hj) la G.N) (Kp (recPlus h j hj) la G.N) (Tv (recPlus h j hj) la G.N (0, k))) *
        evR (T.Q.Xo j) T.Q.c ((G.w k : (recB h.toLawsCore).Cusp j wL) : T.R j) y :=
    (pos_sec_eval (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z) χ).trans
      (Finset.sum_congr rfl fun k _ => congrArg _ (hF (G.w k)))
  refine ⟨alg, y, ⟨Z, ιA, hy⟩, fun a => rfl, ?_, fun k g => ?_⟩
  · rw [← hs]
    exact pos_sec_ne (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z) χ
  · refine ((hχ _).trans (hψ _)).symm.trans ((phi_fraction_base_value (recPlus h j hj) la G.N G.w (formsEvR j hG hFT Z) χ k
      ((recPlus h j hj).inc _ g) (emb_mem_Vw (recPlus h j hj) la G.N _ g)).trans ?_)
    rw [hs, div_eq_mul_inv, inv_pow]
    exact congrArg (· * _) (hF g)
end Formalism.L2.Pj
