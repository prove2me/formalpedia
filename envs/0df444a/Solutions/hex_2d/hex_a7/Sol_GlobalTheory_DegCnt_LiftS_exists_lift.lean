-- Prove2me | solution 1 for GlobalTheory.DegCnt.LiftS.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:59:52.728534+00:00
-- url     : https://prove2.me/submissions/9479ec40-7f7a-4ae4-b404-299c6652cf0c

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_5d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormCongruenceLiftSmallGroup
import Theorems.hex_49.hex_97.Thm_GlobalTheory_DegCnt_LiftS_symm0
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_DegCnt_LiftS_levi_apply
import Theorems.hex_05.hex_00.Thm_GlobalTheory_DegCnt_LiftS_levi_isom
import Theorems.hex_7c.hex_95.Thm_GlobalTheory_DegCnt_LiftS_trans_apply
import Theorems.hex_ae.hex_11.Thm_GlobalTheory_DegCnt_LiftS_trans_isom
import Theorems.hex_2d.hex_01.Thm_GlobalTheory_DegCnt_LiftS_Xa_le
import Theorems.hex_1f.hex_3c.Thm_GlobalTheory_DegCnt_LiftS_e_mem_Xa
import Theorems.hex_3b.hex_f0.Thm_GlobalTheory_DegCnt_LiftS_Xa_le_X
import Theorems.hex_10.hex_5b.Thm_GlobalTheory_DegCnt_LiftS_orth_of
import Theorems.hex_28.hex_61.Thm_GlobalTheory_DegCnt_LiftS_hermFlag_isotropicPart_orthogonal_anisotropicVector
import Theorems.hex_45.hex_00.Thm_GlobalTheory_DegCnt_LiftS_orth_X
import Theorems.hex_3e.hex_de.Thm_GlobalTheory_DegCnt_LiftS_adj
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_DegCnt_LiftS_q_zero
import Theorems.hex_58.hex_01.Thm_GlobalTheory_DegCnt_LiftS_q_X
import Theorems.hex_2e.hex_04.Thm_P2M_GlobalTheory_DegCnt_LiftS_e__eq_6ca77138a685
import Theorems.hex_cb.hex_7f.Thm_P2M_GlobalTheory_DegCnt_LiftS_q_X__232d051c03ce
import Theorems.hex_7c.hex_85.Thm_GlobalTheory_DegCnt_LiftS_hermForm_second_flag_X_z_eq_zero
import Theorems.hex_8d.hex_42.Thm_GlobalTheory_DegCnt_LiftS_p_Xa
import Theorems.hex_82.hex_3c.Thm_P2M_GlobalTheory_DegCnt_LiftS_p_Xa__cb9cdc4ac206
import Theorems.hex_32.hex_e4.Thm_GlobalTheory_DegCnt_LiftS_projectionOntoCommonIsotropicPart_anisotropicVector
import Theorems.hex_26.hex_46.Thm_GlobalTheory_DegCnt_LiftS_projectionOntoDualIsotropicSpan_anisotropicVector
import Theorems.hex_6e.hex_26.Thm_GlobalTheory_DegCnt_LiftS_e_mem_II
import Theorems.hex_2f.hex_fb.Thm_GlobalTheory_DegCnt_LiftS_p_mem
import Theorems.hex_e2.hex_8b.Thm_GlobalTheory_DegCnt_LiftS_p_II
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_DegCnt_LiftS_qq
import Theorems.hex_68.hex_26.Thm_GlobalTheory_DegCnt_LiftS_pq
import Theorems.hex_4d.hex_13.Thm_GlobalTheory_DegCnt_LiftS_II_le_uPerp
import Theorems.hex_10.hex_1c.Thm_GlobalTheory_DegCnt_LiftS_z_mem_uPerp
import Theorems.hex_df.hex_34.Thm_GlobalTheory_DegCnt_LiftS_isotropicSpan_le_jointSpan_left
import Theorems.hex_b3.hex_97.Thm_GlobalTheory_DegCnt_LiftS_isotropicSpan_le_jointSpan_right
import Theorems.hex_1c.hex_26.Thm_GlobalTheory_DegCnt_LiftS_lastVector_mem_jointSpan_left
import Theorems.hex_d2.hex_81.Thm_GlobalTheory_DegCnt_LiftS_hermFramePairNormalForm_frameSpan_le_of_generators
import Theorems.hex_a3.hex_07.Thm_GlobalTheory_DegCnt_LiftS_hermFramePairNormalForm_complement_orthogonal_frameSpan
import Theorems.hex_90.hex_97.Thm_GlobalTheory_DegCnt_LiftS_p_Wt
import Theorems.hex_3d.hex_fd.Thm_GlobalTheory_DegCnt_LiftS_q_Wt
import Theorems.hex_f2.hex_8a.Thm_GlobalTheory_DegCnt_LiftS_projectionOntoDualIsotropicSpan_frameSpan_eq_zero
import Theorems.hex_ce.hex_4f.Thm_GlobalTheory_DegCnt_LiftS_q_Ist
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_DegCnt_LiftS_s_Xa
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b8.hex_db.Thm_Formalism_HermitianLatticeCounting_P_Xa_le_X
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_46.hex_8f.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_left
import Theorems.hex_67.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_isotropicSpan_le_jointSpan_right
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_DegCnt_NFGeom_II_le_uPerp
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_33.hex_8f.Thm_GlobalTheory_UnipStab_orth_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.LiftS
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.LiftS
theorem _root_.solution [FiniteDimensional K V] (N : NF H r) (h0 : II N.F N.F' ⊓ N.F.Xa N.j = ⊥)
    (htop : N.Wt ⊔ (V0 N.F N.F' ⊔ N.Ist) = ⊤) (τ : K) (hτ : τ + star τ = 1) (s : V ≃ₗ[K] V)
    (hF : N.F.InN (s : V →ₗ[K] V)) (hF' : N.F'.InN (s : V →ₗ[K] V))
    (hU : ∀ y ∈ uPerp N.F N.F', s y - y ∈ II N.F N.F')
    (hU' : ∀ y ∈ uPerp N.F N.F', s.symm y - y ∈ II N.F N.F') :
    ∃ s' ∈ N.Rs, (∀ y ∈ V0 N.F N.F', s' y = s y) ∧
      ∀ y ∈ N.Ist, s' y = trans H (s N.F.z - N.F.z) N.F.z N.T τ (qI N (s y)) := by
  obtain ⟨d, hd⟩ : ∃ d : V, d = s N.F.z - N.F.z := ⟨_, rfl⟩
  rw [← hd]
  have hIIX : ∀ y ∈ II N.F N.F', y ∈ N.F.X := fun y hy => (Submodule.mem_inf.1 hy).1
  have hIIX' : ∀ y ∈ II N.F N.F', y ∈ N.F'.X := fun y hy => (Submodule.mem_inf.1 hy).2
  have hIIV0 : ∀ y ∈ II N.F N.F', y ∈ V0 N.F N.F' := fun y hy => isotropicSpan_le_jointSpan_left N (hIIX y hy)
  have hsII : ∀ y ∈ II N.F N.F', s y ∈ II N.F N.F' := fun y hy => by
    simpa using add_mem (hU y (II_le_uPerp N hy)) hy
  have hsII' : ∀ y ∈ II N.F N.F', s.symm y ∈ II N.F N.F' := fun y hy => by
    simpa using add_mem (hU' y (II_le_uPerp N hy)) hy
  have hdII : d ∈ II N.F N.F' := by rw [hd]; exact hU _ (z_mem_uPerp N)
  have hT0 : (N.T : K) ≠ 0 := by rw [← N.hT]; exact N.F.hT
  have hzz : H.B N.F.z N.F.z = -(N.T : K) := by rw [← N.hT]; exact N.F.zz
  have hdz : H.B d N.F.z = 0 := hermFlag_isotropicPart_orthogonal_anisotropicVector N.F (hIIX d hdII)
  have hzd : H.B N.F.z d = 0 := symm0 H hdz
  have hdd : H.B d d = 0 := orth_X N.F (hIIX d hdII) (hIIX d hdII)
  have hisoS : ∀ x y, H.B (s x) (s y) = H.B x y := fun x y => hF.1 x y
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[K] V,
      f = (trans H d N.F.z (N.T : K) τ).comp (levi (pI N) (qI N) (s : V →ₗ[K] V)) := ⟨_, rfl⟩
  have hfa : ∀ y, f y = trans H d N.F.z (N.T : K) τ (levi (pI N) (qI N) (s : V →ₗ[K] V) y) :=
    fun y => by rw [hf]; rfl
  have hlev : ∀ x y, H.B (levi (pI N) (qI N) (s : V →ₗ[K] V) x)
      (levi (pI N) (qI N) (s : V →ₗ[K] V) y) = H.B x y :=
    levi_isom H (pI N) (qI N) s (adj N) (fun x => p_II N h0 (p_mem N x)) (qq N) (pq N)
      (fun x => q_X N (hIIX _ (p_mem N x))) hisoS
      (fun x => p_II N h0 (hsII _ (p_mem N x))) (fun x => p_II N h0 (hsII' _ (p_mem N x)))
  have hfiso : ∀ x y, H.B (f x) (f y) = H.B x y := fun x y => by
    rw [hfa, hfa, trans_isom H d N.F.z (N.T : K) τ hT0 (by simp) hτ hdd hdz hzz, hlev]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact H.nondeg x fun y => by rw [← hfiso x y, hx]; simp
  have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.1 hinj
  have htr : ∀ y, H.B y N.F.z = 0 → H.B y d = 0 → trans H d N.F.z (N.T : K) τ y = y := by
    intro y h1 h2
    rw [trans_apply, h1, h2]
    simp
  have hfII : ∀ u ∈ II N.F N.F', f u = s u := by
    intro u hu
    have hsu := hsII u hu
    rw [hfa, levi_apply, p_II N h0 hu, q_X N (hIIX u hu)]
    simp only [sub_self, sub_zero, map_zero, add_zero, LinearEquiv.coe_coe]
    exact htr _ (hermFlag_isotropicPart_orthogonal_anisotropicVector N.F (hIIX _ hsu)) (orth_X N.F (hIIX _ hsu) (hIIX d hdII))
  have hfXa : ∀ u ∈ N.F.Xa N.j, f u = s u := by
    intro u hu
    have hsu : s u ∈ N.F.Xa N.j := s_Xa N.F hF N.j hu
    have hsuX : s u ∈ N.F.X := Xa_le_X N.F N.j hsu
    rw [hfa, levi_apply, p_Xa N hu, q_X N (Xa_le_X N.F N.j hu)]
    simp only [sub_zero, map_zero, add_zero, zero_add, LinearEquiv.coe_coe]
    rw [p_Xa N hsu, q_X N hsuX, sub_zero, sub_zero]
    exact htr _ (hermFlag_isotropicPart_orthogonal_anisotropicVector N.F hsuX) (orth_X N.F hsuX (hIIX d hdII))
  have hfXa' : ∀ u ∈ N.F'.Xa N.j, f u = s u := by
    intro u hu
    have hsu : s u ∈ N.F'.Xa N.j := s_Xa N.F' hF' N.j hu
    have hsuX : s u ∈ N.F'.X := Xa_le_X N.F' N.j hsu
    rw [hfa, levi_apply, p_Xa' N hu, q_X' N (Xa_le_X N.F' N.j hu)]
    simp only [sub_zero, map_zero, add_zero, zero_add, LinearEquiv.coe_coe]
    rw [p_Xa' N hsu, q_X' N hsuX, sub_zero, sub_zero]
    exact htr _ (hermForm_second_flag_X_z_eq_zero N hsuX) (orth_X N.F' hsuX (hIIX' d hdII))
  have hfz : f N.F.z = s N.F.z := by
    have e : s N.F.z = d + N.F.z := by rw [hd, sub_add_cancel]
    have hps : pI N (s N.F.z) = d := by rw [e, map_add, p_II N h0 hdII, projectionOntoCommonIsotropicPart_anisotropicVector N, add_zero]
    have hqs : qI N (s N.F.z) = 0 := by rw [e, map_add, q_X N (hIIX d hdII), projectionOntoDualIsotropicSpan_anisotropicVector N, add_zero]
    rw [hfa, levi_apply, projectionOntoCommonIsotropicPart_anisotropicVector N, projectionOntoDualIsotropicSpan_anisotropicVector N]
    simp only [sub_zero, map_zero, add_zero, zero_add, LinearEquiv.coe_coe]
    rw [hps, hqs, sub_zero]
    have e2 : s N.F.z - d = N.F.z := by rw [hd, sub_sub_cancel]
    rw [e2, trans_apply, hzz, hzd, mul_neg, inv_mul_cancel₀ hT0, hd]
    simp
  have hfV0 : ∀ u ∈ V0 N.F N.F', f u = s u := by
    have hle : V0 N.F N.F' ≤ LinearMap.eqLocus f (s : V →ₗ[K] V) := by
      apply hermFramePairNormalForm_frameSpan_le_of_generators N
      · show N.F.Xa r ≤ _
        apply Xa_le
        intro b _
        rw [LinearMap.mem_eqLocus]
        by_cases hb : N.j ≤ b.val
        · exact hfII _ (e_mem_II N b hb)
        · exact hfXa _ (e_mem_Xa N.F b (not_le.1 hb))
      · show N.F'.Xa r ≤ _
        apply Xa_le
        intro b _
        rw [LinearMap.mem_eqLocus]
        by_cases hb : N.j ≤ b.val
        · rw [e'_eq N b hb]
          exact hfII _ (Submodule.smul_mem _ _ (e_mem_II N b hb))
        · exact hfXa' _ (e_mem_Xa N.F' b (not_le.1 hb))
      · exact LinearMap.mem_eqLocus.2 hfz
    exact fun u hu => LinearMap.mem_eqLocus.1 (hle hu)
  have hWtU : ∀ w ∈ N.Wt, w ∈ uPerp N.F N.F' := by
    intro w hw
    rw [uPerp, mem_perp_iff]
    intro x hx
    exact hermFramePairNormalForm_complement_orthogonal_frameSpan N hw ((sup_le (isotropicSpan_le_jointSpan_left N) (isotropicSpan_le_jointSpan_right N)) hx)
  have hfw : ∀ w ∈ N.Wt, f w = w := by
    intro w hw
    have hpw : pI N w = 0 := p_Wt N hw
    have hqw : qI N w = 0 := q_Wt N hw
    have hι : s w - w ∈ II N.F N.F' := hU w (hWtU w hw)
    have hps : pI N (s w) = s w - w := by
      have := map_add (pI N) (s w - w) w
      rwa [sub_add_cancel, p_II N h0 hι, hpw, add_zero] at this
    have hqs : qI N (s w) = 0 := by
      have := map_add (qI N) (s w - w) w
      rwa [sub_add_cancel, q_X N (hIIX _ hι), hqw, add_zero] at this
    rw [hfa, levi_apply, hpw, hqw]
    simp only [sub_zero, map_zero, add_zero, zero_add, LinearEquiv.coe_coe]
    rw [hps, hqs, sub_zero, sub_sub_cancel]
    exact htr w (hermFramePairNormalForm_complement_orthogonal_frameSpan N hw (lastVector_mem_jointSpan_left N)) (hermFramePairNormalForm_complement_orthogonal_frameSpan N hw (hIIV0 d hdII))
  have hfI : ∀ y ∈ N.Ist, f y = trans H d N.F.z (N.T : K) τ (qI N (s y)) := by
    intro y hy
    have hqy : qI N y = y := q_Ist N hy
    have hpy : pI N y = 0 := by
      have := pq N y
      rwa [hqy] at this
    rw [hfa, levi_apply, hpy, hqy]
    simp only [sub_zero, sub_self, map_zero, add_zero, zero_add, LinearEquiv.coe_coe]
  have hdec : ∀ y, qI N y = 0 → ∃ w ∈ N.Wt, ∃ u ∈ V0 N.F N.F', w + u = y := by
    intro y hy
    have hy' : y ∈ N.Wt ⊔ (V0 N.F N.F' ⊔ N.Ist) := by rw [htop]; exact Submodule.mem_top
    obtain ⟨w, hw, v, hv, rfl⟩ := Submodule.mem_sup.1 hy'
    obtain ⟨u, hu, i, hi, rfl⟩ := Submodule.mem_sup.1 hv
    have hq : qI N (w + (u + i)) = i := by
      rw [map_add, map_add, q_Wt N hw, projectionOntoDualIsotropicSpan_frameSpan_eq_zero N hu, q_Ist N hi, zero_add, zero_add]
    rw [hq] at hy
    exact ⟨w, hw, u, hu, by rw [hy, add_zero]⟩
  have hFs : ∀ G : FlagD H r, G.InN (s : V →ₗ[K] V) → (∀ a : Fin r, G.e a.castSucc ∈ V0 N.F N.F') →
      (∀ y, (∀ a : Fin r, H.B (G.e a.castSucc) y = 0) → qI N y = 0) →
      (∀ w ∈ N.Wt, s w - w ∈ G.X) → G.InN f := by
    intro G hG hGV0 hGq hGw
    refine ⟨hfiso, ⟨hinj, hsurj⟩, fun a => ?_, fun y hy => ?_⟩
    · rw [hfV0 _ (hGV0 a)]
      exact hG.2.2.1 a
    · obtain ⟨w, hw, u, hu, rfl⟩ := hdec y (hGq y hy)
      have e : f (w + u) - (w + u) = (s (w + u) - (w + u)) - (s w - w) := by
        rw [map_add, map_add, hfw w hw, hfV0 u hu]
        abel
      rw [e]
      exact sub_mem (hG.2.2.2 _ hy) (hGw w hw)
  have hcoe : ((LinearEquiv.ofBijective f ⟨hinj, hsurj⟩ : V ≃ₗ[K] V) : V →ₗ[K] V) = f :=
    LinearMap.ext fun x => rfl
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, ?_, fun y hy => hfV0 y hy, fun y hy => hfI y hy⟩
  show _ ∈ N.R ⊓ N.fixing N.Wt
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · show _ ∈ Subgroup.closure _
    apply Subgroup.subset_closure
    show N.F.InN _ ∧ N.F'.InN _
    rw [hcoe]
    exact ⟨hFs N.F hF (fun a => isotropicSpan_le_jointSpan_left N (e_mem_Xa N.F a a.isLt))
        (fun y hy => q_zero N fun b _ => symm0 H (hy b)) (fun w hw => hIIX _ (hU w (hWtU w hw))),
      hFs N.F' hF' (fun a => isotropicSpan_le_jointSpan_right N (e_mem_Xa N.F' a a.isLt))
        (fun y hy => q_zero N fun b hb =>
          symm0 H (orth_of N.F' (hIIX' _ (e_mem_II N b hb)) fun b' _ => hy b'))
        (fun w hw => hIIX' _ (hU w (hWtU w hw)))⟩
  · show _ ∈ fixingSubgroup (V ≃ₗ[K] V) ((N.Wt : Submodule K V) : Set V)
    rw [mem_fixingSubgroup_iff]
    intro y hy
    exact hfw y hy
end GlobalTheory.DegCnt.LiftS
