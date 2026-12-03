-- Prove2me | solution 1 for LateralTheory.E.ChasePf.Chase_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:33:36.779512+00:00
-- url     : https://prove2.me/submissions/89388949-3fe3-43f2-9f68-925f6b873928

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf
import Theorems.hex_93.hex_93.Thm_LateralTheory_E_ChasePf_pp_comp
import Theorems.hex_53.hex_66.Thm_LateralTheory_E_ChasePf_pp_id
import Theorems.hex_6f.hex_20.Thm_LateralTheory_E_ChasePf_psi_hom_fst
import Theorems.hex_cc.hex_da.Thm_LateralTheory_E_ChasePf_psi_hom_snd
import Theorems.hex_58.hex_af.Thm_LateralTheory_E_ChasePf_psi_inv_fst
import Theorems.hex_72.hex_99.Thm_LateralTheory_E_ChasePf_psi_inv_snd
import Theorems.hex_05.hex_6e.Thm_LateralTheory_E_ChasePf_cover2
import Theorems.hex_86.hex_e9.Thm_LateralTheory_E_ChasePf_inf2
import Theorems.hex_6f.hex_1c.Thm_LateralTheory_E_ChasePf_rL_rT
import Theorems.hex_6e.hex_e3.Thm_P2M_LateralTheory_E_ChasePf_pp3__f409d305502a
import Theorems.hex_4d.hex_63.Thm_LateralTheory_E_ChasePf_pp3
import Theorems.hex_6f.hex_b5.Thm_P2M_LateralTheory_E_ChasePf_pp2__0c4e3cb9b926
import Theorems.hex_e5.hex_c2.Thm_LateralTheory_E_ChasePf_pp32
import Theorems.hex_32.hex_e7.Thm_LateralTheory_E_ChasePf_pp24
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_hom_fst
attribute [reassoc] LateralTheory.E.ChasePf.psi_hom_snd
attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_inv_fst
attribute [reassoc (attr := simp)] LateralTheory.E.ChasePf.psi_inv_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
namespace LateralTheory.E.ChasePf
theorem _root_.solution : DiagramChase₂ := by
  intro hH hmv q J _ _ D c hc ha hcs hqs hu j0 X e U V hUV pU pV pW n i
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by ring⟩
  intro x
  obtain ⟨δ, hex, hnat⟩ := hmv hH (ZMod q) (tw q i)
  have cov : ∀ {Y : Scheme.{0}} (φ : Y ⟶ D.obj j0),
      Set.range (φ ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι ∪ Set.range (φ ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι = Set.univ :=
    fun φ => cover2 φ e.hom U V hUV
  have hinf : ∀ {Y : Scheme.{0}} (φ : Y ⟶ D.obj j0),
      φ ⁻¹ᵁ (e.hom ⁻¹ᵁ (U ⊓ V)) = φ ⁻¹ᵁ (e.hom ⁻¹ᵁ U) ⊓ φ ⁻¹ᵁ (e.hom ⁻¹ᵁ V) :=
    fun φ => inf2 φ e.hom U V

  obtain ⟨k1, f1, a1, ha1⟩ := (pU (m + 1) i).1 (pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι) _ _ x)
  obtain ⟨k2, f2, b1, hb1⟩ := (pV (m + 1) i).1 (pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) _ _ x)
  obtain ⟨k3, g1, g2, hg⟩ := IsCofiltered.cospan f1 f2

  obtain ⟨a2, ha2d⟩ : ∃ a2, a2 = pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ U) g1 f1 (g1 ≫ f1) rfl)) (tw q i) (m + 1) a1 :=
    ⟨_, rfl⟩
  obtain ⟨b2, hb2d⟩ : ∃ b2, b2 = pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ V) g2 f2 (g1 ≫ f1) hg.symm)) (tw q i) (m + 1) b1 :=
    ⟨_, rfl⟩
  have ha2 : pull _ (sch.map (rL D c j0 (e.hom ⁻¹ᵁ U) (g1 ≫ f1))) (tw q i) (m + 1) a2 =
      pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι) _ _ x := by
    rw [ha2d, pp_comp (rL_rT D c j0 _ g1 f1 _ rfl)]; exact ha1
  have hb2 : pull _ (sch.map (rL D c j0 (e.hom ⁻¹ᵁ V) (g1 ≫ f1))) (tw q i) (m + 1) b2 =
      pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) _ _ x := by
    rw [hb2d, pp_comp (rL_rT D c j0 _ g2 f2 _ hg.symm)]; exact hb1

  obtain ⟨dC, hdC⟩ : ∃ dC, dC = pull _ (sch.map (psi _ _ _ (hinf (D.map (g1 ≫ f1)))).inv) (tw q i) (m + 1)
      (pull _ (sch.map (pullback.fst _ _)) _ _ a2 - pull _ (sch.map (pullback.snd _ _)) _ _ b2) := ⟨_, rfl⟩
  have hd : pull _ (sch.map (rL D c j0 (e.hom ⁻¹ᵁ (U ⊓ V)) (g1 ≫ f1))) (tw q i) (m + 1) dC = 0 := by
    rw [hdC, map_sub, map_sub,
      pp3' (f' := (psi _ _ _ (hinf (c.π.app j0))).inv) (g' := pullback.fst _ _) (k' := rL D c j0 (e.hom ⁻¹ᵁ U) (g1 ≫ f1)) (by (first
  | (apply pullback.hom_ext <;> rw [← cancel_mono (Scheme.Opens.ι _)] <;>
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map])
  | (rw [← cancel_mono (Scheme.Opens.ι _)];
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map]))),
      pp3' (f' := (psi _ _ _ (hinf (c.π.app j0))).inv) (g' := pullback.snd _ _) (k' := rL D c j0 (e.hom ⁻¹ᵁ V) (g1 ≫ f1)) (by (first
  | (apply pullback.hom_ext <;> rw [← cancel_mono (Scheme.Opens.ι _)] <;>
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map])
  | (rw [← cancel_mono (Scheme.Opens.ι _)];
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map]))),
      ha2, hb2, pp3 (psi_inv_fst _ _ _ _), pp3 (psi_inv_snd _ _ _ _), sub_self]
  obtain ⟨k4, g4, hk4⟩ := (pW (m + 1) i).2 k3 (g1 ≫ f1) dC hd

  obtain ⟨a3, ha3d⟩ : ∃ a3, a3 = pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ U) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl))
      (tw q i) (m + 1) a2 := ⟨_, rfl⟩
  obtain ⟨b3, hb3d⟩ : ∃ b3, b3 = pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ V) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl))
      (tw q i) (m + 1) b2 := ⟨_, rfl⟩
  have hab : pull _ (sch.map (pullback.fst _ _)) _ _ a3 = pull _ (sch.map (pullback.snd (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ
      (e.hom ⁻¹ᵁ U)).ι (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι)) (tw q i) (m + 1) b3 := by
    have key : pull _ (sch.map (pullback.fst _ _)) _ _ a3 - pull _ (sch.map (pullback.snd (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ
        (e.hom ⁻¹ᵁ U)).ι (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι)) (tw q i) (m + 1) b3 =
        pull _ (sch.map (psi _ _ _ (hinf (D.map (g4 ≫ g1 ≫ f1)))).hom) _ _
          (pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ (U ⊓ V)) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl)) _ _ dC) := by
      have E3 : (pullback.fst (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι ≫ rT D j0 (e.hom ⁻¹ᵁ U) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl =
        (psi _ _ _ (hinf (D.map (g4 ≫ g1 ≫ f1)))).hom ≫ rT D j0 (e.hom ⁻¹ᵁ (U ⊓ V)) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl ≫
          (psi _ _ _ (hinf (D.map (g1 ≫ f1)))).inv ≫ pullback.fst (D.map (g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) := by (first
  | (apply pullback.hom_ext <;> rw [← cancel_mono (Scheme.Opens.ι _)] <;>
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map])
  | (rw [← cancel_mono (Scheme.Opens.ι _)];
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map]))
      have E4 : (pullback.snd (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι ≫ rT D j0 (e.hom ⁻¹ᵁ V) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl =
        (psi _ _ _ (hinf (D.map (g4 ≫ g1 ≫ f1)))).hom ≫ rT D j0 (e.hom ⁻¹ᵁ (U ⊓ V)) g4 (g1 ≫ f1) (g4 ≫ g1 ≫ f1) rfl ≫
          (psi _ _ _ (hinf (D.map (g1 ≫ f1)))).inv ≫ pullback.snd (D.map (g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) := by (first
  | (apply pullback.hom_ext <;> rw [← cancel_mono (Scheme.Opens.ι _)] <;>
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map])
  | (rw [← cancel_mono (Scheme.Opens.ι _)];
      simp [rL, rT, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition_assoc, ← Functor.map_comp_assoc, Cone.w_assoc, Cone.w, pullback.map]))
      rw [hdC, ha3d, hb3d]; simp only [map_sub]; rw [pp24 E3, pp24 E4]
    rw [hk4, map_zero] at key
    exact sub_eq_zero.mp key
  obtain ⟨xk, hxa, hxb⟩ := (hex (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι
    (cov _) (m + 1)).1 a3 b3 hab

  obtain ⟨x', hx'⟩ : ∃ x' : Ht q (sch.obj c.pt) (m + 1) i, x' = x -
      (show Ht q (sch.obj c.pt) (m + 1) i from pull _ (sch.map (c.π.app k4)) (tw q i) (m + 1) xk) := ⟨_, rfl⟩
  have h1 : pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι) _ _ x' = 0 := by
    rw [hx', map_sub, pp2' (f' := rL D c j0 _ (g4 ≫ g1 ≫ f1)) (g' := (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι) (by simp [rL]), hxa, ha3d,
      pp_comp (rL_rT D c j0 _ g4 (g1 ≫ f1) _ rfl), ha2, sub_self]
  have h2 : pull _ (sch.map (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) _ _ x' = 0 := by
    rw [hx', map_sub, pp2' (f' := rL D c j0 _ (g4 ≫ g1 ≫ f1)) (g' := (D.map (g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι) (by simp [rL]), hxb, hb3d,
      pp_comp (rL_rT D c j0 _ g4 (g1 ≫ f1) _ rfl), hb2, sub_self]
  obtain ⟨w, hw⟩ := ((hex (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι (cov _) m).2.2 x').mp
    ⟨h1, h2⟩

  obtain ⟨k5, f5, w5, hw5⟩ := (pW m i).1 (pull _ (sch.map (psi _ _ _ (hinf (c.π.app j0))).inv) _ _ w)
  obtain ⟨k6, h4, h5, hh⟩ := IsCofiltered.cospan (g4 ≫ g1 ≫ f1) f5
  obtain ⟨w6, hw6⟩ : ∃ w6, w6 = pull _ (sch.map (psi _ _ _ (hinf (D.map (h4 ≫ g4 ≫ g1 ≫ f1)))).hom) (tw q i) m
      (pull _ (sch.map (rT D j0 (e.hom ⁻¹ᵁ (U ⊓ V)) h5 f5 (h4 ≫ g4 ≫ g1 ≫ f1) hh.symm)) _ _ w5) := ⟨_, rfl⟩
  have hn := hnat (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (c.π.app j0 ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι
    (D.map (h4 ≫ g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ U)).ι (D.map (h4 ≫ g4 ≫ g1 ≫ f1) ⁻¹ᵁ (e.hom ⁻¹ᵁ V)).ι (cov _) (cov _)
    (rL D c j0 _ (h4 ≫ g4 ≫ g1 ≫ f1)) (rL D c j0 _ (h4 ≫ g4 ≫ g1 ≫ f1)) (c.π.app k6)
    (by simp [rL]) (by simp [rL]) m w6
  have hpb : pull _ (sch.map (pullback.map _ _ _ _ (rL D c j0 (e.hom ⁻¹ᵁ U) (h4 ≫ g4 ≫ g1 ≫ f1))
      (rL D c j0 (e.hom ⁻¹ᵁ V) (h4 ≫ g4 ≫ g1 ≫ f1)) (c.π.app k6) (by simp [rL]) (by simp [rL]))) (tw q i) m w6 = w := by
    rw [hw6, pp32 (f' := (psi _ _ _ (hinf (c.π.app j0))).hom) (g' := rL D c j0 _ f5) (by
      rw [← cancel_mono (Scheme.Opens.ι _)]
      simp only [Category.assoc, rT, rL, Scheme.Hom.resLE_comp_ι, psi_hom_fst_assoc]
      erw [pullback.lift_fst_assoc]
      simp [Scheme.Hom.resLE_comp_ι_assoc, Cone.w]), hw5,
      pp_comp (Iso.hom_inv_id _), pp_id rfl]
  refine ⟨k6, δ _ _ m w6 + pull _ (sch.map (D.map h4)) _ _ xk, ?_⟩
  rw [map_add, ← hn, hpb, hw, pp_comp (c.w h4), hx', sub_add_cancel]
end LateralTheory.E.ChasePf
