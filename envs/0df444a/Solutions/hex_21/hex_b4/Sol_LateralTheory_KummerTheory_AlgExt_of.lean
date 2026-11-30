-- Prove2me | solution 1 for LateralTheory.KummerTheory.AlgExt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:40:53.961729+00:00
-- url     : https://prove2.me/submissions/eeb54e47-3bb3-4610-a9de-a07bd8735b79

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf
import Theorems.hex_ab.hex_01.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_cancel
import Theorems.hex_90.hex_20.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_sch_iso
import Theorems.hex_65.hex_ac.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_fst_comp
import Theorems.hex_f1.hex_82.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_fst_congr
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



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory
open LateralTheory.KummerTheory.AlgExtPf
namespace LateralTheory.KummerTheory
theorem _root_.solution (hP : Place) : AlgExt := by
  intro hE2 hE3 q _ k K _ _ _ _ f hq X p _ _ i
  let _ := f.toAlgebra
  obtain ⟨T, σ, hσ, hres, hAIC, hSH⟩ := hP k K
  have hqT : IsUnit ((q : ℕ) : T) := by simpa using hq.map σ
  set gσ : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of k) := Spec.map (CommRingCat.ofHom σ) with hgσ
  set gr : Spec (CommRingCat.of (IsLocalRing.ResidueField T)) ⟶ Spec (CommRingCat.of T) :=
    Spec.map (CommRingCat.ofHom (IsLocalRing.residue T)) with hgr
  have e2 := hE2 q T hSH hqT (pullback.snd p gσ) i

  have hiso : IsIso (CommRingCat.ofHom ((IsLocalRing.residue T).comp σ)) :=
    (RingEquiv.ofBijective _ hres).toCommRingCatIso.isIso_hom
  have hcomp : gr ≫ gσ = Spec.map (CommRingCat.ofHom ((IsLocalRing.residue T).comp σ)) := by
    rw [hgr, hgσ, ← Spec.map_comp]; rfl
  have hs : Eqv (ZMod q) (sch.map (pullback.fst p (gr ≫ gσ))) (tw q i) := by
    rw [hcomp]; exact eqv_sch_iso _ _
  rw [← pullbackLeftPullbackSndIso_inv_fst, Functor.map_comp, Functor.map_comp] at hs
  have hT : Eqv (ZMod q) (sch.map (pullback.fst p gσ)) (tw q i) :=
    eqv_cancel _ (eqv_cancel _ hs (eqv_sch_iso _ _)) e2

  have e3 := hE3 q T hAIC hqT (pullback.snd p gσ) i
  let eK : FractionRing T ≃+* K := (IsLocalization.algEquiv (nonZeroDivisors T) (FractionRing T) K).toRingEquiv
  set gj : Spec (CommRingCat.of (FractionRing T)) ⟶ Spec (CommRingCat.of T) :=
    Spec.map (CommRingCat.ofHom (algebraMap T (FractionRing T))) with hgj
  set ge : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (FractionRing T)) :=
    Spec.map (CommRingCat.ofHom eK.toRingHom) with hge
  have hge_iso : IsIso ge := by
    have : IsIso (CommRingCat.ofHom eK.toRingHom) := eK.toCommRingCatIso.isIso_hom
    rw [hge]; infer_instance
  have hfac : (ge ≫ gj) ≫ gσ = Spec.map (CommRingCat.ofHom f) := by
    rw [hge, hgj, hgσ, ← Spec.map_comp, ← Spec.map_comp]
    congr 1; ext x
    have h1 := hσ x
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    change eK (algebraMap T (FractionRing T) (σ x)) = f x
    rw [show f x = algebraMap k K x from rfl, ← h1]
    exact (IsLocalization.algEquiv (nonZeroDivisors T) (FractionRing T) K).commutes (σ x)
  refine eqv_fst_congr _ p hfac (eqv_fst_comp _ p gσ (ge ≫ gj) ?_ hT)
  refine eqv_fst_comp _ _ gj ge ?_ e3
  exact eqv_sch_iso _ _
end LateralTheory.KummerTheory
