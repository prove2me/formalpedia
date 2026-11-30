-- Prove2me | Definitions.hex_37.hex_bd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_SharpEquivApply
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_SharpEquivApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:42:37.867439+00:00
-- url     : https://prove2.me/theorems/37bd24a9-f8d8-5825-9672-66fed7ee1028
-- title:
--   Sharp Equiv Apply
-- statement:
--   Definitions and structural lemmas for Sharp Equiv Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/SharpEquivApply.lean

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
section O
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
theorem cj_mem_O (L : LocE F E) {x : E} (hx : x ∈ L.O) : L.cj x ∈ L.O := by
  rw [L.O_def] at hx ⊢
  exact hx.map ((L.cj : E →ₐ[F] E).restrictScalars 𝒪[F])
end O
section Pair
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
theorem h_add_right (x y y' : V) : H.h x (y + y') = H.h x y + H.h x y' := by
  rw [H.h_herm (y + y') x, H.h_add_left, map_add, ← H.h_herm, ← H.h_herm]
theorem h_smul_right (a : E) (x y : V) : H.h x (a • y) = M.L.cj a * H.h x y := by
  rw [H.h_herm (a • y) x, H.h_smul_left, map_mul, ← H.h_herm]
theorem h_zero_right (x : V) : H.h x 0 = 0 := by
  rw [H.h_herm 0 x, H.h_zero_left, map_zero]
def hLm (y : V) : V →ₗ[E] E where
  toFun v := H.h v y
  map_add' x x' := H.h_add_left x x' y
  map_smul' a x := by simp [H.h_smul_left]
theorem h_sum_left {ι : Type} (s : Finset ι) (c : ι → E) (g : ι → V) (y : V) :
    H.h (∑ i ∈ s, c i • g i) y = ∑ i ∈ s, c i * H.h (g i) y := by
  have := map_sum (hLm H y) (fun i => c i • g i) s
  simp only [map_smul, smul_eq_mul] at this
  exact this
def pairing {ι : Type} (g : ι → V) : V →ₗ[E] (ι → E) where
  toFun v i := H.h v (g i)
  map_add' x y := by funext i; simp [H.h_add_left]
  map_smul' a x := by funext i; simp [H.h_smul_left]
def gramH {ι : Type} (g : ι → V) : Matrix ι ι E := Matrix.of fun i j => H.h (g i) (g j)
theorem pairing_sum {ι : Type} [Fintype ι] (g : ι → V) (c : ι → E) :
    pairing H g (∑ i, c i • g i) = Matrix.vecMul c (gramH H g) := by
  funext j
  simp [pairing, gramH, Matrix.vecMul, dotProduct, h_sum_left H]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def pairSpan (g : ι → V) : Submodule.span E (Set.range g) →ₗ[E] (ι → E) :=
  (pairing H g).comp (Submodule.span E (Set.range g)).subtype
theorem pairSpan_bij (g : ι → V) (hG : IsUnit (gramH H g).det) :
    Function.Bijective (pairSpan H g) := by
  constructor
  · intro x y hxy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 x.2
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 y.2
    have h1 : Matrix.vecMul c (gramH H g) = Matrix.vecMul d (gramH H g) := by
      rw [← pairing_sum, ← pairing_sum, hc, hd]; exact hxy
    have h2 : c = d := by
      have := congrArg (fun w => Matrix.vecMul w (gramH H g)⁻¹) h1
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG] using this
    apply Subtype.ext
    rw [← hc, ← hd, h2]
  · intro y
    refine ⟨⟨∑ i, (Matrix.vecMul y (gramH H g)⁻¹) i • g i,
      (Submodule.mem_span_range_iff_exists_fun E).2 ⟨_, rfl⟩⟩, ?_⟩
    show pairing H g (∑ i, (Matrix.vecMul y (gramH H g)⁻¹) i • g i) = y
    rw [pairing_sum, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG, Matrix.vecMul_one]
def pairEquiv (g : ι → V) (hG : IsUnit (gramH H g).det) :
    Submodule.span E (Set.range g) ≃ₗ[E] (ι → E) :=
  LinearEquiv.ofBijective (pairSpan H g) (pairSpan_bij H g hG)
theorem pairEquiv_apply (g : ι → V) (hG : IsUnit (gramH H g).det)
    (x : Submodule.span E (Set.range g)) (i : ι) : pairEquiv H g hG x i = H.h x (g i) := rfl
end Pair
section Sharp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
theorem mem_MMsharp_iff {r : ℕ} (t : Term V M r) (u : V) :
    u ∈ MMsharp H t ↔ u ∈ Submodule.span E (Set.range (H.MMfam t)) ∧
      ∀ i, H.h u (H.MMfam t i) ∈ M.L.O := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => h2 _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun m hm => ?_⟩
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h2 i
    | zero => rw [h_zero_right]; exact M.L.O.zero_mem
    | add x y _ _ hx hy => rw [h_add_right]; exact M.L.O.add_mem hx hy
    | smul a x _ hx =>
      rw [Subring.smul_def, h_smul_right]; exact M.L.O.mul_mem (cj_mem_O M.L a.2) hx
theorem mem_MMo_iff {r : ℕ} (t : Term V M r) (u : V) :
    u ∈ MMo H t ↔ ∃ c : Fin (r + 1) ⊕ Fin (r + 1) → M.L.O, ∑ i, (c i : E) • H.MMfam t i = u := by
  unfold MMo
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [Subring.smul_def]
def sharpEquiv {r : ℕ} (t : Term V M r) (hG : IsUnit (gramH H (H.MMfam t)).det) :
    ↥(MMsharp H t) ≃ₗ[M.L.O] (Fin (r + 1) ⊕ Fin (r + 1) → M.L.O) where
  toFun u i := ⟨H.h u (H.MMfam t i), ((mem_MMsharp_iff H t u).1 u.2).2 i⟩
  map_add' x y := by funext i; apply Subtype.ext; simp [H.h_add_left]
  map_smul' a x := by
    funext i; apply Subtype.ext
    simp [Subring.smul_def, H.h_smul_left]
  invFun y := ⟨(pairEquiv H (H.MMfam t) hG).symm (fun i => (y i : E)), by
    rw [mem_MMsharp_iff]
    refine ⟨Submodule.coe_mem _, fun i => ?_⟩
    have := congrFun ((pairEquiv H (H.MMfam t) hG).apply_symm_apply (fun i => (y i : E))) i
    rw [pairEquiv_apply] at this
    rw [this]; exact (y i).2⟩
  left_inv u := by
    apply Subtype.ext
    have hs : (u : V) ∈ Submodule.span E (Set.range (H.MMfam t)) :=
      ((mem_MMsharp_iff H t u).1 u.2).1
    have : (pairEquiv H (H.MMfam t) hG).symm (fun i => H.h u (H.MMfam t i)) = ⟨u, hs⟩ := by
      rw [LinearEquiv.symm_apply_eq]; funext i; rfl
    simp only [this]
  right_inv y := by
    funext i; apply Subtype.ext
    have := congrFun ((pairEquiv H (H.MMfam t) hG).apply_symm_apply (fun i => (y i : E))) i
    rw [pairEquiv_apply] at this
    exact this
theorem sharpEquiv_apply {r : ℕ} (t : Term V M r) (hG : IsUnit (gramH H (H.MMfam t)).det)
    (u : ↥(MMsharp H t)) (i) : (sharpEquiv H t hG u i : E) = H.h u (H.MMfam t i) := rfl
def relSub {r : ℕ} (t : Term V M r) : Submodule M.L.O (Fin (r + 1) ⊕ Fin (r + 1) → M.L.O) where
  carrier := {y | ∃ c : Fin (r + 1) ⊕ Fin (r + 1) → M.L.O,
    ∀ j, (y j : E) = ∑ i, (c i : E) * H.h (H.MMfam t i) (H.MMfam t j)}
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, fun j => ?_⟩
    simp only [Pi.add_apply, Subring.coe_add, hc j, hd j, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨0, fun j => by simp⟩
  smul_mem' := by
    rintro a y ⟨c, hc⟩
    refine ⟨a • c, fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Subring.coe_mul, hc j, Finset.mul_sum, mul_assoc]
theorem map_sharp_MMo {r : ℕ} (t : Term V M r) (hG : IsUnit (gramH H (H.MMfam t)).det) :
    ((MMo H t).comap (MMsharp H t).subtype).map (sharpEquiv H t hG : _ →ₗ[M.L.O] _) =
      relSub H t := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨c, hc⟩ := (mem_MMo_iff H t u).1 hu
    refine ⟨c, fun j => ?_⟩
    rw [LinearEquiv.coe_coe, sharpEquiv_apply, ← hc, h_sum_left]
  · rintro ⟨c, hc⟩
    have hs : (∑ i, (c i : E) • H.MMfam t i) ∈ MMsharp H t := by
      rw [mem_MMsharp_iff]
      refine ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩), fun j => ?_⟩
      rw [h_sum_left, ← hc j]; exact (y j).2
    refine ⟨⟨_, hs⟩, (mem_MMo_iff H t _).2 ⟨c, rfl⟩, ?_⟩
    funext j; apply Subtype.ext
    rw [LinearEquiv.coe_coe, sharpEquiv_apply, h_sum_left, ← hc j]
def ddEquiv {r : ℕ} (t : Term V M r) (hG : IsUnit (gramH H (H.MMfam t)).det) :
    DDt H t ≃ₗ[M.L.O] (Fin (r + 1) ⊕ Fin (r + 1) → M.L.O) ⧸ relSub H t :=
  Submodule.Quotient.equiv _ _ (sharpEquiv H t hG) (map_sharp_MMo H t hG)
end Sharp
end Formalism.L2.SG.LocalCountModules.LocCntCommon


