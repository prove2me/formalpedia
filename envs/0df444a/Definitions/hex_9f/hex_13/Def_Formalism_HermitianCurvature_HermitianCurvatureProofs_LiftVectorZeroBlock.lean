-- Prove2me | Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:59:19.364507+00:00
-- url     : https://prove2.me/theorems/9f13cf6b-bc8f-4f17-9d13-5eba5f083630
-- title:
--   Lift Vector Zero Block
-- statement:
--   Definitions and structural lemmas for Lift Vector Zero Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftVectorZeroBlock.lean

import Definitions.hex_84.hex_55.Def_Formalism_HermitianCurvature_StatementHeads
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_60.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx7_shS
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e3.hex_23.Thm_PIQnLT_herm_liftVec
import Theorems.hex_af.hex_09.Thm_PIQnLT_mulVec_liftVec
import Theorems.hex_2f.hex_83.Thm_PI_QnLevBasicsW_level_group_homomorphism
import Theorems.hex_2b.hex_a1.Thm_PI_QnLevBasicsW_level_group_unitary_hermitian
import Theorems.hex_0c.hex_69.Thm_PI_QnLevBasicsW_level_group_unitary_weyl
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_54.hex_04.Thm_QnGlevImageW_glevImage_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
def shS (l : Fin ρ) : Fin (1 + ρ) := ⟨l.val + 1, by omega⟩
theorem consC_sh (t : ℂ) (c : Fin ρ → ℂ) (l : Fin ρ) : consC t c (shS l) = c l := by
  simp [consC, shS]
theorem omX_consC {t : ℂ} (ht : t ≠ 0) (c : Fin ρ → ℂ) : consC t c ∈ OmX (1 + ρ) ↔ c ∈ OmX ρ := by
  simp only [OmX, Set.mem_setOf_eq]
  constructor
  · intro h l
    have := h (shS l)
    rwa [consC_sh] at this
  · intro h l
    unfold consC
    split_ifs with hl
    · exact ht
    · exact h _
def trF {E : Type*} (t : ℂ) (Φ : Fn k (1 + ρ) E) : Fn k ρ E := fun c g => Φ (consC t c) (ιLev k 1 ρ g)
theorem ιLev_comp (g : Mx k 0) : ιLev k 1 ρ (ιLev k ρ 0 g) = ιLev k (1 + ρ) 0 g := by
  ext p q
  simp only [ιLev]
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> first | rfl | omega | (congr 1 <;> ext <;> simp only [Fin.val_mk] <;> omega)
def blk0 (z : Fin (2 * ρ + k + 1) → ℂ) : Fin (2 * 0 + k + 1) → ℂ := fun j => z ⟨ρ + j.val, by omega⟩
theorem ιLev_inj {g g' : Mx k ρ} (h : ιLev k 1 ρ g = ιLev k 1 ρ g') : g = g' := by
  ext a b
  have h1 := congrFun (congrFun h ⟨a.val + 1, by omega⟩) ⟨b.val + 1, by omega⟩
  have ha : a.val ≤ 2 * ρ + k := by have := a.isLt; omega
  have hb : b.val ≤ 2 * ρ + k := by have := b.isLt; omega
  simpa [ιLev, ha, hb] using h1
theorem glev_image_last (r : ℕ) : Glev k r (Fin.last r) = ιLev k r 0 '' UH (Hpk k 0) :=
  QnGlevImageW.glevImage_of PI.QnLevBasicsW.level_group_homomorphism PI.QnLevBasicsW.level_group_unitary_hermitian k r 0
theorem glev_iota (g : Mx k ρ) : ιLev k 1 ρ g ∈ Glev k (1 + ρ) (Fin.last (1 + ρ)) ↔ g ∈ Glev k ρ (Fin.last ρ) := by
  rw [glev_image_last, glev_image_last]
  constructor
  · rintro ⟨g0, hg0, he⟩
    exact ⟨g0, hg0, ιLev_inj ((ιLev_comp g0).trans he)⟩
  · rintro ⟨g0, hg0, rfl⟩
    exact ⟨g0, hg0, (ιLev_comp g0).symm⟩
theorem fvec_last (r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : fvec k r z (Fin.last r) = z := by
  simp [fvec]
theorem zeta_iota (z z' : Fin (2 * ρ + k + 1) → ℂ) (g : Mx k ρ) :
    zetaL k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') (Fin.last (1 + ρ)) (ιLev k 1 ρ g) =
      zetaL k ρ z z' (Fin.last ρ) g := by
  unfold zetaL
  rw [fvec_last, fvec_last, fvec_last, fvec_last, PIQnLT.mulVec_liftVec, PIQnLT.herm_liftVec]
theorem tz_iota (z : Fin (2 * ρ + k + 1) → ℂ) : Tz k (1 + ρ) (liftVec k 1 ρ z) = Tz k ρ z := by
  unfold Tz; rw [PIQnLT.herm_liftVec]
theorem ggl_iota (z z' : Fin (2 * ρ + k + 1) → ℂ) (g : Mx k ρ) :
    GGl k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') (ιLev k 1 ρ g) = GGl k ρ z z' g := by
  unfold GGl; rw [zeta_iota, tz_iota, tz_iota]
theorem domR_iota {t : ℂ} (ht : t ≠ 0) (z z' : Fin (2 * ρ + k + 1) → ℂ) (c : Fin ρ → ℂ) (g : Mx k ρ) :
    (consC t c, ιLev k 1 ρ g) ∈ DomR k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') ↔ (c, g) ∈ DomR k ρ z z' := by
  show (consC t c ∈ OmX (1 + ρ) ∧ ιLev k 1 ρ g ∈ Glev k (1 + ρ) (Fin.last (1 + ρ)) ∧
      0 < GGl k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') (ιLev k 1 ρ g)) ↔
    (c ∈ OmX ρ ∧ g ∈ Glev k ρ (Fin.last ρ) ∧ 0 < GGl k ρ z z' g)
  rw [omX_consC ht, glev_iota, ggl_iota]
theorem contDiff_consC (t : ℂ) : ContDiff ℝ ∞ (consC (ρ := ρ) t) := by
  refine contDiff_pi.2 (fun l => ?_)
  by_cases h : l.val = 0
  · simp only [consC, h, ↓reduceDIte]
    exact contDiff_const
  · simp only [consC, h, ↓reduceDIte]
    exact contDiff_pi.1 contDiff_id _
theorem contDiff_ιLev : ContDiff ℝ ∞ (ιLev k 1 ρ) := by
  refine contDiff_pi.2 (fun p => contDiff_pi.2 (fun q => ?_))
  unfold ιLev
  split_ifs
  · exact contDiff_pi.1 (contDiff_pi.1 contDiff_id _) _
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
variable {Wp Wq : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
theorem trF_mem {t : ℂ} (ht : t ≠ 0) {z z' : Fin (2 * ρ + k + 1) → ℂ} {π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp)}
    {π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)} {Φ : Fn k (1 + ρ) (Wq →L[ℂ] Wp)}
    (hΦ : Φ ∈ RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π') :
    trF t Φ ∈ RadSp k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y)) := by
  obtain ⟨h0, hs, he⟩ := hΦ
  refine ⟨fun x hx => h0 _ fun h => hx ((domR_iota ht z z' x.1 x.2).1 h), fun x₀ hx₀ => ?_,
    fun x hx h hh h' hh' => ?_⟩
  · obtain ⟨U, F, hU, hxU, hF, hΦF⟩ := hs _ ((domR_iota ht z z' x₀.1 x₀.2).2 hx₀)
    let e : (Fin ρ → ℂ) × Mx k ρ → (Fin (1 + ρ) → ℂ) × Mx k (1 + ρ) := fun x => (consC t x.1, ιLev k 1 ρ x.2)
    have he_c : ContDiff ℝ ∞ e :=
      ((contDiff_consC t).comp contDiff_fst).prodMk (contDiff_ιLev.comp contDiff_snd)
    refine ⟨e ⁻¹' U, F ∘ e, hU.preimage he_c.continuous, hxU, hF.comp he_c.contDiffOn (fun x hx => hx),
      fun x hx hg => ?_⟩
    exact hΦF (e x) hx ((glev_iota x.2).2 hg)
  · have hx' := (domR_iota ht z z' x.1 x.2).2 hx
    show Φ (consC t x.1) (ιLev k 1 ρ (h * x.2 * h')) = _
    rw [(PI.QnLevBasicsW.level_group_homomorphism k 1 ρ).2, (PI.QnLevBasicsW.level_group_homomorphism k 1 ρ).2]
    exact he _ hx' _ (PI.QnLevBasicsW.level_group_unitary_weyl k 1 ρ z h hh) _ (PI.QnLevBasicsW.level_group_unitary_weyl k 1 ρ z' h' hh')
def trL {t : ℂ} (ht : t ≠ 0) (z z' : Fin (2 * ρ + k + 1) → ℂ) (π : Mx k (1 + ρ) → (Wp →L[ℂ] Wp))
    (π' : Mx k (1 + ρ) → (Wq →L[ℂ] Wq)) :
    RadSp k (1 + ρ) (liftVec k 1 ρ z) (liftVec k 1 ρ z') π π' →ₗ[ℂ]
      RadSp k ρ z z' (fun y => π (ιLev k 1 ρ y)) (fun y => π' (ιLev k 1 ρ y)) where
  toFun Φ := ⟨trF t (Φ : Fn k (1 + ρ) (Wq →L[ℂ] Wp)), trF_mem ht Φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def insL : (Fin ρ → ℂ) →L[ℝ] (Fin (1 + ρ) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := consC 0
      map_add' := fun u v => by
        ext l; simp only [consC, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a v => by
        ext l; simp only [consC, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
end Formalism.FourierDecayAlt.P.PBH


