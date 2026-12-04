-- Prove2me | Definitions.hex_00.hex_43.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
-- name    : Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_Emb2DiaMulVecIncVY
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:50:20.244999+00:00
-- url     : https://prove2.me/theorems/00439044-65f7-5ff0-807f-73f31c0817d0
-- title:
--   Emb2 Dia Mul Vec Inc VY
-- statement:
--   Definitions and structural lemmas for Emb2 Dia Mul Vec Inc VY, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/Emb2DiaMulVecIncVY.lean

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_74.hex_ce.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_StabClosed
import Definitions.hex_75.hex_bd.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_EmbMMul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_20.hex_df.Thm_PositivityTheory_ThKEnd_Two_Dual_map
import Theorems.hex_ab.hex_a0.Thm_PositivityTheory_ThKG_Tow_Levi_cA_cA
import Theorems.hex_fe.hex_a9.Thm_PositivityTheory_ThKG_Tow_Levi_form_skew
import Theorems.hex_cf.hex_45.Thm_PositivityTheory_ThKG_Tow_Levi_sig_sig
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.ThKEnd.Two
open scoped TensorProduct NNReal Matrix MatrixGroups Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKG.Tow.Levi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d d₁ d₂ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {W₂ : Spc F E d₂} {H : Plane E d d₁} {H₁ : Plane E d₁ d₂}
def cols {R : Type} (x y : Fin d → R) : Matrix (Fin d) (Fin 2) R := Matrix.of fun i j => ![x i, y i] j
theorem form_iota (hH : IsPlane σ H W W₁) (u v : Fin d₁ → E) : form σ W.J (H.ι *ᵥ u) (H.ι *ᵥ v) = form σ W₁.J u v := by
  have e : (fun i => σ ((H.ι *ᵥ v) i)) = H.ι.map σ *ᵥ fun i => σ (v i) := funext fun i => RingHom.map_mulVec σ.toRingHom H.ι v i
  rw [form, form, e, ← hH.gram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]
variable (h : IsCMExt F E σ) (hJ : ∀ i j, σ (W.J j i) = -W.J i j) (hH : IsPlane σ H W W₁) (hH₁ : IsPlane σ H₁ W₁ W₂)
include h hJ hH hH₁
theorem dual2 : Dual σ W.J (cols H.x (H.ι *ᵥ H₁.x)) (cols H.y (H.ι *ᵥ H₁.y)) := by
  have sk := form_skew (sig_sig h) hJ
  have ent : ∀ (x x' y y' : Fin d → E), (cols x x')ᵀ * W.J * (cols y y').map σ =
      !![form σ W.J x y, form σ W.J x y'; form σ W.J x' y, form σ W.J x' y'] := fun x x' y y' => by
    rw [Matrix.mul_assoc]
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have o1 : ∀ u, form σ W.J H.x (H.ι *ᵥ u) = 0 := fun u => by rw [sk, (hH.orth u).1, map_zero, neg_zero]
  have o2 : ∀ u, form σ W.J H.y (H.ι *ᵥ u) = 0 := fun u => by rw [sk, (hH.orth u).2, map_zero, neg_zero]
  refine ⟨sig_sig h, Matrix.ext hJ, ?_, ?_, ?_⟩
  · rw [ent, hH.xx, o1, (hH.orth _).1, form_iota hH, hH₁.xx]
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  · rw [ent, hH.yy, o2, (hH.orth _).2, form_iota hH, hH₁.yy]
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  · rw [ent, hH.xy, o1, (hH.orth _).2, form_iota hH, hH₁.xy, Matrix.one_fin_two]
def emb2 : SL(2, AE F E) →* UA σ W.J :=
  ((dual2 h hJ hH hH₁).map (c' := cA σ) (inclR (F := F) (AF F)) (fun _ => rfl) (cA_cA h)).emb.comp Matrix.SpecialLinearGroup.toGL
end PositivityTheory.ThKEnd.Two
end


