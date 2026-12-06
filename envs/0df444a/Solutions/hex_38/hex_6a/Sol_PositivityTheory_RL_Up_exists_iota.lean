-- Prove2me | solution 1 for PositivityTheory.RL.Up.exists_iota
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:19.514494+00:00
-- url     : https://prove2.me/submissions/df5131ea-4290-49a5-b816-e6c8424a2974

import Mathlib
import Definitions.hex_00.hex_dc.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieE
import Definitions.hex_f4.hex_2c.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieF
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Theorems.hex_8f.hex_21.Thm_PositivityTheory_RL_Up_exists_lf
import Theorems.hex_84.hex_be.Thm_PositivityTheory_RL_Up_ext_at
import Theorems.hex_1a.hex_c2.Thm_PositivityTheory_RL_map_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical RealInnerProductSpace Real SchwartzMap
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealWeil Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Up
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
theorem solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (J : Matrix β β (AE F E))
    (K : InfinitePlace F → Matrix β β ℂ)
    (hK : ∀ w (g : Matrix β β ℂ), gᴴ * K w * g = K w → gᵀ * J.map (piInf (τ w)) * g.map star = J.map (piInf (τ w))) :
    ∃ ι : SG K →* UG (cA σ) J, Continuous ι ∧ (∀ g, At (evI F) (((ι g).1 : Matrix β β (AE F E)) - 1)) ∧
      ∀ g w, ((ι g).1 : Matrix β β (AE F E)).map (piInf (τ w)) = g.1.1 w := by
  obtain ⟨L, hc, hL, hL'⟩ := exists_lf h τ β β
  have : ContinuousAdd (AE F E) := IsModuleTopology.toContinuousAdd (AF F) _
  have hG : ∀ (a : InfinitePlace F → Matrix β β ℂ) w, (1 + L (a - 1)).map (piInf (τ w)) = a w := fun a w => by
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), hL']
    simp
  let G : (InfinitePlace F → Matrix β β ℂ) →* Matrix β β (AE F E) :=
    { toFun := fun a => 1 + L (a - 1)
      map_one' := ext_at h τ (fun u hu => by rw [add_sub_cancel_left, hL _ u hu]) fun w => by
        rw [hG, Matrix.map_one _ (map_zero _) (map_one _)]
        rfl
      map_mul' := fun a c => ext_at h τ (fun u hu => by
        have e : (1 + L (a * c - 1)) - (1 + L (a - 1)) * (1 + L (c - 1)) =
            L (a * c - 1) - L (c - 1) - L (a - 1) * (1 + L (c - 1)) := by noncomm_ring
        rw [e, smul_sub, smul_sub, ← Matrix.smul_mul, hL _ u hu, hL _ u hu, hL _ u hu]
        simp) fun w => by
        rw [Matrix.map_mul, hG, hG, hG]
        rfl }
  have hGc : Continuous G := continuous_const.add (hc.comp (continuous_id.sub continuous_const))
  have hGU : ∀ g : SG K, (G g.1.1)ᵀ * J * (G g.1.1).map (cA σ) = J := fun g => by
    refine ext_at h τ (fun u hu => ?_) fun w => ?_
    · set N := L (g.1.1 - 1)
      have hN : u • N = 0 := hL _ u hu
      have e0 : (G g.1.1).map (cA σ) = 1 + N.map (cA σ) := by
        show (1 + N).map _ = _
        rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
      have e : (G g.1.1)ᵀ * J * (G g.1.1).map (cA σ) - J = Nᵀ * (J * (G g.1.1).map (cA σ)) + J * N.map (cA σ) := by
        rw [e0]
        show (1 + N)ᵀ * _ * _ - _ = _
        simp only [Matrix.transpose_add, Matrix.transpose_one]
        noncomm_ring
      have e1 : u • N.map (cA σ) = 0 := by
        ext i j
        have := congrArg (cA σ) (congrFun (congrFun hN i) j)
        simpa using this
      rw [e, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, e1, ← Matrix.transpose_smul, hN]
      simp
    · rw [map_form h, show (G g.1.1).map (piInf (τ w)) = _ from hG _ w]
      exact hK w _ (congrFun (show star g.1.1 * K * g.1.1 = K from g.2) w)
  refine ⟨((Units.map G).comp (SG K).subtype).codRestrict _ hGU,
    ((Continuous.units_map G hGc).comp continuous_subtype_val).subtype_mk _, fun g u hu => ?_, fun g w => hG _ w⟩
  show u • (1 + L (g.1.1 - 1) - 1) = 0
  rw [add_sub_cancel_left, hL _ u hu]
