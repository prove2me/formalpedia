-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagProjTrdegLe_trdeg_flag_zero_le_203eaa91b6c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:33.379269+00:00
-- url     : https://prove2.me/submissions/b6f874b4-1aaa-4b85-94b0-38a51c63eefd

import Mathlib
import Definitions.hex_15.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagProjSpecialDimSteps
import Definitions.hex_04.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureModel
import Definitions.hex_cf.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PAdjoinTrdegAdd
import Definitions.hex_00.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosurePullback
import Definitions.hex_fa.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagProjTrdegLe
import Theorems.hex_cd.hex_df.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagProjTrdegLe_trdeg_quot_ker_eq_range_ea734c1d0c2f
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_d8.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_pointIdeal_algebraMap_218307a49609
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.FlagProjTrdegLe
namespace GroundTheory.Heights₂.Heights.NumbersDVR.FlagProjTrdegLe
theorem _root_.solution {O Ω K : Type} [CommRing O] [Field Ω] [Algebra O Ω] {ι : K → Type} {N M M' : ℕ}
    {E : Type} [AddCommGroup E] [Module Ω E] {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
    (y : (Σ k, ι k) → Ω) (w e : Module.Basis (Fin N) Ω E) (φ : Fin M → Module.Dual Ω E)
    (φ' : Fin M' → Module.Dual Ω E) (t : Fin N → Φ) :
    Algebra.trdeg O (MRing (bundleIdx (bundleIdx ι M) M') O ⧸ pointIdeal O (flagClosurePt y w e φ φ' t 0)) ≤
      Algebra.trdeg O (MRing ι O ⧸ pointIdeal O y) := by
  let ren : MvPolynomial K Φ →ₐ[O] MvPolynomial (Option (Option K)) Φ :=
    (rename (fun k : K => some (some k)) : MvPolynomial K Φ →ₐ[Φ] _).restrictScalars O
  have hren : Function.Injective ren :=
    rename_injective _ ((Option.some_injective _).comp (Option.some_injective _))
  have hG : pointConeMap O (flagClosurePt y w e φ φ' t 0) =
      (ren.comp (pointConeMap O (fun p => algebraMap Ω Φ (y p)))).comp (aeval (zeroNewBlocks (O := O))) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨(_ | _ | k), i⟩ <;>
      simp [ren, pointConeMap, flagClosurePt, pairProjCoord, projCoord, flagCoord, zeroNewBlocks]
  rw [← pointIdeal_algebraMap (O := O) (Φ := Φ) y]
  unfold pointIdeal
  rw [trdeg_quot_ker_eq_range (pointConeMap O (flagClosurePt y w e φ φ' t 0)) (AlgHom.id O _) (fun _ _ h => h),
    trdeg_quot_ker_eq_range (pointConeMap O (fun p => algebraMap Ω Φ (y p))) ren hren, AlgHom.id_comp, hG]
  exact trdeg_le_of_injective (Subalgebra.inclusion (AlgHom.range_comp_le_range _ _))
    (Subalgebra.inclusion_injective _)
end GroundTheory.Heights₂.Heights.NumbersDVR.FlagProjTrdegLe
