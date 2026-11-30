-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.sIdx_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:14:34.624805+00:00
-- url     : https://prove2.me/submissions/b90da209-d9b2-4548-9d76-f35de3072b23

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_f4.hex_c6.Thm_Formalism_MainNotions_LatticeVariant_isLatIn_vecOf
import Theorems.hex_c3.hex_97.Thm_Formalism_MainNotions_LatticeVariant_linearIndependent_vecOf
import Theorems.hex_3d.hex_8d.Thm_Formalism_MainNotions_LatticeVariant_sIdx_vecOf
import Theorems.hex_ae.hex_00.Thm_Formalism_MainNotions_LatticeVariant_span_one_tmul
import Theorems.hex_06.hex_d7.Thm_Formalism_MainNotions_LatticeVariant_linearIndependent_one_tmul
import Theorems.hex_c5.hex_88.Thm_Formalism_MainNotions_LatticeVariant_comm_lTensor_eq_vecOf
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open scoped TensorProduct
open Formalism.MainNotions.IntegralHeckeForms (IsLatIn)
open Formalism.MainNotions.BlochKatoReduction.Gen (nval)
variable {O Fm : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup Fm] [Module O Fm]
  {B : Submodule O Fm} {d : ℕ} (β : Module.Basis (Fin d) O B)
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {Λ : Type} [CommRing Λ] [Algebra O Λ] [Module.Flat O Λ]
    {R' : Type} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra O R']
    (hinj : Function.Injective (algebraMap O R')) (l : ℕ) (ev : Λ →ₐ[O] R')
    {w : Fin d → Fm ⊗[O] Λ} (h : ∀ a, IntIn B Λ (w a)) (hdet : ev (mxOf β Λ w).det ≠ 0)
    {V' : Submodule R' (R' ⊗[O] Fm)} (hV : IsLatIn (B.baseChange R') V') :
    LinearIndependent R' (fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a))) ∧
    IsLatIn (Submodule.span R'
      (Set.range fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a)))) V' ∧
    Formalism.MainNotions.IntegralHeckeForms.sIdx l (B.baseChange R') (Submodule.span R'
      (Set.range fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a)))) =
        nval R' l (ev (mxOf β Λ w).det) := by
  have hz : (fun a => (TensorProduct.comm O Fm R') (ev.toLinearMap.lTensor Fm (w a))) =
      vecOf (fun t => (1 : R') ⊗ₜ[O] (β t : Fm)) ((mxOf β Λ w).map ev) :=
    funext fun a => comm_lTensor_eq_vecOf β ev h a
  have hd : ((mxOf β Λ w).map ev).det = ev (mxOf β Λ w).det := by
    rw [AlgHom.map_det]
    rfl
  have hd0 : ((mxOf β Λ w).map ev).det ≠ 0 := by rw [hd]; exact hdet
  have he := linearIndependent_one_tmul β R' hinj
  rw [hz, ← span_one_tmul β R', ← hd]
  rw [← span_one_tmul β R'] at hV
  exact ⟨linearIndependent_vecOf he hd0, isLatIn_vecOf hV hd0, sIdx_vecOf l he hd0⟩
end Formalism.MainNotions.LatticeVariant
