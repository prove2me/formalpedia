-- Prove2me | Definitions.hex_8e.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GThick
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_GThick
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:06:25.338545+00:00
-- url     : https://prove2.me/theorems/8e1eeab5-0d7a-51cc-a7f2-e376d320a6d4
-- title:
--   GThick
-- statement:
--   Definitions and structural lemmas for GThick, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/GThick.lean

import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_Smoothing
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
import Definitions.hex_e5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnf
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic
def thB {L : Type} [Field L] [NumberField L] {N : ℕ} (h : HS L N) :
    VR L N →ₗ[ℝ] VR L N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ w, (star (x w) ⬝ᵥ (mat h w *ᵥ y w)).re)
    (fun x x' y => by simp [add_dotProduct, Finset.sum_add_distrib])
    (fun c x y => by simp [smul_dotProduct, Finset.mul_sum])
    (fun x y y' => by simp [mulVec_add, dotProduct_add, Finset.sum_add_distrib])
    (fun c x y => by simp [mulVec_smul, dotProduct_smul, Finset.mul_sum])
def thKB {L : Type} [Field L] [NumberField L] {N : ℕ} (c C' : ℝ)
    (B : Matrix (Fin N) (Fin N) (𝓞 L)) : Set (HS L N) :=
  {k | (∀ v : Lat L N, v ≠ 0 → c ≤ q k v) ∧ ∀ a, q k (fun i => B i a) ≤ C'}
end PositivityTheory.KB.SmoothPartitionUnityBasic
end


