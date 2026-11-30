-- Prove2me | Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:50.994479+00:00
-- url     : https://prove2.me/theorems/c7f55dcf-3bc9-5d1a-9bc6-d094da8dbde7
-- title:
--   Unfolding Volume
-- statement:
--   Definitions and structural lemmas for Unfolding Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirVolumeRatios/VolumeClassRepresentatives/UnfoldingVolume.lean

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
namespace Formalism.L2.S.S7.UnfoldingVolume
section Basic
variable (I : AutInst)
theorem kone : (1 : I.Gf) ∈ I.Kset := (PI.WAU.Ksub I).one_mem
theorem kmul {x y : I.Gf} (hx : x ∈ I.Kset) (hy : y ∈ I.Kset) : x * y ∈ I.Kset :=
  (PI.WAU.Ksub I).mul_mem hx hy
theorem kinv {x : I.Gf} (hx : x ∈ I.Kset) : x⁻¹ ∈ I.Kset := (PI.WAU.Ksub I).inv_mem hx
def Ky (y : I.Gf) : Set I.Gf := {x | y⁻¹ * x ∈ I.Kset}
def FD (ys : Finset I.Gf) (D : I.Gf → Set I.Ginf) : Set I.GA := ⋃ y ∈ ys, D y ×ˢ Ky I y
end Basic
section FDom
variable (I : AutInst)
end FDom
section Reps
variable (I : AutInst)
def clsSetoid : Setoid I.Gf where
  r a b := ∃ γ ∈ I.GFset, ∃ k ∈ I.Kset, b = γ.2 * a * k
  iseqv := by
    refine ⟨fun a => ⟨1, rrg_one_mem I, 1, kone I, ?_⟩, fun {a b} h => ?_, fun {a b c} h h' => ?_⟩
    · show a = 1 * a * 1
      group
    · obtain ⟨γ, hγ, k, hk, rfl⟩ := h
      refine ⟨γ⁻¹, rrg_inv_mem I hγ, k⁻¹, kinv I hk, ?_⟩
      show a = γ.2⁻¹ * (γ.2 * a * k) * k⁻¹
      group
    · obtain ⟨γ, hγ, k, hk, rfl⟩ := h
      obtain ⟨δ, hδ, k', hk', rfl⟩ := h'
      refine ⟨δ * γ, rrg_mul_mem I hδ hγ, k * k', kmul I hk hk', ?_⟩
      show δ.2 * (γ.2 * a * k) * k' = δ.2 * γ.2 * a * (k * k')
      group
end Reps
end Formalism.L2.S.S7.UnfoldingVolume


