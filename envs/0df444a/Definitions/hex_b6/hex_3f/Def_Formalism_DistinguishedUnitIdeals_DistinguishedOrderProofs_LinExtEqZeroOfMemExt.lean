-- Prove2me | Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:11:46.08141+00:00
-- url     : https://prove2.me/theorems/b63f422c-db97-4294-b39b-70a3f0926211
-- title:
--   Lin Ext Eq Zero Of Mem Ext
-- statement:
--   Definitions and structural lemmas for Lin Ext Eq Zero Of Mem Ext, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
open PowerSeries
section Scalar
variable {O : Type} [CommRing O] [IsDomain O]
def IsSat (ϖ : O) (P : PowerSeries O) : Prop :=
  ∀ (N : ℕ) (z : PowerSeries O), P ∣ C (ϖ ^ N) * z → P ∣ z
end Scalar
section DVR
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end DVR
section Linear
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
def linExt (g : (Fin r → O) →ₗ[O] O) : (Fin r → PowerSeries O) →ₗ[PowerSeries O] PowerSeries O where
  toFun u := ∑ i, u i * C (g (Pi.single i 1))
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a u := by simp [Finset.mul_sum, mul_assoc]
def vecExt (f : (Fin r → O) →ₗ[O] (Fin r → O)) (u : Fin r → PowerSeries O) :
    Fin r → PowerSeries O :=
  fun j => linExt (LinearMap.proj j ∘ₗ f) u
end Linear
section Quot
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Quot
section Decomp
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Decomp
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
end Main
section Proof
end Proof
end Formalism.ExponentWindows


