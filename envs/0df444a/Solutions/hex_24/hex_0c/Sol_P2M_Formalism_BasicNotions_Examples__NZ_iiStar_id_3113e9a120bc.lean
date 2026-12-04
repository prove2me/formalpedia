-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_iiStar_id_3113e9a120bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:48:56.246151+00:00
-- url     : https://prove2.me/submissions/0f85fcbc-7738-4dac-94d4-cd90c0f0e7a0

import Definitions.hex_15.hex_69.Def_Formalism_LocalRingCardinality_DataIdx
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
import Definitions.hex_33.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowC
import Definitions.hex_5b.hex_a4.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowD
import Theorems.hex_8b.hex_50.Thm_P2M_Formalism_BasicNotions_Examples__NZ_Qsp_top_f7036ba3d27e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7)
variable {D} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (S : RowSide D EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (he : S.eOp D.what₂.mu0 = LinearMap.id)
    (hiso : ∀ x y, inner ℂ (S.iota D.what₂.mu0 x) (S.iota D.what₂.mu0 y) = inner ℂ x y)
    (hs : Function.Surjective (S.iota D.what₂.mu0)) : S.iiStar = LinearMap.id := by
  have hi : Function.Injective (S.iota D.what₂.mu0) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have := hiso x x
    rw [LinearMap.mem_ker.mp hx, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  ext x
  refine ext_inner_right ℂ fun y => ?_
  obtain ⟨z, rfl⟩ := hs y
  have hz : z ∈ S.Qsp D.what₂.mu0 := by rw [Qsp_top S he hi]; trivial
  show inner ℂ (S.iota D.what₂.mu0 (LinearMap.adjoint (S.iotaQ D.what₂.mu0) x : S.Amb D.what₂.mu0))
    (S.iota D.what₂.mu0 z) = inner ℂ x (S.iota D.what₂.mu0 z)
  rw [hiso]
  have h1 : inner ℂ (LinearMap.adjoint (S.iotaQ D.what₂.mu0) x) (⟨z, hz⟩ : S.Qsp D.what₂.mu0) =
      inner ℂ x (S.iotaQ D.what₂.mu0 ⟨z, hz⟩) := LinearMap.adjoint_inner_left _ _ _
  exact h1
end Formalism.BasicNotions.Examples₂.NZ
