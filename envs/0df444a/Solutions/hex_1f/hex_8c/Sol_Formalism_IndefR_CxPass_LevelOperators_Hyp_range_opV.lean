-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.Hyp.range_opV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:29.884258+00:00
-- url     : https://prove2.me/submissions/3701f386-6998-452f-bf20-be9113922b66

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_d6.hex_33.Thm_Formalism_IndefR_CxPass_LevelOperators_j_opF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G] {F : Type} [AddCommGroup F] [Module K F]
  {σ : K →+* ℂ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {j : F →ₛₗ[σ] V} {r : Representation K G F} {ρ : G → V →ₗ[ℂ] V} {gE : Representation ℂ G E}
  {Θ : V →ₗ[ℂ] E}
open Formalism.IndefR.CxPass.LevelOperators.Hyp
variable (H : Hyp σ j r ρ gE Θ)
include H
namespace Formalism.IndefR.CxPass.LevelOperators.Hyp
theorem _root_.solution (e : MonoidAlgebra K G) :
    LinearMap.range (opV σ ρ e) = Submodule.span ℂ (j '' (LinearMap.range (opF r e) : Set F)) := by
  rw [LinearMap.range_eq_map, ← H.sp, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨opF r e x, LinearMap.mem_range_self _ x, j_opF H.jr e x⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨j x, ⟨x, rfl⟩, (j_opF H.jr e x).symm⟩
end Formalism.IndefR.CxPass.LevelOperators.Hyp
