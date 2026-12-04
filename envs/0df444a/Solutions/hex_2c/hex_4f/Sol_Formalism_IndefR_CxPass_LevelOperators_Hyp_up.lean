-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.Hyp.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T12:36:52.628073+00:00
-- url     : https://prove2.me/submissions/aaa9fa55-4f47-4d99-8415-13ae756a2e29

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_aa.hex_c0.Thm_Formalism_IndefR_CxPass_LevelOperators_opV_lvlIdem
import Theorems.hex_af.hex_06.Thm_Formalism_IndefR_CxPass_LevelOperators_opV_mul
import Theorems.hex_0f.hex_80.Thm_Formalism_IndefR_CxPass_LevelOperators_opV_adj
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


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
theorem _root_.solution [CharZero K] (Xc : Finset (G → K)) (P : Subgroup G) (ψ : P →* Kˣ) (v : E)
    (hi : opV σ (fun g => gE g) (idemOf Xc) v = v) (hl : ∀ h : P, gE (h : G) v = σ ((ψ h : Kˣ) : K) • v) :
    LinearMap.adjoint Θ v ∈ LinearMap.range (opV σ ρ (idemOf Xc * lvlIdem P ψ)) := by
  have hl' := opV_lvlIdem σ (fun g => gE g) P ψ v hl
  refine LinearMap.mem_range.mpr ⟨LinearMap.adjoint Θ v, ?_⟩
  rw [opV_mul H.sp H.jr, LinearMap.comp_apply, opV_adj H.sp H.jr H.iso H.eq H.u, hl',
    opV_adj H.sp H.jr H.iso H.eq H.u, hi]
end Formalism.IndefR.CxPass.LevelOperators.Hyp
