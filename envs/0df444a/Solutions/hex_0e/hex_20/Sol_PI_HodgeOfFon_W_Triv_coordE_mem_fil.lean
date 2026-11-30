-- Prove2me | solution 1 for PI.HodgeOfFon.W.Triv.coordE_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:14:40.813605+00:00
-- url     : https://prove2.me/submissions/8284c0e3-8f7d-4852-bcd4-1d20c12923a0

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Theorems.hex_26.hex_3e.Thm_PI_HodgeOfFon_W_Triv_coordE_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HodgeOfFon PI.HodgeOfFon.W PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
variable [DecidableEq (Basis.ofVectorSpaceIndex Qp V)]
namespace PI.HodgeOfFon.W.Triv
theorem _root_.solution {a : ℤ} {x : V ⊗[Qp] BdR} (hx : x ∈ FilV PD (LL := LL) (V := V) a) (i) :
    coordE V x i ∈ PD.Fil a := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul v f =>
    rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, coordE_tmul]
    exact Submodule.smul_of_tower_mem _ _ f.2
  | add y z hy hz =>
    simp only [map_add, Finsupp.add_apply]
    exact add_mem hy hz
end PI.HodgeOfFon.W.Triv
