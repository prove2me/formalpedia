-- Prove2me | Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:42:52.581807+00:00
-- url     : https://prove2.me/theorems/ebaa5ae4-1ff0-407f-bfad-e4ba1ac0431a
-- title:
--   One Not Mem Fil One
-- statement:
--   Definitions and structural lemmas for One Not Mem Fil One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HodgeFontaineExactness/OneNotMemFilOne.lean

import Mathlib
import Definitions.hex_5c.hex_03.Def_Formalism_PeriodIntegrals_HodgeOfFon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.HodgeOfFon.W.Triv
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Module TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
variable {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
section Coord
variable [DecidableEq (Basis.ofVectorSpaceIndex Qp V)]
noncomputable abbrev coordE (V : Type) [AddCommGroup V] [Module Qp V]
    [DecidableEq (Basis.ofVectorSpaceIndex Qp V)] :
    V ⊗[Qp] BdR ≃ₗ[Qp] (Basis.ofVectorSpaceIndex Qp V →₀ BdR) :=
  equivFinsuppOfBasisLeft (N := BdR) (Basis.ofVectorSpace Qp V)
end Coord
end PI.HodgeOfFon.W.Triv
namespace PI.HodgeOfFon.W
end PI.HodgeOfFon.W


