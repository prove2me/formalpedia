-- Prove2me | Definitions.hex_9b.hex_2d.Def_GroundTheory_ArithmeticGeometry_SelmerPairing_Unramified
-- name    : GroundTheory_ArithmeticGeometry_SelmerPairing_Unramified
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:58.187692+00:00
-- url     : https://prove2.me/theorems/9b2df0b9-1915-5f1d-a3d7-14bbe28b4d51
-- title:
--   Unramified
-- statement:
--   Definitions and structural lemmas for Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SelmerPairing/Unramified.lean

import Mathlib
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_f2.hex_4c.Def_GroundTheory_LocalFields_WildInertia
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Arith.Selmer
open CategoryTheory CategoryTheory.Limits MonoidalCategory GroundTheory.ProfCoh
universe u
section Generic
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]
def kerRes (A : Rep.{u} k G) [IsDiscreteRep A] : AddSubgroup (cohomology A 1) :=
  (LinearMap.ker (cohomologyRes A N 1).hom).toAddSubgroup
variable {N}
variable (N)
def invariantsMap {A B : Rep.{u} k G} (f : A ⟶ B) :
    A.quotientToInvariants N ⟶ B.quotientToInvariants N :=
  (Rep.quotientToInvariantsFunctor k N).map f
variable [CompactSpace (G ⧸ N)]
def invariantsQuotientEquiv (A : Rep.{u} k G) :
    (A.quotientToInvariants N).ρ.invariants ≃ A.ρ.invariants where
  toFun x := ⟨((x : A.quotientToInvariants N) : A), fun g => by
    have := x.2 (QuotientGroup.mk g)
    exact congrArg Subtype.val this⟩
  invFun a := ⟨⟨(a : A), fun n => a.2 n⟩, fun q => by
    induction q using QuotientGroup.induction_on with
    | H g => exact Subtype.ext (a.2 g)⟩
  left_inv x := rfl
  right_inv a := rfl
end Generic
section Local
open GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable {K Ω}
def unramifiedClasses {k : Type u} [CommRing k] (M : Rep.{u} k Gal(Ω/K)) [IsDiscreteRep M] :
    AddSubgroup (cohomology M 1) :=
  kerRes (inertiaGroup K Ω) M
end Local
end GroundTheory.Arith.Selmer


