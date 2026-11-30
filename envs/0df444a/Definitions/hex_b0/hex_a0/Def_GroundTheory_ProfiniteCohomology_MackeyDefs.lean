-- Prove2me | Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
-- name    : GroundTheory_ProfiniteCohomology_MackeyDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:43.167722+00:00
-- url     : https://prove2.me/theorems/b0a0c63a-12ee-5e71-8269-c82ff4b9038a
-- title:
--   Mackey Defs
-- statement:
--   Definitions and structural lemmas for Mackey Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyDefs.lean

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
abbrev MackeyDoubleCoset : Type u :=
  DoubleCoset.Quotient (U : Set G) (ι.range : Set G)
def mackeySubgroup (x : G) : Subgroup H :=
  U.comap ((MulAut.conj x).toMonoidHom.comp ι)
def mackeyConj (x : G) : mackeySubgroup U ι x →* U :=
  ((MulAut.conj x).toMonoidHom.comp ι).subgroupComap U
@[simp]
theorem mackeyConj_apply_coe (x : G) (h : mackeySubgroup U ι x) :
    ((mackeyConj U ι x h : U) : G) = x * ι h * x⁻¹ :=
  rfl
variable (N : Rep.{u} k U)
abbrev mackeyRep (x : G) : Rep.{u} k (mackeySubgroup U ι x) :=
  Rep.res (mackeyConj U ι x) N
noncomputable abbrev mackeySummand (x : G) : Rep.{u} k H :=
  Rep.coind (mackeySubgroup U ι x).subtype (mackeyRep U ι N x)
theorem mackeyProj_mem (x : G) (f : Rep.coind U.subtype N) :
    (fun h : H => f.1 (x * ι h)) ∈
      Representation.coindV (mackeySubgroup U ι x).subtype (mackeyRep U ι N x).ρ := by
  intro h' h
  have e : x * ι ((mackeySubgroup U ι x).subtype h' * h) =
      U.subtype (mackeyConj U ι x h') * (x * ι h) := by
    simp [mul_assoc]
  change f.1 (x * ι ((mackeySubgroup U ι x).subtype h' * h)) = N.ρ (mackeyConj U ι x h') _
  rw [e, f.2]
noncomputable def mackeyProj (x : G) :
    Rep.res ι (Rep.coind U.subtype N) ⟶ mackeySummand U ι N x :=
  Rep.ofHom ⟨{
      toFun := fun f => ⟨fun h => f.1 (x * ι h), mackeyProj_mem U ι N x f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl },
    fun h₀ => by
      ext f h
      change f.1 (x * ι h * ι h₀) = f.1 (x * ι (h * h₀))
      rw [map_mul, mul_assoc]⟩
section Topology
variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  (V : OpenSubgroup G) {ι} (hι : Continuous ι)
include hι in

theorem isOpen_mackeySubgroup (x : G) : IsOpen (mackeySubgroup (V : Subgroup G) ι x : Set H) :=
  V.isOpen.preimage ((continuous_const.mul hι).mul continuous_const)
def mackeyOpenSubgroup (x : G) : OpenSubgroup H :=
  ⟨mackeySubgroup (V : Subgroup G) ι x, isOpen_mackeySubgroup V hι x⟩
end Topology
end GroundTheory.ProfCoh


