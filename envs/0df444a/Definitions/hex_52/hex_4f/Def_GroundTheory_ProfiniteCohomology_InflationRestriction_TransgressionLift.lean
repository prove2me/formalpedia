-- Prove2me | Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
-- name    : GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:45.443556+00:00
-- url     : https://prove2.me/theorems/524fe7b6-f88a-50e0-b1bf-c4e50d6c0c5d
-- title:
--   Transgression Lift
-- statement:
--   Definitions and structural lemmas for Transgression Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/InflationRestriction/TransgressionLift.lean

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_62.hex_1b.Thm_GroundTheory_ProfCoh_exists_iCycles_eq_of_d_eq_zero
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_8b.hex_8d.Thm_GroundTheory_ProfCoh_isLocallyConstant_of_comp_isQuotientMap
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
section Algebra
variable (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
def tgDiff (y : G → A) (g h : G) : A :=
  A.ρ g (y h) - y (g * h) + y g
def IsCocycleOne (x : N → A) : Prop :=
  ∀ a b : N, x (a * b) = x a + A.ρ a (x b)
structure IsTgLift (x : N → A) (y : G → A) : Prop where
  map_one : y 1 = 0
  mul_right : ∀ (g : G) (n : N), y (g * n) = y g + A.ρ g (x n)
  conj : ∀ (h : G) (n : N),
    A.ρ h (x (GroundTheory.GroupCoh.conjHom N h n)) - x n = A.ρ n (y h) - y h
variable {A N} {x : N → A} {y : G → A}
theorem IsTgLift.mul_left (hy : IsTgLift A N x y) (n : N) (g : G) :
    y (n * g) = A.ρ n (y g) + x n := by
  have e : (n : G) * g = g * (GroundTheory.GroupCoh.conjHom N g n : G) := by
    simp only [GroundTheory.GroupCoh.coe_conjHom_apply]; group
  rw [e, hy.mul_right, ← sub_add_cancel (A.ρ g _) (x n), hy.conj]
  abel
theorem IsTgLift.tgDiff_mul_right (hy : IsTgLift A N x y) (g h : G) (n : N) :
    tgDiff A y g (h * n) = tgDiff A y g h := by
  simp only [tgDiff]
  rw [hy.mul_right, ← mul_assoc, hy.mul_right, map_add, ← Module.End.mul_apply, ← map_mul]
  abel
theorem IsTgLift.tgDiff_mul_left (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y) (g : G) (n : N)
    (h : G) : tgDiff A y (g * n) h = tgDiff A y g h := by
  simp only [tgDiff]
  have e : g * n * h = g * h * (GroundTheory.GroupCoh.conjHom N h n : G) := by simp; group
  rw [e, hy.mul_right, hy.mul_right]
  have hc := hy.conj h n
  have : A.ρ (g * n) (y h) = A.ρ g (A.ρ n (y h)) := by rw [map_mul]; rfl
  rw [this, show A.ρ n (y h) = y h + (A.ρ h (x (GroundTheory.GroupCoh.conjHom N h n)) - x n) by
    rw [hc]; abel, map_add, map_sub, map_mul (A.ρ) g h, Module.End.mul_apply]
  abel
theorem IsTgLift.tgDiff_mem_invariants (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y)
    (g h : G) (n : N) : A.ρ n (tgDiff A y g h) = tgDiff A y g h := by
  have e1 : tgDiff A y (n * g) h = A.ρ n (tgDiff A y g h) := by
    simp only [tgDiff]
    rw [mul_assoc, hy.mul_left, hy.mul_left, map_mul, Module.End.mul_apply, map_add, map_sub]
    abel
  have e2 : (n : G) * g = g * (GroundTheory.GroupCoh.conjHom N g n : G) := by
    simp only [GroundTheory.GroupCoh.coe_conjHom_apply]; group
  rw [← e1, e2, hy.tgDiff_mul_left hx]
theorem IsTgLift.tgDiff_mul_mul (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y) (g h : G)
    (m n : N) : tgDiff A y (g * m) (h * n) = tgDiff A y g h := by
  rw [hy.tgDiff_mul_left hx, hy.tgDiff_mul_right]
end Algebra
section Cochains
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
omit [IsTopologicalGroup G] in

def liftCochain {y : G → A} (hy : IsLocallyConstant y) : locallyConstantCochains A 1 :=
  ⟨fun g => y (g 0), hy.comp_continuous (continuous_apply 0)⟩
theorem isLocallyConstant_tgDiff {y : G → A} (hy : IsLocallyConstant y) :
    IsLocallyConstant fun g : Fin 2 → G => tgDiff A y (g 0) (g 1) := by
  have h1 : IsLocallyConstant fun g : Fin 2 → G => A.ρ (g 0) (y (g 1)) :=
    isLocallyConstant_ρ_apply A (continuous_apply 0) (hy.comp_continuous (continuous_apply 1))
  have h2 : IsLocallyConstant fun g : Fin 2 → G => y (g 0 * g 1) :=
    hy.comp_continuous ((continuous_apply 0).mul (continuous_apply 1))
  have h3 : IsLocallyConstant fun g : Fin 2 → G => y (g 0) :=
    hy.comp_continuous (continuous_apply 0)
  exact (h1.sub h2).add h3
variable {A N} {x : N → A} {y : G → A}
omit [IsTopologicalGroup G] [IsDiscreteRep A] in
theorem IsTgLift.tgDiff_out (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y) (g h : G) :
    tgDiff A y (Quotient.out (g : G ⧸ N)) (Quotient.out (h : G ⧸ N)) = tgDiff A y g h := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul N g
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N h
  change tgDiff A y (g : G ⧸ N).out (h : G ⧸ N).out = _
  rw [hm, hn, hy.tgDiff_mul_mul hx]
omit [IsTopologicalGroup G] in

noncomputable def tgCochain (hx : IsCocycleOne A N x) (hy : IsTgLift A N x y)
    (hyc : IsLocallyConstant y) : locallyConstantCochains (A.quotientToInvariants N) 2 :=
  ⟨fun c => ⟨tgDiff A y (c 0).out (c 1).out, fun n => hy.tgDiff_mem_invariants hx _ _ n⟩, by
    let q : (Fin 2 → G) → (Fin 2 → G ⧸ N) := Pi.map fun _ => QuotientGroup.mk
    have hq : Topology.IsQuotientMap q :=
      (IsOpenQuotientMap.piMap fun _ => QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
    refine isLocallyConstant_of_comp_isQuotientMap hq ?_
    refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
    have : (Subtype.val ∘ ((fun c : Fin 2 → G ⧸ N => (⟨tgDiff A y (c 0).out (c 1).out,
        fun n => hy.tgDiff_mem_invariants hx _ _ n⟩ :
          Representation.invariants (A.ρ.comp N.subtype))) ∘ q)) =
        fun g : Fin 2 → G => tgDiff A y (g 0) (g 1) := by
      funext g
      exact hy.tgDiff_out hx (g 0) (g 1)
    rw [this]
    exact isLocallyConstant_tgDiff A hyc⟩
end Cochains
section CocycleOf
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {B : Rep.{u} k H}
  [IsDiscreteRep B]
noncomputable def cocycleOf (n : ℕ) (v : locallyConstantCochains B n)
    (hv : ((cochainsComplex B).d n (n + 1)).hom v = 0) : cocycles B n :=
  Classical.choose (exists_iCycles_eq_of_d_eq_zero (cochainsComplex B) n v hv)
end CocycleOf
end GroundTheory.ProfCoh


