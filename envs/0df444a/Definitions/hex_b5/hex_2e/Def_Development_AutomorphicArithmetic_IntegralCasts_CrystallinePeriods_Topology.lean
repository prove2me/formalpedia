-- Prove2me | Definitions.hex_b5.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Topology
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:59:18.221993+00:00
-- url     : https://prove2.me/theorems/b52e286e-719f-5e40-bfe8-d8b6e8a88d60
-- title:
--   Topology
-- statement:
--   Definitions and structural lemmas for Topology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Topology.lean

import Mathlib
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap


set_option autoImplicit false
noncomputable section
open Ideal
namespace Reformulated.AutPerF
universe u v
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
@[reducible] def Ainf.weakTopology : TopologicalSpace (Ainf p R) :=
  (span {(p : Ainf p R)} ⊔ RingHom.ker (Ainf.theta p R)).adicTopology
instance Acris.topologicalSpace : TopologicalSpace (Acris p R) :=
  (span {(p : Acris p R)}).adicTopology
instance Acris.nonarchimedeanRing : NonarchimedeanRing (Acris p R) :=
  (span {(p : Acris p R)}).nonarchimedean
namespace BdRPlus
def nhd (nk : ℕ × ℕ) : AddSubgroup (BdRPlus p R) where
  carrier := {x | ∃ a : Ainf p R, eval p R nk.1 x = eval p R nk.1 (algebraMap _ _ (p ^ nk.2 * a))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, mul_add, map_add, map_add]⟩
  neg_mem' := by
    rintro x ⟨a, ha⟩
    exact ⟨-a, by rw [map_neg, ha, mul_neg, map_neg, map_neg]⟩
variable {p R}
theorem eval_eq_of_le {m n : ℕ} (h : m ≤ n) {x y : BdRPlus p R}
    (e : eval p R n x = eval p R n y) : eval p R m x = eval p R m y := by
  have h1 := factorPow_evalₐ (AinfInv.kerTheta p R) h x
  have h2 := factorPow_evalₐ (AinfInv.kerTheta p R) h y
  exact h1.symm.trans ((congrArg _ e).trans h2)
theorem nhd_anti {i j : ℕ × ℕ} (h : i ≤ j) : nhd p R j ≤ nhd p R i := by
  rintro x ⟨a, ha⟩
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h.2
  refine ⟨p ^ c * a, ?_⟩
  rw [eval_eq_of_le h.1 ha, hc, pow_add, mul_assoc]
variable (p R)
theorem ringSubgroupsBasis : RingSubgroupsBasis (nhd p R) :=
  RingSubgroupsBasis.of_comm _
    (fun i j => ⟨i ⊔ j, le_inf (nhd_anti le_sup_left) (nhd_anti le_sup_right)⟩)
    (fun i => ⟨i, by
      rintro _ ⟨x, ⟨a, ha⟩, y, ⟨b, hb⟩, rfl⟩
      refine ⟨a * (p ^ i.2 * b), ?_⟩
      change eval p R i.1 (x * y) = _
      rw [map_mul, ha, hb, ← map_mul, ← map_mul, mul_assoc]⟩)
    (fun x i => by
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (eval p R i.1 x)
      obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj (p : Ainf p R) z
      refine ⟨(i.1, i.2 + m), ?_⟩
      rintro y ⟨a, ha⟩
      refine ⟨c * a, ?_⟩
      change eval p R i.1 (x * y) = _
      rw [map_mul, ha, ← hz, ← eval_algebraMap, ← map_mul,
        IsScalarTower.algebraMap_apply (Ainf p R) (AinfInv p R) (BdRPlus p R),
        IsScalarTower.algebraMap_apply (Ainf p R) (AinfInv p R) (BdRPlus p R), ← map_mul]
      congr 2
      simp only [map_mul, map_pow, pow_add, ← hc]
      ring)
instance topologicalSpace : TopologicalSpace (BdRPlus p R) := (ringSubgroupsBasis p R).topology
instance nonarchimedeanRing : NonarchimedeanRing (BdRPlus p R) :=
  (ringSubgroupsBasis p R).nonarchimedean
theorem hasBasis_nhds_zero :
    (nhds (0 : BdRPlus p R)).HasBasis (fun _ => True) fun i => (nhd p R i : Set (BdRPlus p R)) :=
  (ringSubgroupsBasis p R).hasBasis_nhds_zero
variable {p R} {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
theorem map_mem_nhd (f : R →+* S) {i : ℕ × ℕ} {x : BdRPlus p R} (hx : x ∈ nhd p R i) :
    map p f x ∈ nhd p S i := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨Ainf.map p f a, ?_⟩
  rw [eval_map, ha, ← eval_map, map_algebraMap_ainf, map_mul, map_pow, map_natCast]
theorem continuous_map (f : R →+* S) : Continuous (map p f) :=
  continuous_of_continuousAt_zero (map p f) (by
    rw [ContinuousAt, map_zero, (hasBasis_nhds_zero p R).tendsto_iff (hasBasis_nhds_zero p S)]
    exact fun i _ => ⟨i, trivial, fun x hx => map_mem_nhd f hx⟩)
instance {G : Type*} [Group G] [MulSemiringAction G R] : ContinuousConstSMul G (BdRPlus p R) :=
  ⟨fun _ => continuous_map _⟩
end BdRPlus
variable {p R}
theorem Acris.continuous_ringHom {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : S)}) S] (f : Acris p R →+* Acris p S) : Continuous f :=
  continuous_of_continuousAt_zero f (by
    rw [ContinuousAt, map_zero, (Ideal.hasBasis_nhds_zero_adic (span {(p : Acris p R)})).tendsto_iff
      (Ideal.hasBasis_nhds_zero_adic (span {(p : Acris p S)}))]
    exact fun i _ => ⟨i, trivial, fun x hx => pow_le_comap_pow (span_natCast_le_comap p f) i hx⟩)
instance {G : Type*} [Group G] [MulSemiringAction G R] : ContinuousConstSMul G (Acris p R) :=
  ⟨fun g => Acris.continuous_ringHom (Acris.map p (MulSemiringAction.toRingHom G R g))⟩
namespace Bst
variable (p R) in

def plus : Subring (Bst p R) :=
  Subring.closure (Set.range (fun x : BcrisPlus p R =>
    algebraMap (Bcris p R) (Bst p R) (algebraMap _ _ x)) ∪ Set.range logFlat)
end Bst
end Reformulated.AutPerF


