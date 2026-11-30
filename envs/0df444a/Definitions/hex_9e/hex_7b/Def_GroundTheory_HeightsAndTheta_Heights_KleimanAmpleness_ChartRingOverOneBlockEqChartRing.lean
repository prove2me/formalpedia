-- Prove2me | Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:42:57.984479+00:00
-- url     : https://prove2.me/theorems/9e7b7340-cc7d-5808-96ee-21082fe423c1
-- title:
--   Chart Ring Over One Block Eq Chart Ring
-- statement:
--   Definitions and structural lemmas for Chart Ring Over One Block Eq Chart Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_4e.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TranslateEq_pow_zero_sub_b7a88b6ce0bd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
section Frac
theorem coe_ne_zero_of_not_mem {A : Subalgebra S Ω} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : Ω) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact p.zero_mem
theorem one_not_mem_of_prime {A : Subalgebra S Ω} {p : Ideal A} (hp : p.IsPrime) : (1 : A) ∉ p :=
  fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
def fracSub (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] : Subalgebra S Ω where
  carrier := {u | ∃ a b : A, b ∉ p ∧ u = (a : Ω) / b}
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb) (coe_ne_zero_of_not_mem hb')]
  algebraMap_mem' r := ⟨algebraMap S A r, 1, one_not_mem_of_prime hp, by simp⟩
end Frac
section Dom
variable {N N' : ℕ}
variable (S) in

def LocGen (x : Fin (N + 1) → Ω) (x' : Fin (N' + 1) → Ω) : Prop :=
  ∀ c : Unit → Fin (N' + 1), x' (c ()) ≠ 0 →
    ∀ p : Ideal (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c), p.IsPrime →
      ∃ i, x i ≠ 0 ∧ ∀ a, x a / x i ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c) p
end Dom
section Join
variable {N N' m : ℕ}
def joinChart3 (i' : Fin (N' + 1)) (i : Fin (N + 1)) (j : Fin m) :
    ∀ k, Sum.elim (fun _ : Unit => Fin (N' + 1)) (graphIdx N m) k :=
  IndefiniteRowSideFullHecke.Kleiman2.joinChart (fun _ : Unit => i') (graphChart i j)
variable (S) in

abbrev joinRing (x' : Fin (N' + 1) → Ω) (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (i' : Fin (N' + 1))
    (i : Fin (N + 1)) (j : Fin m) : Subalgebra S Ω :=
  chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s)) (joinChart3 i' i j)
variable (S) in

def pairRing (x' : Fin (N' + 1) → Ω) (x : Fin (N + 1) → Ω) (i' : Fin (N' + 1)) (i : Fin (N + 1)) :
    Subalgebra S Ω :=
  Algebra.adjoin S (Set.range (fun a => x' a / x' i') ∪ Set.range (fun a => x a / x i))
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}
theorem mem_pullSys_pow_one (a : Fin (N + 1)) (I : Kleiman.Chart x') :
    x a ∈ ((Kleiman.pullSys (S := S) x x').pow 1).sub I := by
  change x a ∈ Submodule.span _ _
  refine Submodule.subset_span ⟨x a, Submodule.subset_span ⟨a, rfl⟩, 1, ?_, by rw [smul_eq_mul, mul_one]⟩
  exact (TranslateEq.pow_zero_sub _ I 1).mpr (one_mem _)
variable (x x') in

def ampleChartSub (i : Fin (N + 1)) (I : Kleiman.Chart x') : Subalgebra S Ω where
  carrier := Kleiman.ampleChart (Kleiman.pullSys (S := S) x x') 1 (x i) I
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have e : a * b * x i ^ (n + n') = a * x i ^ n * (b * x i ^ n') := by ring
    rw [e, Nat.mul_add]
    exact TranslateEq.mul_mem_pow _ I hn hn'
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have hh := mem_pullSys_pow_one (S := S) (x' := x') (x := x) i I
    have e : (a + b) * x i ^ (n + n') = a * x i ^ n * x i ^ n' + b * x i ^ n' * x i ^ n := by ring
    rw [e, Nat.mul_add]
    refine add_mem (TranslateEq.mul_mem_pow _ I hn (TranslateEq.pow_mem_pow _ I hh n')) ?_
    rw [Nat.add_comm (1 * n)]
    exact TranslateEq.mul_mem_pow _ I hn' (TranslateEq.pow_mem_pow _ I hh n)
  algebraMap_mem' r := ⟨0, by
    rw [pow_zero, mul_one, Nat.mul_zero, TranslateEq.pow_zero_sub]
    exact Subalgebra.algebraMap_mem _ r⟩
end Join
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


