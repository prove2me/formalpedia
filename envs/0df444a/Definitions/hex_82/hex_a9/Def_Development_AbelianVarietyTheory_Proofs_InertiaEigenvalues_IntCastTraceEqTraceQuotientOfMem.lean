-- Prove2me | Definitions.hex_82.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntCastTraceEqTraceQuotientOfMem
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T08:24:25.020689+00:00
-- url     : https://prove2.me/theorems/82a9f2cc-b85c-4f1b-a7ce-e2bd5c4714eb
-- title:
--   Int Cast Trace Eq Trace Quotient Of Mem
-- statement:
--   Definitions and structural lemmas for Int Cast Trace Eq Trace Quotient Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntCastTraceEqTraceQuotientOfMem.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory
theorem quotSpanNat_mk_eq_sum {S : Type} [CommRing S] {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ S)
    (n : ℕ) [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})] (s : S) :
    Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) s =
      ∑ i, ((b.repr s i : ℤ) : ZMod n) • Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) (b i) := by
  conv_lhs => rw [← b.sum_repr s]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, map_zsmul]
theorem quotSpanNat_linearIndependent {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ S) (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})] :
    LinearIndependent (ZMod n) (fun i => Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set c : ι → ℤ := fun i => ((g i).val : ℤ) with hc
  have hcg : ∀ i, ((c i : ℤ) : ZMod n) = g i := fun i => by simp [c]
  have h0 : Ideal.Quotient.mk (Ideal.span {((n : ℕ) : S)}) (∑ i, c i • b i) = 0 := by
    rw [quotSpanNat_mk_eq_sum b n, ← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [b.repr_sum_self c, hcg]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h0
  obtain ⟨a, ha⟩ := h0
  have hrep := congrArg (fun y => b.repr y i) ha
  simp only [b.repr_sum_self c] at hrep
  have : a * ((n : ℕ) : S) = ((n : ℤ)) • a := by
    rw [zsmul_eq_mul, mul_comm]; simp
  rw [this, map_zsmul] at hrep
  rw [← hcg i, ← hrep]
  simp
noncomputable def zmodRingHomOfCastEqZero {R : Type} [CommRing R] (n : ℕ) (h : (n : R) = 0) :
    ZMod n →+* R :=
  (Ideal.Quotient.lift (Ideal.span {(n : ℤ)}) (Int.castRingHom R) (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      simp [h])).comp (Int.quotientSpanNatEquivZMod n).symm.toRingHom
noncomputable def quotSpanNatBasis {S : Type} [CommRing S] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ S) (n : ℕ) [NeZero n] [Algebra (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)})] :
    Module.Basis ι (ZMod n) (S ⧸ Ideal.span {((n : ℕ) : S)}) :=
  Module.Basis.mk (quotSpanNat_linearIndependent b n) (by
    rintro y -
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [quotSpanNat_mk_eq_sum b n s]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
end GlobalTheory


