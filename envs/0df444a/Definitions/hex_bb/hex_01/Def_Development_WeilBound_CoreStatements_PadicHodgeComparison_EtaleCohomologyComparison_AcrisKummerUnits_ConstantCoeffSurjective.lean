-- Prove2me | Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:23:26.598891+00:00
-- url     : https://prove2.me/theorems/bb01cf9f-41f3-572d-8a30-b7a194382f5b
-- title:
--   Constant Coeff Surjective
-- statement:
--   Definitions and structural lemmas for Constant Coeff Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ConstantCoeffSurjective.lean

import Mathlib
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_2d.hex_3c.Thm_GroundTheory_PAdicHodge_IsAdicSum_neg
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
theorem charP [Nontrivial A.A] : CharP A.A l := (CharP.charP_iff_prime_eq_zero Fact.out).2 A.natCast_l
theorem subsingleton_W_of_subsingleton_A [Subsingleton A.A] : Subsingleton A.W := ⟨fun _ _ => WittVector.ext fun _ => Subsingleton.elim _ _⟩
theorem mem_span_l_iff (x : A.W) : x ∈ Ideal.span {(l : A.W)} ↔ x.coeff 0 = 0 := by
  rcases subsingleton_or_nontrivial A.A with h | h
  · have := A.subsingleton_W_of_subsingleton_A
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  · have := A.charP
    exact WittVector.mem_span_p_iff_coeff_zero_eq_zero x
instance completeW : IsAdicComplete (Ideal.span {(l : A.W)}) A.W := by
  rcases subsingleton_or_nontrivial A.A with h' | h'
  · have := A.subsingleton_W_of_subsingleton_A
    infer_instance
  · have := A.charP
    infer_instance
theorem constantCoeff_surjective : Function.Surjective (WittVector.constantCoeff : A.W →+* A.A) :=
  fun a => ⟨WittVector.teichmuller l a, WittVector.teichmuller_coeff_zero l a⟩
def aTo1 : A.A →+* A.Acr 1 :=
  (WittVector.constantCoeff : A.W →+* A.A).liftOfSurjective A.constantCoeff_surjective ⟨A.toAcr 1, fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ((A.mem_span_l_iff x).2 hx)
    have := A.pow_l_acr 1
    rw [pow_one] at this
    rw [RingHom.mem_ker, map_mul, map_natCast, this, mul_zero]⟩
def aToU1 : A.A →+* A.Un 1 :=
  (WittVector.constantCoeff : A.W →+* A.A).liftOfSurjective A.constantCoeff_surjective
    ⟨(Ideal.Quotient.mk _).comp A.th, fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ((A.mem_span_l_iff x).2 hx)
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_natCast, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
def PFil0 : Ideal A.Acr0 := Ideal.span {(l : A.Acr0)} ⊔ A.Fil0 1
def expand (c : ℕ →₀ A.A) : A.Acr 1 := c.sum fun k a => A.aTo1 a * A.dxi 1 (l * k)
def idemSum (n : ℕ) (e : ZMod (l ^ n) → A.A) : A.Wn n :=
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  ∑ c : ZMod (l ^ n), (c.val : A.Wn n) * Ideal.Quotient.mk _ (WittVector.teichmuller l (e c))
def contR (Γ : Type) [TopologicalSpace Γ] : Subring (Γ → A.A) where
  carrier := {f | ∀ k : ℕ, IsLocallyConstant fun γ => Ideal.Quotient.mk (Ideal.span {A.pi ^ k}) (f γ)}
  mul_mem' hf hg k := by simp only [Pi.mul_apply, map_mul]; exact (hf k).mul (hg k)
  one_mem' k := IsLocallyConstant.const (Ideal.Quotient.mk (Ideal.span {A.pi ^ k}) 1)
  add_mem' hf hg k := by simp only [Pi.add_apply, map_add]; exact (hf k).add (hg k)
  zero_mem' k := IsLocallyConstant.const (Ideal.Quotient.mk (Ideal.span {A.pi ^ k}) 0)
  neg_mem' hf k := by simp only [Pi.neg_apply, map_neg]; exact (hf k).neg
def contC (Γ : Type) [TopologicalSpace Γ] : A.A →+* A.contR Γ :=
  (Pi.constRingHom Γ A.A).codRestrict _ fun a k => IsLocallyConstant.const (Ideal.Quotient.mk (Ideal.span {A.pi ^ k}) a)
end CrystallineSemistableComparison.PAlg


