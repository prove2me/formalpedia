-- Prove2me | Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:05.901684+00:00
-- url     : https://prove2.me/theorems/b6b2ddcc-f1bd-5f93-96f3-9be7231dc0cc
-- title:
--   Bicech Cohomology Kunneth Decomposition
-- statement:
--   Definitions and structural lemmas for Bicech Cohomology Kunneth Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BicechCohomologyKunnethDecomposition.lean

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Theorems.hex_a7.hex_e4.Thm_GlobalTheory_DI_delta_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
namespace UpperTheory.Cb.Kun
section Abstract
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
structure Gr (k V : Type) [Field k] [AddCommGroup V] [Module k V] where
  d : V →ₗ[k] V
  π : ℕ → V →ₗ[k] V
  σ : V →ₗ[k] V
  N : ℕ
  dd : ∀ a, d (d a) = 0
  idem : ∀ c a, π c (π c a) = π c a
  orth : ∀ c c' a, c ≠ c' → π c (π c' a) = 0
  sum : ∀ a, ∑ c ∈ Finset.range N, π c a = a
  zero : ∀ a, π 0 a = 0
  dπ : ∀ c a, d (π c a) = π (c + 1) (d a)
  σπ : ∀ c a, σ (π c a) = ((-1 : ℤ) ^ (c + 1)) • π c a
namespace Gr
variable (G : Gr k V)
end Gr
def Dt (G : Gr k V) (G' : Gr k W) : V ⊗[k] W →ₗ[k] V ⊗[k] W :=
  TensorProduct.map G.d LinearMap.id + TensorProduct.map G.σ G'.d
def Tn (G : Gr k V) (G' : Gr k W) (n : ℤ) : Submodule k (V ⊗[k] W) :=
  Submodule.span k {x | ∃ (a : V) (b : W) (p q : ℕ), G.π p a = a ∧ G'.π q b = b ∧ ((p + q : ℕ) : ℤ) = n ∧ x = a ⊗ₜ[k] b}
def Zn (G : Gr k V) (G' : Gr k W) (n : ℤ) : Submodule k (V ⊗[k] W) :=
  Submodule.span k {x | ∃ (a : V) (b : W) (p q : ℕ), G.π p a = a ∧ G'.π q b = b ∧ ((p + q : ℕ) : ℤ) = n ∧
    G.d a = 0 ∧ G'.d b = 0 ∧ x = a ⊗ₜ[k] b}
end Abstract
section Concrete
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
def coch (F : Finset ι → Submodule k E) : Submodule k (Finset ι → E) :=
  Submodule.pi Set.univ fun s => if s.Nonempty then F s else ⊥
theorem mem_coch {F : Finset ι → Submodule k E} {a : Finset ι → E} : a ∈ coch F ↔ a ∅ = 0 ∧ ∀ s, a s ∈ F s := by
  constructor
  · intro h
    have h' : ∀ s, a s ∈ (if s.Nonempty then F s else ⊥) := fun s => (Submodule.mem_pi.1 h) s (Set.mem_univ _)
    have h0 : a ∅ = 0 := by simpa using h' ∅
    refine ⟨h0, fun s => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [h0]
      exact zero_mem _
    · simpa [hs] using h' s
  · rintro ⟨h0, h⟩
    refine Submodule.mem_pi.2 fun s _ => ?_
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using h0
    · simpa [hs] using h s
variable (k ι E) in

def prL (c : ℕ) : (Finset ι → E) →ₗ[k] (Finset ι → E) :=
  LinearMap.pi fun s => if s.card = c then LinearMap.proj s else 0
variable (k ι E) in

def sgL : (Finset ι → E) →ₗ[k] (Finset ι → E) :=
  LinearMap.pi fun s => ((-1 : ℤ) ^ (s.card + 1)) • LinearMap.proj s
theorem prL_apply (c : ℕ) (a : Finset ι → E) (s : Finset ι) : prL k ι E c a s = if s.card = c then a s else 0 := by
  simp only [prL, LinearMap.pi_apply]
  split_ifs <;> simp
theorem sgL_apply (a : Finset ι → E) (s : Finset ι) : sgL k ι E a s = ((-1 : ℤ) ^ (s.card + 1)) • a s := by
  simp [sgL]
theorem deltaL_apply (a : Finset ι → E) (s : Finset ι) :
    deltaL k ι E a s = ∑ i ∈ s, GlobalTheory.cubeSign s i • a (s.erase i) := rfl
theorem delta_mem {F : Finset ι → Submodule k E} (hF : ∀ s t, s.Nonempty → s ⊆ t → F s ≤ F t)
    (a : Finset ι → E) (ha : a ∈ coch F) : deltaL k ι E a ∈ coch F := by
  obtain ⟨h0, h⟩ := mem_coch.1 ha
  refine mem_coch.2 ⟨by simp [deltaL_apply], fun s => ?_⟩
  rw [deltaL_apply]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  rcases (s.erase i).eq_empty_or_nonempty with h1 | h1
  · rw [h1, h0]
    exact zero_mem _
  · exact hF _ _ h1 (Finset.erase_subset _ _) (h _)
theorem prL_mem {F : Finset ι → Submodule k E} (c : ℕ) (a : Finset ι → E) (ha : a ∈ coch F) :
    prL k ι E c a ∈ coch F := by
  obtain ⟨h0, h⟩ := mem_coch.1 ha
  refine mem_coch.2 ⟨by simp [prL_apply, h0], fun s => ?_⟩
  rw [prL_apply]
  split_ifs
  · exact h s
  · exact zero_mem _
theorem sgL_mem {F : Finset ι → Submodule k E} (a : Finset ι → E) (ha : a ∈ coch F) :
    sgL k ι E a ∈ coch F := by
  obtain ⟨h0, h⟩ := mem_coch.1 ha
  refine mem_coch.2 ⟨by simp [sgL_apply, h0], fun s => ?_⟩
  rw [sgL_apply]
  exact zsmul_mem (h s) _
def grC [Fintype ι] (F : Finset ι → Submodule k E) (hF : ∀ s t, s.Nonempty → s ⊆ t → F s ≤ F t) : Gr k (coch F) where
  d := (deltaL k ι E).restrict (delta_mem hF)
  π c := (prL k ι E c).restrict (prL_mem c)
  σ := (sgL k ι E).restrict sgL_mem
  N := Fintype.card ι + 1
  dd a := Subtype.ext (GlobalTheory.DI.delta_delta a.1)
  idem c a := by
    refine Subtype.ext (funext fun s => ?_)
    simp only [LinearMap.restrict_coe_apply, prL_apply]
    split_ifs <;> rfl
  orth c c' a h := by
    refine Subtype.ext (funext fun s => ?_)
    simp only [LinearMap.restrict_coe_apply, prL_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · rfl
    · rfl
  sum a := by
    refine Subtype.ext (funext fun s => ?_)
    have hs : s.card < Fintype.card ι + 1 := Nat.lt_succ_of_le (Finset.card_le_univ s)
    simp [prL_apply, Finset.sum_apply, hs]
  zero a := by
    refine Subtype.ext (funext fun s => ?_)
    have h0 := (mem_coch.1 a.2).1
    simp only [LinearMap.restrict_coe_apply, prL_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    split_ifs with h
    · rw [Finset.card_eq_zero.1 h]
      exact h0
    · rfl
  dπ c a := by
    refine Subtype.ext (funext fun s => ?_)
    simp only [LinearMap.restrict_coe_apply, prL_apply, deltaL_apply]
    split_ifs with h
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [if_pos]
      rw [Finset.card_erase_of_mem hi]
      omega
    · refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg, smul_zero]
      rw [Finset.card_erase_of_mem hi]
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
  σπ c a := by
    refine Subtype.ext (funext fun s => ?_)
    simp only [LinearMap.restrict_coe_apply, prL_apply, sgL_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
    split_ifs with h
    · rw [h]
    · simp
def phi (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E) (B : Finset κ → Submodule k E') :
    coch A ⊗[k] coch B →ₗ[k] (Finset ι × Finset κ → E'') :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b => boxC μ a.1 b.1)
    (fun a a' b => by funext x; simp [boxC]) (fun c a b => by funext x; simp [boxC])
    (fun a b b' => by funext x; simp [boxC]) (fun c a b => by funext x; simp [boxC]))
def rL (F : Finset ι → Submodule k E) (I : Finset ι) : coch F →ₗ[k] F I :=
  LinearMap.codRestrict (F I) (LinearMap.proj I ∘ₗ (coch F).subtype) fun a => (mem_coch.1 a.2).2 I
theorem single_mem_coch (F : Finset ι → Submodule k E) {I : Finset ι} (h : I.Nonempty) (x : F I) :
    (LinearMap.single k (fun _ : Finset ι => E) I ∘ₗ (F I).subtype) x ∈ coch F := by
  refine mem_coch.2 ⟨?_, fun s => ?_⟩
  · have : (∅ : Finset ι) ≠ I := fun h' => by simp [← h'] at h
    simp [Pi.single_apply, this]
  · simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.coe_single, Pi.single_apply]
    split_ifs with h'
    · subst h'
      exact x.2
    · exact zero_mem _
open Classical in

def iL (F : Finset ι → Submodule k E) (I : Finset ι) : F I →ₗ[k] coch F :=
  if h : I.Nonempty then LinearMap.codRestrict (coch F) _ (single_mem_coch F h) else 0
def boxes (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E) (B : Finset κ → Submodule k E') (n : ℤ) :
    Set (Finset ι × Finset κ → E'') :=
  {x | ∃ (p : ℤ) (a : Finset ι → E) (b : Finset κ → E'), a ∈ (cech A).Z p ∧ b ∈ (cech B).Z (n - p) ∧ x = boxC μ a b}
end Concrete
end UpperTheory.Cb.Kun


