-- Prove2me | Definitions.hex_f7.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:12.669127+00:00
-- url     : https://prove2.me/theorems/f754d606-56f1-597b-abb3-0d281d0d6515
-- title:
--   Alg Defs
-- statement:
--   Definitions and structural lemmas for Alg Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/AlgDefs.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.Fr
section Lau
variable {C K : Type} [CommRing C] [CommRing K] [Algebra C K] (P : ℤ → Submodule C K) [SetLike.GradedMonoid P]
theorem coeff_mul_mem {p q : AddMonoidAlgebra K ℤ} (j : ℤ) (M : Submodule C K)
    (h : ∀ a b, a + b = j → p.coeff a * q.coeff b ∈ M) : (p * q).coeff j ∈ M := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  dsimp only
  split_ifs with e
  · exact h a b e
  · exact zero_mem _
def lauSub : Subalgebra C (AddMonoidAlgebra K ℤ) where
  carrier := {p | ∀ j, p.coeff j ∈ P j}
  mul_mem' {p q} hp hq j := coeff_mul_mem j _ fun a b e => e ▸ SetLike.mul_mem_graded (hp a) (hq b)
  add_mem' {p q} hp hq j := add_mem (hp j) (hq j)
  algebraMap_mem' c j := by
    classical
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (SetLike.one_mem_graded P)
    · exact zero_mem _
variable [IsLocalRing C]
structure HasVertex : Prop where
  zero : ∀ x ∈ P 0, ∃ c : C, algebraMap C K c = x
  cross : ∀ j, j ≠ 0 → ∀ x ∈ P j, ∀ y ∈ P (-j), ∃ c ∈ maximalIdeal C, algebraMap C K c = x * y
variable {P} in

def vertex (h : HasVertex P) : Ideal (lauSub P) where
  carrier := {p | ∃ c ∈ maximalIdeal C, algebraMap C K c = p.1.coeff 0}
  add_mem' := by
    rintro p q ⟨c, h1, h2⟩ ⟨d, h3, h4⟩
    exact ⟨c + d, add_mem h1 h3, by rw [map_add, h2, h4]; rfl⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro q p ⟨c, h1, h2⟩
    refine Submodule.mem_map.1 (coeff_mul_mem (p := q.1) (q := p.1) 0
      (Submodule.map (Algebra.linearMap C K) (maximalIdeal C)) fun a b e => Submodule.mem_map.2 ?_)
    by_cases h0 : a = 0
    · subst h0
      rw [zero_add] at e
      subst e
      obtain ⟨d, hd⟩ := h.zero _ (q.2 0)
      exact ⟨d * c, Ideal.mul_mem_left _ _ h1, by rw [← hd, ← h2, ← map_mul]; rfl⟩
    · obtain rfl : b = -a := by omega
      exact h.cross a h0 _ (q.2 a) _ (p.2 _)
end Lau
section Part
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] {F : Frame l k} {n : ℕ} (C : Type) [CommRing C] {K : Type}
  [CommRing K] [Algebra C K] (ρ : NRep F n K)
def NRep.part (j : ℤ) : Submodule C K := Submodule.span C (ρ.mon j)
instance : SetLike.GradedMonoid (ρ.part C) where
  one_mem := Submodule.subset_span ⟨[], by simp, by simp⟩
  mul_mem i j x y hx hy := by
    have := Submodule.mul_mem_mul hx hy
    rw [NRep.part, NRep.part, Submodule.span_mul_span] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨L, h1, rfl⟩, _, ⟨M, h2, rfl⟩, rfl⟩
    exact ⟨L ++ M, by simp only [List.map_append, List.sum_append, h1, h2], by simp⟩
end Part
variable {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O] [IsLocalRing O] {F : Frame l (ResidueField O)} {n : ℕ}
structure IsVertexRing (C : Type) [CommRing C] [IsLocalRing C] {D : Type} [CommRing D] [Algebra C D] (𝔪 : Ideal D) :
    Prop where
  noeth : IsNoetherianRing D
  inj : Function.Injective (algebraMap C D)
  sep : ⨅ N : ℕ, 𝔪 ^ N = ⊥
  comap : 𝔪.comap (algebraMap C D) = maximalIdeal C
  surj : ∀ d : D, ∃ c : C, d - algebraMap C D c ∈ 𝔪
structure IsModel (C : Type) [CommRing C] [Algebra O C] [IsCO O C] {D : Type} [CommRing D] [Algebra C D]
    (𝔪 : Ideal D) (ρ : NRep F n D) : Prop where
  cont : ρ.Cont 𝔪
  off : ∀ g i j, i ≠ j → ρ.r g i j ∈ 𝔪
  dg : ∀ g i, ∃ c : C, algebraMap C D c = ρ.r g i i ∧
    res O C c = ((F.Ψ g ^ w n i : (ResidueField O)ˣ) : ResidueField O)
  psi : ∀ v i g, ∃ c : C, algebraMap C D c = ρ.ψ v i g ∧
    res O C c = ((F.Ψ (F.loc v g) ^ w n i : (ResidueField O)ˣ) : ResidueField O)
  mon : ∀ x ∈ ρ.mon 0, ∃ c : C, algebraMap C D c = x
end UpperTheory.V.Fr


