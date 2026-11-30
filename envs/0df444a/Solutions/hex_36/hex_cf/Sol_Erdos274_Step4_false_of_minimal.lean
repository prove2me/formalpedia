-- Prove2me | solution 1 for Erdos274.Step4.false_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:21:10.297081+00:00
-- url     : https://prove2.me/submissions/6d6a3594-61f5-4335-a2b4-d3d45b3876a5

module
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
public import Definitions.hex_f6.hex_19.Def_Erdos274_KnownCases_Solvable_Step4Structure
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Definitions.hex_25.hex_fb.Def_Erdos274_KnownCases_Solvable_SmallPrimes
public import Definitions.hex_a1.hex_46.Def_Erdos274_KnownCases_Solvable_Minimality
public import Definitions.hex_ab.hex_73.Def_Erdos274_KnownCases_Solvable_Step4
public import Theorems.hex_1a.hex_1b.Thm_Erdos274_SevenCB_cb_loc
public import Theorems.hex_dc.hex_76.Thm_Erdos274_SevenCB_false_of_structure
public import Theorems.hex_7e.hex_c8.Thm_Erdos274_SevenJoin_false_of_covering
public import Theorems.hex_37.hex_fb.Thm_Erdos274_Step4Closure_false_of_covering
public import Theorems.hex_87.hex_67.Thm_Erdos274_Step4Criterion_eq_seven_of_not_step4Crit
public import Theorems.hex_e6.hex_ed.Thm_Erdos274_Step4Structure_exists_structure
public import Theorems.hex_49.hex_3f.Thm_Erdos274_Step4_false_of_small_primes
public import Theorems.hex_ef.hex_a3.Thm_Erdos274_Step4_index_ne_two
public import Theorems.hex_fa.hex_7f.Thm_Erdos274_exactCovering_nontrivial_of_one_lt_card
public import Theorems.hex_bf.hex_8f.Thm_Erdos274_false_of_nontrivial_normal_subgroup_in_all_parts


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4
open QuotientShadow SevenJoin ExpWeight ApexCharging DivisorWeight SevenClosure PrimeOrder
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] {κ : Type v} [Fintype κ]
namespace Erdos274.Step4
theorem _root_.solution [Finite G] [Group.IsSolvable G] (C : Group.ExactCovering G κ)
    (hκ : 1 < Fintype.card κ) (hinj : Function.Injective fun i ↦ (C.parts i).index)
    (hmin : AllFiniteSolvableGroupsBelowSatisfyHerzogSchonheim.{u, v} (Nat.card G)) :
    False := by
  classical
  have := Fintype.ofFinite G
  have hnt : Nontrivial G := exactCovering_nontrivial_of_one_lt_card C hκ
  set n := Nat.card G with hndef
  have hn1 : 1 < n := Finite.one_lt_card
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
  -- `p`, the largest prime of `|G|`
  set p := n.primeFactors.max' hne with hpdef
  have hpmem : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hpG : p ∣ n := Nat.dvd_of_mem_primeFactors hpmem
  have hmax : ∀ q, q.Prime → q ∣ n → q ≤ p := fun q hq hqn ↦
    Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hq, hqn, Nat.card_pos.ne'⟩)
  by_cases hp3 : p ≤ 3
  · exact false_of_small_primes C hκ hinj (index_ne_two C hinj hmin)
      fun q hq hqn ↦ (hmax q hq hqn).trans hp3
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hFn, hFbot, hres⟩ := Step4Structure.exists_structure (p := p) hpG
  have hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F) := hinj.injOn
  -- some part is non-universal, or the covering descends to `G/F`
  have hneU : (nonUniv C F).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall : ∀ j, F ≤ C.parts j := fun j ↦ by
      by_contra h
      have hj : j ∈ nonUniv C F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hempty] at hj
      exact Finset.notMem_empty _ hj
    exact false_of_nontrivial_normal_subgroup_in_all_parts
      C hκ hinj hmin F hFbot hall
  have h5 : 5 ≤ p := by
    have h4 : p ≠ 4 := by rintro h; rw [h] at hp; norm_num at hp
    omega
  by_cases hc : Step4Criterion.step4Crit p
  · refine Step4Closure.false_of_covering C F hpG hmax hdist hneU (fun j hj ↦ ?_) hc
    by_cases hpj : p ∣ loc C F j
    · exact Or.inl hpj
    right
    obtain ⟨q, hq, hqp, hqG, hdvd⟩ :=
      SevenCB.cb_loc C F hres (Finset.mem_filter.mp hj).2 hpj
    exact ⟨q, hq, lt_of_le_of_ne (hmax q hq hqG) hqp, hdvd⟩
  · -- the criterion fails only at `7`
    have hp7 : p = 7 := Step4Criterion.eq_seven_of_not_step4Crit hp h5 hc
    clear_value p
    subst hp7
    exact SevenCB.false_of_structure C F hres hmax hdist hneU
end Erdos274.Step4
