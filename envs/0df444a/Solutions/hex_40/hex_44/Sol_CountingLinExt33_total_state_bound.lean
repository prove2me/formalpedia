-- Prove2me | solution 1 for CountingLinExt33.total_state_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:36:05.830235+00:00
-- url     : https://prove2.me/submissions/dfbeaa1f-a98e-4159-8bad-402db5a4b898

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

section
namespace OkaMultiplicityDependency


open CountingLinExt33.Main
open CountingLinExt33

private theorem rank_order {α : Type} [PartialOrder α] [Fintype α] {k : ℕ}
    (hk : Fintype.card α = k) : ∃ rank : α ≃ Fin k,
    ∀ x y, x ≤ y → rank x ≤ rank y := by
  classical
  let : Fintype (LinearExtension α) := inferInstanceAs (Fintype α)
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension α) hk).symm
  let idEquiv : α ≃ LinearExtension α := Equiv.refl α
  let f := @toLinearExtension α ‹PartialOrder α›
  exact ⟨idEquiv.trans e.toEquiv, fun x y hxy => e.monotone (f.monotone' hxy)⟩

private theorem rank_relation {n : ℕ} (r : Fin n → Fin n → Prop)
    (h : ∀ x, ¬ Relation.TransGen r x x) :
    ∃ rank : Fin n ≃ Fin n, ∀ x y, r x y → rank x < rank y := by
  let Q := reachOrder r h
  obtain ⟨rank, hrank⟩ := @rank_order (Fin n) Q _ n (by simp)
  refine ⟨rank, fun x y hxy => Nat.lt_of_le_of_ne (hrank x y ?_) ?_⟩
  · exact Or.inr (Relation.TransGen.single hxy)
  · intro he
    exact h x (Relation.TransGen.single (rank.injective (Fin.ext he) ▸ hxy))

private theorem sum_weights {n : ℕ} (B : Finset (Fin n)) (g : Fin n → Option (Fin n))
    (weight : Option (Fin n) → ℕ) :
    (∑ v ∈ B, weight (g v)) = ∑ y : Option (Fin n), patternMult B g y * weight y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (s := B) (t := Finset.univ)
    (g := g) (fun _ _ => Finset.mem_univ _) weight]
  simp [patternMult, Finset.sum_const]

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (_hB : Antichain P B) (g g' : Fin n → Option (Fin n))
    (hg : Compatible P B g) (hg' : Compatible P B g')
    (hM : ∀ y ∈ upperCore P B, patternMult B g (some y) = patternMult B g' (some y)) :
    g = g' := by
  classical
  obtain ⟨rank, hrank⟩ := rank_relation (augmented P B g) hg.2
  let weight (x : Option (Fin n)) : ℕ := x.elim 0 (fun y => (rank y).val)
  have hcount (f : Fin n → Option (Fin n)) (hf : Compatible P B f)
      (y : Fin n) (hy : y ∉ upperCore P B) : patternMult B f (some y) = 0 := by
    unfold patternMult
    apply Finset.card_eq_zero.2
    apply Finset.eq_empty_iff_forall_notMem.2
    intro v hv
    obtain ⟨hvB, hfv⟩ := Finset.mem_filter.1 hv
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨z, hz, hfz⟩ := (hf.1 v).1 ⟨hvB, hs⟩
      have he : z = y := Option.some.inj (hfz.symm.trans hfv)
      exact hy (Finset.mem_biUnion.2 ⟨v, hvB, he ▸ hz⟩)
    · rw [(hf.1 v).2 (Or.inr hs)] at hfv
      cases hfv
  have hsum : (∑ v ∈ B, weight (g v)) = ∑ v ∈ B, weight (g' v) := by
    rw [sum_weights, sum_weights]
    apply Finset.sum_congr rfl
    intro y _
    cases y with
    | none => simp [weight]
    | some y =>
      by_cases hy : y ∈ upperCore P B
      · rw [hM y hy]
      · rw [hcount g hg y hy, hcount g' hg' y hy]
  have coordinate (v : Fin n) (hv : v ∈ B) :
      weight (g v) ≤ weight (g' v) ∧
      (weight (g v) = weight (g' v) → g v = g' v) := by
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨y, _, hy⟩ := (hg.1 v).1 ⟨hv, hs⟩
      obtain ⟨z, hz, hgz⟩ := (hg'.1 v).1 ⟨hv, hs⟩
      rw [hy, hgz]
      by_cases he : y = z
      · simp [he]
      · have hlt : (rank y).val < (rank z).val := hrank y z (Or.inr ⟨v, hv, hy, hz, he⟩)
        exact ⟨hlt.le, fun h => (Nat.ne_of_lt hlt h).elim⟩
    · rw [(hg.1 v).2 (Or.inr hs), (hg'.1 v).2 (Or.inr hs)]
      simp
  funext v
  by_cases hv : v ∈ B
  · apply (coordinate v hv).2
    apply Nat.le_antisymm (coordinate v hv).1
    by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum (fun u hu => (coordinate u hu).1) ⟨v, hv, h⟩)) hsum
  · rw [(hg.1 v).2 (Or.inl hv), (hg'.1 v).2 (Or.inl hv)]

end OkaMultiplicityDependency
end

section
namespace CertifiedInvariants


open CountingLinExt33 CountingLinExt33.Main

set_option maxHeartbeats 800000 in
theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    (CountingLinExt33.patternMult B g none +
        ∑ u ∈ upperCore P B, CountingLinExt33.patternMult B g (some u) = B.card) ∧
    ∀ st ∈ CountingLinExt33.dpStates P B g hg,
      IdealOn (patternOrder P B g hg) (core B) st.1 ∧
      (∀ c : Option (Fin n), (st.2 c).val ≤ CountingLinExt33.patternMult B g c) ∧
      (∀ u ∈ upperCore P B, u ∈ st.1 → (st.2 (some u)).val = 0) ∧
      (∀ x : Fin n, x ∉ upperCore P B → (st.2 (some x)).val = 0) := by
  classical
  have hsucc (v : Fin n) (hv : v ∈ B) (u : Fin n) (hvu : g v = some u) :
      u ∈ successors P B v := by
    by_cases hs : (successors P B v).Nonempty
    · obtain ⟨w, hw, hvw⟩ := (hg.1 v).1 ⟨hv, hs⟩
      have hwu : w = u := Option.some.inj (hvw.symm.trans hvu)
      exact hwu ▸ hw
    · have hnone := (hg.1 v).2 (Or.inr hs)
      rw [hvu] at hnone
      cases hnone
  have hzero (u : Fin n) (hu : u ∉ upperCore P B) : patternMult B g (some u) = 0 := by
    unfold patternMult
    have hf : B.filter (fun v => g v = some u) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro v hv hvu
      apply hu
      unfold upperCore
      exact Finset.mem_biUnion.mpr ⟨v, hv, hsucc v hv u hvu⟩
    rw [hf, Finset.card_empty]
  have hrelease_le (I : Finset (Fin n)) (c : Option (Fin n)) :
      released P B g I c ≤ patternMult B g c := by
    unfold released patternMult
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvB, hvc, _⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvB, hvc⟩
  have hrelease_eq (I : Finset (Fin n)) (c : Option (Fin n))
      (hpre : ∀ v ∈ B, g v = c → predecessors P B v ⊆ I) :
      released P B g I c = patternMult B g c := by
    apply le_antisymm (hrelease_le I c)
    unfold released patternMult
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvB, hvc⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvB, hvc, hpre v hvB hvc⟩
  have hextend (x y : Fin n) (hxy : P.lt x y) : (patternOrder P B g hg).lt x y := by
    have hreach : Relation.TransGen (augmented P B g) x y :=
      Relation.TransGen.single (Or.inl hxy)
    change (x = y ∨ Relation.TransGen (augmented P B g) x y) ∧
      ¬ (y = x ∨ Relation.TransGen (augmented P B g) y x)
    refine ⟨Or.inr hreach, ?_⟩
    rintro (rfl | hyx)
    · exact hg.2 _ hreach
    · exact hg.2 x (hreach.trans hyx)
  have hreachable (l : ℕ) (t : DPState n) (ht : 0 < dpPaths P B g hg l t) :
      IdealOn (patternOrder P B g hg) (core B) t.1 ∧
      (∀ c, (t.2 c).val ≤ released P B g t.1 c) ∧
      (∀ u ∈ upperCore P B, u ∈ t.1 → (t.2 (some u)).val = 0) := by
    induction l generalizing t with
    | zero =>
      have htInit : t = dpInitial P B g := by
        by_contra hne
        simp [dpPaths, hne] at ht
      subst t
      refine ⟨⟨Finset.empty_subset _, ?_⟩, ?_, ?_⟩
      · simp [dpInitial]
      · intro c
        exact le_rfl
      · simp [dpInitial]
    | succ l ih =>
      rw [dpPaths] at ht
      obtain ⟨s, _, hs⟩ := Finset.sum_pos_iff.mp ht
      have hsPath := Nat.pos_of_mul_pos_right hs
      have hsEdge := Nat.pos_of_mul_pos_left hs
      obtain ⟨hsIdeal, hsBound, hsZero⟩ := ih s hsPath
      by_cases hAnti : ∃ d, AntichainStep d s t
      · obtain ⟨d, _, hI, hdrop, hkeep⟩ := hAnti
        refine ⟨hI.symm ▸ hsIdeal, ?_, ?_⟩
        · intro c
          rw [hI]
          by_cases hcd : c = d
          · subst c
            have hb := hsBound d
            omega
          · rw [hkeep c hcd]
            exact hsBound c
        · intro u hu huT
          rw [hI] at huT
          have hz := hsZero u hu huT
          by_cases hud : some u = d
          · rw [← hud] at hdrop
            omega
          · rw [hkeep (some u) hud, hz]
      · have hAntiSum : (∑ c : Option (Fin n), if AntichainStep c s t then (s.2 c).val else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          exact if_neg (fun hc => hAnti ⟨c, hc⟩)
        unfold dpEdge at hsEdge
        rw [hAntiSum, zero_add] at hsEdge
        obtain ⟨x, _, hxPos⟩ := Finset.sum_pos_iff.mp hsEdge
        have hxStep : CoreStep P B g hg x s t := by
          by_contra hne
          simp [hne] at hxPos
        obtain ⟨_, _, hI, htIdeal, henter, hupdate⟩ := hxStep
        refine ⟨htIdeal, ?_, ?_⟩
        · intro c
          have hsle := hsBound c
          obtain ⟨hmon, hcount⟩ := hupdate c
          omega
        · intro u hu huT
          have huCases : u = x ∨ u ∈ s.1 :=
            Finset.mem_insert.mp (hI ▸ huT)
          have hsZ : (s.2 (some u)).val = 0 := by
            rcases huCases with rfl | huS
            · exact henter hu
            · exact hsZero u hu huS
          have hpre : ∀ v ∈ B, g v = some u → predecessors P B v ⊆ s.1 := by
            intro v hv hvu y hy
            have hy' : y ∈ core B ∧ P.lt y v := Finset.mem_filter.mp hy
            have hu' : u ∈ core B ∧ P.lt v u := Finset.mem_filter.mp (hsucc v hv u hvu)
            have hyu : P.lt y u := @lt_trans _ P.toPreorder _ _ _ hy'.2 hu'.2
            have hyug := hextend y u hyu
            rcases huCases with rfl | huS
            · have hyT := htIdeal.2 u huT y hy'.1 hyug
              rw [hI] at hyT
              apply (Finset.mem_insert.mp hyT).resolve_left
              rintro rfl
              exact @lt_irrefl _ P.toPreorder _ hyu
            · exact hsIdeal.2 u huS y hy'.1 hyug
          have hrel := hrelease_eq s.1 (some u) hpre
          have hlim := hrelease_le t.1 (some u)
          obtain ⟨hmon, hcount⟩ := hupdate (some u)
          omega
  constructor
  · have hcard : B.card = ∑ c : Option (Fin n), patternMult B g c := by
      unfold patternMult
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    rw [Fintype.sum_option] at hcard
    have hsum : (∑ u ∈ upperCore P B, patternMult B g (some u)) =
        ∑ u : Fin n, patternMult B g (some u) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro u _ hu
      exact hzero u hu
    rw [hsum]
    exact hcard.symm
  · intro t ht
    obtain ⟨l, hl⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨htIdeal, htBound, htZero⟩ := hreachable l t hl
    refine ⟨htIdeal, fun c => (htBound c).trans (hrelease_le t.1 c), htZero, ?_⟩
    intro u hu
    have hle := (htBound (some u)).trans (hrelease_le t.1 (some u))
    rw [hzero u hu] at hle
    exact Nat.eq_zero_of_le_zero hle

end CertifiedInvariants
end

section


open CountingLinExt33.Main

namespace CountingLinExt33

theorem eq6_restricted_of_state_invariants (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (hinv : ∀ st ∈ dpStates P B g hg,
      IdealOn (patternOrder P B g hg) (core B) st.1 ∧
      (∀ c : Option (Fin n), (st.2 c).val ≤ patternMult B g c) ∧
      (∀ u ∈ upperCore P B, u ∈ st.1 → (st.2 (some u)).val = 0) ∧
      (∀ x : Fin n, x ∉ upperCore P B → (st.2 (some x)).val = 0)) :
    (dpStates P B g hg).card ≤
      ((dpStates P B g hg).image (fun st => st.1 \ upperCore P B)).card *
        (patternMult B g none + 1) *
        ∏ u ∈ upperCore P B, (patternMult B g (some u) + 2) := by
  classical
  let states := dpStates P B g hg
  let Y := upperCore P B
  let outside := states.image (fun st => st.1 \ Y)
  let Slot (u : Y) := Option (Fin (patternMult B g (some u.1) + 1))
  let Code := ↥outside × Fin (patternMult B g none + 1) ×
    ((u : Y) → Slot u)
  let slot (st : states) (u : Y) : Slot u :=
    if u.1 ∈ st.1.1 then none
    else some ⟨(st.1.2 (some u.1)).val, Nat.lt_succ_of_le ((hinv st.1 st.2).2.1 _)⟩
  let code (st : states) : Code :=
    (⟨st.1.1 \ Y, Finset.mem_image.mpr ⟨st.1, st.2, rfl⟩⟩,
      ⟨(st.1.2 none).val, Nat.lt_succ_of_le ((hinv st.1 st.2).2.1 none)⟩, slot st)
  have slot_placed (st : states) (u : Y) : slot st u = none ↔ u.1 ∈ st.1.1 := by
    by_cases h : u.1 ∈ st.1.1 <;> simp [slot, h]
  have slot_value (st : states) (u : Y) :
      ((slot st u).map Fin.val).getD 0 = (st.1.2 (some u.1)).val := by
    by_cases h : u.1 ∈ st.1.1
    · have hzero := (hinv st.1 st.2).2.2.1 u.1 u.2 h
      simp [slot, h, hzero]
    · simp [slot, h]
  have hinjective : Function.Injective code := by
    intro s t heq
    have hout : s.1.1 \ Y = t.1.1 \ Y :=
      congrArg (fun z : Code => z.1.1) heq
    have hinfty : (s.1.2 none).val = (t.1.2 none).val :=
      congrArg (fun z : Code => z.2.1.val) heq
    have hslot (u : Y) : slot s u = slot t u :=
      congrArg (fun z : Code => z.2.2 u) heq
    apply Subtype.ext
    apply Prod.ext
    · ext x
      by_cases hx : x ∈ Y
      · let u : Y := ⟨x, hx⟩
        change u.1 ∈ s.1.1 ↔ u.1 ∈ t.1.1
        rw [← slot_placed s u, ← slot_placed t u, hslot u]
      · simpa [Finset.mem_sdiff, hx] using Finset.ext_iff.mp hout x
    · funext c
      apply Fin.ext
      cases c with
      | none => exact hinfty
      | some x =>
        by_cases hx : x ∈ Y
        · let u : Y := ⟨x, hx⟩
          have h := congrArg (fun a : Slot u => (a.map Fin.val).getD 0) (hslot u)
          simpa only [slot_value] using h
        · rw [(hinv s.1 s.2).2.2.2 x hx, (hinv t.1 t.2).2.2.2 x hx]
  have hcount := Fintype.card_le_of_injective code hinjective
  simp only [Code, Slot, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_option] at hcount
  have hprod := Finset.prod_coe_sort Y (fun u => patternMult B g (some u) + 1 + 1)
  rw [hprod, ← mul_assoc] at hcount
  exact hcount

end CountingLinExt33

#print axioms CountingLinExt33.eq6_restricted_of_state_invariants

end

section
namespace Eq7SeriesDependency
open _root_.CountingLinExt33


open CountingLinExt33.Main

namespace CountingLinExt33

private theorem eq7_stateSum_le (b s : ℕ) :
    stateSum b s ≤ 2 ^ s * ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) := by
  unfold stateSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have hprod : (∏ i : Fin s, (m i.succ + 2)) ≤
      ∏ i : Fin s, (2 * (m i.succ + 1)) := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i _
    omega
  rw [Finset.prod_mul_distrib, Fin.prod_const] at hprod
  rw [Fin.prod_univ_succ (fun i : Fin (s + 1) => m i + 1)]
  simpa only [mul_left_comm] using Nat.mul_le_mul_left (m 0 + 1) hprod

private theorem eq7_coeff_pow (p : PowerSeries ℤ) (k b : ℕ) :
    PowerSeries.coeff b (p ^ k) =
      ∑ m ∈ Finset.Nat.antidiagonalTuple k b, ∏ i, PowerSeries.coeff (m i) p := by
  classical
  rw [← Fin.prod_const k p, PowerSeries.coeff_prod]
  let e : (Fin k →₀ ℕ) ≃ (Fin k → ℕ) := Finsupp.equivFunOnFinite
  refine Finset.sum_bij' (fun f _ => e f) (fun m _ => e.symm m) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact Finset.Nat.mem_antidiagonalTuple.mpr (Finset.mem_finsuppAntidiag.mp hf).1
  · intro m hm
    exact Finset.mem_finsuppAntidiag.mpr
      ⟨Finset.Nat.mem_antidiagonalTuple.mp hm, Finset.subset_univ _⟩
  · intro f _
    exact e.symm_apply_apply f
  · intro m _
    exact e.apply_symm_apply m
  · intro f _
    rfl

private theorem eq7_product_sum (b s : ℕ) :
    ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) =
      Nat.choose (b + 2 * s + 1) (2 * s + 1) := by
  let geo : PowerSeries ℤ := PowerSeries.mk 1
  have hcoeff (n : ℕ) : PowerSeries.coeff n (geo ^ 2) = (n : ℤ) + 1 := by
    change PowerSeries.coeff n ((PowerSeries.mk 1 : PowerSeries ℤ) ^ (1 + 1)) = _
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, Nat.choose_one_right]
    push_cast
    ring
  have hexponent : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  have hsum :
      (∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, ((m i : ℤ) + 1)) =
        (Nat.choose (b + 2 * s + 1) (2 * s + 1) : ℤ) := by
    calc
      _ = PowerSeries.coeff b ((geo ^ 2) ^ (s + 1)) := by
        rw [eq7_coeff_pow]
        simp only [hcoeff]
      _ = _ := by
        rw [← pow_mul, hexponent]
        change PowerSeries.coeff b ((PowerSeries.mk 1 : PowerSeries ℤ) ^ ((2 * s + 1) + 1)) = _
        rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]
        have htop : 2 * s + 1 + b = b + 2 * s + 1 := by omega
        rw [htop]
  exact_mod_cast hsum

end CountingLinExt33

theorem solution (b s : ℕ) :
    CountingLinExt33.stateSum b s ≤
      2 ^ s * ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1) ∧
    ∑ m ∈ Finset.Nat.antidiagonalTuple (s + 1) b, ∏ i, (m i + 1)
      = Nat.choose (b + 2 * s + 1) (2 * s + 1) :=
  ⟨CountingLinExt33.eq7_stateSum_le b s, CountingLinExt33.eq7_product_sum b s⟩

#print axioms solution

end Eq7SeriesDependency
end

section


open CountingLinExt33 CountingLinExt33.Main
open scoped BigOperators

namespace LinearExtensionStateBound

theorem sum_bounds_by_multiplicities {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) (K : ℕ)
    (hunique : ∀ (g g' : Fin n → Option (Fin n)), Compatible P B g →
      Compatible P B g' → (∀ u ∈ upperCore P B, patternMult B g (some u) =
        patternMult B g' (some u)) → g = g')
    (hmass : ∀ g, Compatible P B g →
      patternMult B g none + ∑ u ∈ upperCore P B, patternMult B g (some u) = B.card)
    (hcount : ∀ g (hg : Compatible P B g), (dpStates P B g hg).card ≤
      K * ((patternMult B g none+1) * ∏ u ∈ upperCore P B, (patternMult B g (some u)+2))) :
    totalStates P B ≤ K * stateSum B.card (upperCore P B).card := by
  classical
  let Y := upperCore P B
  let e : Fin Y.card ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
  let Pat := {g : Fin n → Option (Fin n) // Compatible P B g}
  let tuple (g : Pat) : Fin (Y.card+1) → ℕ :=
    Fin.cons (patternMult B g.1 none) (fun i => patternMult B g.1 (some (e i).1))
  let cost (m : Fin (Y.card+1) → ℕ) :=
    (m 0+1) * ∏ i : Fin Y.card, (m i.succ + 2)
  have hmass' (g : Pat) : tuple g ∈ Finset.Nat.antidiagonalTuple (Y.card+1) B.card := by
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [tuple, Fin.cons_zero, Fin.cons_succ]
    have he := e.sum_comp (fun y : Y => patternMult B g.1 (some y.1))
    rw [he]
    have hattach := Finset.sum_attach Y (fun y => patternMult B g.1 (some y))
    rw [← Finset.univ_eq_attach] at hattach
    rw [hattach]
    exact hmass g.1 g.2
  have hinj : Function.Injective tuple := by
    intro g g' heq
    apply Subtype.ext
    apply hunique g.1 g'.1 g.2 g'.2
    intro u hu
    let y : Y := ⟨u, hu⟩
    have h := congrFun heq (e.symm y).succ
    simpa only [tuple, Fin.cons_succ, Equiv.apply_symm_apply] using h
  have hcost (g : Pat) :
      cost (tuple g) =
        (patternMult B g.1 none+1) * ∏ u ∈ Y, (patternMult B g.1 (some u)+2) := by
    simp only [cost, tuple, Fin.cons_zero, Fin.cons_succ]
    rw [e.prod_comp (fun y : Y => patternMult B g.1 (some y.1)+2)]
    have he := Finset.prod_attach Y (fun y => patternMult B g.1 (some y)+2)
    rw [← Finset.univ_eq_attach] at he
    rw [he]
  have hsub : (Finset.univ : Finset Pat).image tuple ⊆
      Finset.Nat.antidiagonalTuple (Y.card+1) B.card := by
    intro m hm
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hm
    exact hmass' g
  change (∑ g : Pat, (dpStates P B g.1 g.2).card) ≤ K *
    ∑ m ∈ Finset.Nat.antidiagonalTuple (Y.card+1) B.card, cost m
  calc
    _ ≤ ∑ g : Pat, K * cost (tuple g) := by
      apply Finset.sum_le_sum
      intro g _
      rw [hcost]
      exact hcount g.1 g.2
    _ = K * ∑ m ∈ (Finset.univ : Finset Pat).image tuple, cost m := by
      rw [Finset.mul_sum, Finset.sum_image hinj.injOn]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)

#print axioms sum_bounds_by_multiplicities
end LinearExtensionStateBound

end

section
namespace CertifiedNeighborhood


open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) :
    (∀ v ∈ B, predecessors P B v ⊆ graphNeighbors (comparability P) B ∧
      successors P B v ⊆ graphNeighbors (comparability P) B) ∧
    lowerCore P B ∪ upperCore P B = graphNeighbors (comparability P) B ∧
    Disjoint (lowerCore P B) (upperCore P B) := by
  classical
  have pred {v x : Fin n} :
      x ∈ predecessors P B v ↔ x ∉ B ∧ P.lt x v := by
    simp [predecessors, core]
  have succ {v x : Fin n} :
      x ∈ successors P B v ↔ x ∉ B ∧ P.lt v x := by
    simp [successors, core]
  have neigh {x : Fin n} :
      x ∈ graphNeighbors (comparability P) B ↔
        ∃ v ∈ B, P.lt v x ∨ P.lt x v := by
    simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have lower {x : Fin n} :
      x ∈ lowerCore P B ↔ ∃ v ∈ B, x ∈ predecessors P B v := by
    rw [lowerCore, Finset.mem_biUnion]
  have upper {x : Fin n} :
      x ∈ upperCore P B ↔ ∃ v ∈ B, x ∈ successors P B v := by
    rw [upperCore, Finset.mem_biUnion]
  have each : ∀ v ∈ B, predecessors P B v ⊆ graphNeighbors (comparability P) B ∧
      successors P B v ⊆ graphNeighbors (comparability P) B := by
    intro v hv
    constructor
    · intro x hx
      exact neigh.mpr ⟨v, hv, Or.inr (pred.mp hx).2⟩
    · intro x hx
      exact neigh.mpr ⟨v, hv, Or.inl (succ.mp hx).2⟩
  refine ⟨each, ?_, ?_⟩
  · ext x
    rw [Finset.mem_union, lower, upper, neigh]
    constructor
    · rintro (⟨v, hv, hx⟩ | ⟨v, hv, hx⟩)
      · exact ⟨v, hv, Or.inr (pred.mp hx).2⟩
      · exact ⟨v, hv, Or.inl (succ.mp hx).2⟩
    · rintro ⟨v, hv, hvx | hxv⟩
      · have hxb : x ∉ B := fun hx => hB v hv x hx hvx
        exact Or.inr ⟨v, hv, succ.mpr ⟨hxb, hvx⟩⟩
      · have hxb : x ∉ B := fun hx => hB x hx v hv hxv
        exact Or.inl ⟨v, hv, pred.mpr ⟨hxb, hxv⟩⟩
  · rw [Finset.disjoint_left]
    intro x hxL hxU
    obtain ⟨v, hv, hxv⟩ := lower.mp hxL
    obtain ⟨u, hu, hux⟩ := upper.mp hxU
    exact hB u hu v hv (@lt_trans _ P.toPreorder u x v (succ.mp hux).2 (pred.mp hxv).2)

end CertifiedNeighborhood
end

section


open CountingLinExt33.Main
open CountingLinExt33

namespace CountingLinExt33

/-- The augmented order retains every original strict comparison. -/
theorem original_lt_patternOrder {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (h : Compatible P B g) {x y : Fin n} (hxy : P.lt x y) :
    (patternOrder P B g h).lt x y := by
  have hpath : Relation.TransGen (augmented P B g) x y := .single (Or.inl hxy)
  change (x = y ∨ Relation.TransGen (augmented P B g) x y) ∧
    ¬ (y = x ∨ Relation.TransGen (augmented P B g) y x)
  refine ⟨Or.inr hpath, ?_⟩
  rintro (rfl | hyx)
  · exact h.2 _ hpath
  · exact h.2 x (hpath.trans hyx)

/-- An ideal in the augmented order is an ideal in the original order on the same core. -/
theorem coreIdeal_of_patternOrder {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (h : Compatible P B g) {I : Finset (Fin n)}
    (hI : IdealOn (patternOrder P B g h) (core B) I) : IdealOn P (core B) I :=
  ⟨hI.1, fun y hy x hx hxy => hI.2 y hy x hx (original_lt_patternOrder P B g h hxy)⟩

/-- Every restriction to a subset of the domain is an ideal of the induced order. -/
theorem idealOn_inter_subset {n : ℕ} (P : PartialOrder (Fin n)) {U I S : Finset (Fin n)}
    (hI : IdealOn P U I) (hS : S ⊆ U) : IdealOn P S (I ∩ S) := by
  refine ⟨Finset.inter_subset_right, ?_⟩
  intro y hy x hx hxy
  exact Finset.mem_inter.mpr ⟨hI.2 y (Finset.mem_inter.mp hy).1 x (hS hx) hxy, hx⟩

/-- Blockwise intersections and the independent choice of a subset of L bound the number of
distinct projected pairs, uniformly over any family of ideals. -/
theorem idealProjection_card_le {n : ℕ} (P : PartialOrder (Fin n))
    (U L C : Finset (Fin n)) (blocks ideals : Finset (Finset (Fin n)))
    (hC : C ⊆ U) (hcover : blocks.biUnion id = C)
    (hideals : ∀ I ∈ ideals, IdealOn P U I) :
    (ideals.image (fun I => (I ∩ L, I ∩ C))).card ≤ 2 ^ L.card * blockIdealProduct P blocks := by
  classical
  let projected := ideals.image (fun I => (I ∩ L, I ∩ C))
  let blockIdeals := fun (S : Finset (Fin n)) => S.powerset.filter (IdealOn P S)
  let destination := L.powerset ×ˢ blocks.pi blockIdeals
  let encode := fun (A : Finset (Fin n) × Finset (Fin n)) =>
    (A.1, fun (S : Finset (Fin n)) (_ : S ∈ blocks) => A.2 ∩ S)
  have hSsub {S : Finset (Fin n)} (hS : S ∈ blocks) : S ⊆ C := by
    intro x hx
    rw [← hcover]
    exact Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
  obtain hbounds : projected.card ≤ destination.card := by
    apply Finset.card_le_card_of_injOn encode
    · intro A hA
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      change encode (I ∩ L, I ∩ C) ∈ destination
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, Finset.mem_pi.mpr ?_⟩
      intro S hS
      change (I ∩ C) ∩ S ∈ blockIdeals S
      rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hSsub hS)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        idealOn_inter_subset P (hideals I hI) ((hSsub hS).trans hC)⟩
    · intro A hA A' hA' hEq
      obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA')
      apply Prod.ext
      · have hfirst := congrArg Prod.fst hEq
        exact hfirst
      · apply Finset.ext
        intro x
        by_cases hxC : x ∈ C
        · obtain ⟨S, hS, hxS⟩ : ∃ S ∈ blocks, x ∈ S := by
            rw [← hcover] at hxC
            exact Finset.mem_biUnion.mp hxC
          have hS_eq : (I ∩ C) ∩ S = (J ∩ C) ∩ S :=
            congrArg (fun z => z.2 S hS) hEq
          have hmem := congrArg (fun s : Finset (Fin n) => x ∈ s) hS_eq
          simpa only [Finset.mem_inter, hxS, and_true] using Iff.of_eq hmem
        · simp [hxC]
  change projected.card ≤ _
  calc
    projected.card ≤ destination.card := hbounds
    _ = 2 ^ L.card * blockIdealProduct P blocks := by
      simp [destination, Finset.card_pi, blockIdealProduct, blockIdeals, idealCount]

private theorem upperCore_subset_neighbor_region {n : ℕ} (P : PartialOrder (Fin n))
    (B : Finset (Fin n)) : upperCore P B ⊆ graphNeighbors (comparability P) B := by
  classical
  intro x hx
  obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hx
  have hlt : P.lt v x := (Finset.mem_filter.mp hxv).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, v, hv, Or.inl hlt⟩

/-- The exact product of choices outside Y used in the §5 state count. -/
theorem state_ideal_projection_card_le {n : ℕ} (P : PartialOrder (Fin n))
    (B R C : Finset (Fin n)) (hR : R = graphNeighbors (comparability P) B)
    (hC : C = Finset.univ \ (B ∪ R)) (blocks ideals : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks)
    (hideals : ∀ I ∈ ideals, IdealOn P (core B) I) :
    (ideals.image (fun I => (I ∩ (R \ upperCore P B), I ∩ C))).card ≤
      2 ^ (R.card - (upperCore P B).card) * blockIdealProduct P blocks := by
  have hCsub : C ⊆ core B := by
    rw [hC, core]
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxB =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxB)⟩
  have hYsub : upperCore P B ⊆ R := hR ▸ upperCore_subset_neighbor_region P B
  rw [← Finset.card_sdiff_of_subset hYsub]
  exact idealProjection_card_le P (core B) (R \ upperCore P B) C blocks ideals
    hCsub hblocks.2.2 hideals

/-- The two projections outside Y and the remaining restriction to Y recover the core ideal. -/
theorem core_ideal_ext_from_regions {n : ℕ} (P : PartialOrder (Fin n)) (B R C I J : Finset (Fin n))
    (hC : C = Finset.univ \ (B ∪ R)) (hI : I ⊆ core B) (hJ : J ⊆ core B)
    (hL : I ∩ (R \ upperCore P B) = J ∩ (R \ upperCore P B))
    (hCeq : I ∩ C = J ∩ C)
    (hY : I ∩ upperCore P B = J ∩ upperCore P B) : I = J := by
  classical
  have hcovers {x : Fin n} (hx : x ∈ core B) :
      x ∈ (R \ upperCore P B) ∨ x ∈ C ∨ x ∈ upperCore P B := by
    by_cases hxY : x ∈ upperCore P B
    · exact Or.inr (Or.inr hxY)
    by_cases hxR : x ∈ R
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hxR, hxY⟩)
    · right
      left
      have hxB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      rw [hC]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxB, hxR]⟩
  apply Finset.ext
  intro x
  by_cases hx : x ∈ core B
  · rcases hcovers hx with h | h | h
    · have hm := congrArg (fun s : Finset (Fin n) => x ∈ s) hL
      simpa only [Finset.mem_inter, h, and_true] using Iff.of_eq hm
    · have hm := congrArg (fun s : Finset (Fin n) => x ∈ s) hCeq
      simpa only [Finset.mem_inter, h, and_true] using Iff.of_eq hm
    · have hm := congrArg (fun s : Finset (Fin n) => x ∈ s) hY
      simpa only [Finset.mem_inter, h, and_true] using Iff.of_eq hm
  · have hi : x ∉ I := fun hi => hx (hI hi)
    have hj : x ∉ J := fun hj => hx (hJ hj)
    simp [hi, hj]


/-- The exterior ideal used to encode a reachable state has at most the §5 number of choices. -/
theorem exterior_state_ideals_card_le {n : ℕ} (P : PartialOrder (Fin n))
    (B R C : Finset (Fin n)) (hR : R = graphNeighbors (comparability P) B)
    (hC : C = Finset.univ \ (B ∪ R)) (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks)
    (g : Fin n → Option (Fin n)) (hg : Compatible P B g)
    (hideals : ∀ st ∈ dpStates P B g hg, IdealOn (patternOrder P B g hg) (core B) st.1) :
    ((dpStates P B g hg).image (fun st => st.1 \ upperCore P B)).card ≤
      2 ^ (R.card - (upperCore P B).card) * blockIdealProduct P blocks := by
  classical
  let Y := upperCore P B
  let L := R \ Y
  let states := dpStates P B g hg
  let ideals := states.image Prod.fst
  let outside := states.image (fun st => st.1 \ Y)
  let pairs := ideals.image (fun I => (I ∩ L, I ∩ C))
  let encode := fun (I : Finset (Fin n)) => (I ∩ L, I ∩ C)
  have hYsub : Y ⊆ R := hR ▸ upperCore_subset_neighbor_region P B
  have hLC (I : Finset (Fin n)) : (I \ Y) ∩ L = I ∩ L := by
    ext x
    simp only [L, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hCC (I : Finset (Fin n)) : (I \ Y) ∩ C = I ∩ C := by
    ext x
    have hCY (hxC : x ∈ C) : x ∉ Y := by
      intro hxY
      exact (Finset.mem_sdiff.mp (hC ▸ hxC)).2 (Finset.mem_union_right _ (hYsub hxY))
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hCY h.2⟩, h.2⟩⟩
  have hproj : outside.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn encode
    · intro I hI
      obtain ⟨st, hst, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hI)
      change (st.1 \ Y ∩ L, st.1 \ Y ∩ C) ∈ pairs
      rw [hLC, hCC]
      exact Finset.mem_image.mpr ⟨st.1, Finset.mem_image_of_mem Prod.fst hst, rfl⟩
    · intro I hI J hJ heq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hI)
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ)
      have he₁ := congrArg Prod.fst heq
      have he₂ := congrArg Prod.snd heq
      apply core_ideal_ext_from_regions P B R C _ _ hC
        (Finset.sdiff_subset.trans (hideals s hs).1) (Finset.sdiff_subset.trans (hideals t ht).1)
        he₁ he₂
      change (s.1 \ Y) ∩ Y = (t.1 \ Y) ∩ Y
      simp
  change outside.card ≤ _
  refine hproj.trans (state_ideal_projection_card_le P B R C hR hC blocks ideals hblocks ?_)
  intro I hI
  obtain ⟨st, hst, rfl⟩ := Finset.mem_image.mp hI
  exact coreIdeal_of_patternOrder P B g hg (hideals st hst)

end CountingLinExt33


end

section
namespace CertifiedBlock


open CountingLinExt33.Main
open CountingLinExt33

private theorem mem_maxElems_iff {n : ℕ} (P : PartialOrder (Fin n))
    {I : Finset (Fin n)} {x : Fin n} :
    x ∈ maxElems P I ↔ x ∈ I ∧ ∀ y ∈ I, ¬ P.lt x y := by
  classical
  simp [maxElems]

private theorem mem_ideal_of_maxElems_eq {n : ℕ} (P : PartialOrder (Fin n))
    {S I J : Finset (Fin n)} (hI : IdealOn P S I) (hJ : IdealOn P S J)
    (hmax : maxElems P I = maxElems P J) {x : Fin n} (hx : x ∈ I) : x ∈ J := by
  obtain ⟨y, hxy, hy⟩ := @Finset.exists_le_maximal (Fin n) P.toPreorder x I hx
  have hym : y ∈ maxElems P I := (mem_maxElems_iff P).2 ⟨hy.1, by
    intro z hz hyz
    exact (@not_le_of_gt _ P.toPreorder _ _ hyz)
      (hy.2 hz (@le_of_lt _ P.toPreorder _ _ hyz))⟩
  rw [hmax] at hym
  have hyJ := ((mem_maxElems_iff P).1 hym).1
  rcases @lt_or_eq_of_le _ P x y hxy with hlt | rfl
  · exact hJ.2 y hyJ x (hI.1 hx) hlt
  · exact hyJ

private theorem star_count {n : ℕ} (P : PartialOrder (Fin n))
    (S : Finset (Fin n)) (hS : IsStarBlock (comparability P) S) :
    idealCount P S ≤ 2 ^ (S.card - 1) + 1 := by
  classical
  obtain ⟨_, _, c, hc, hstar⟩ := hS
  let W := insert ({c} : Finset (Fin n)) (S.erase c).powerset
  have hcard : idealCount P S ≤ W.card := by
    unfold idealCount
    apply Finset.card_le_card_of_injOn (maxElems P)
    · intro I hI
      have hI' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      change maxElems P I ∈ insert ({c} : Finset (Fin n)) (S.erase c).powerset
      apply Finset.mem_insert.mpr
      by_cases hci : c ∈ maxElems P I
      · left
        apply Finset.Subset.antisymm
        · intro v hv
          have hvm := (mem_maxElems_iff P).1 hv
          have hcm := (mem_maxElems_iff P).1 hci
          have hvc : v = c := by
            by_contra hne
            rcases hstar v (hI'.1 hvm.1) hne with hcv | hvc
            · exact hcm.2 v hvm.1 hcv
            · exact hvm.2 c hcm.1 hvc
          simpa using hvc
        · intro v hv
          obtain rfl : v = c := Finset.mem_singleton.mp hv
          exact hci
      · right
        apply Finset.mem_powerset.mpr
        intro v hv
        apply Finset.mem_erase.mpr
        exact ⟨fun heq => hci (heq ▸ hv), hI'.1 ((mem_maxElems_iff P).1 hv).1⟩
    · intro I hI J hJ hIJ
      have hI' := (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      have hJ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hJ)).2
      exact Finset.Subset.antisymm
        (fun _ hx => mem_ideal_of_maxElems_eq P hI' hJ' hIJ hx)
        (fun _ hx => mem_ideal_of_maxElems_eq P hJ' hI' hIJ.symm hx)
  refine hcard.trans ?_
  rw [← Finset.card_erase_of_mem hc, ← Finset.card_powerset]
  exact Finset.card_insert_le ({c} : Finset (Fin n)) (S.erase c).powerset

private theorem star_numerical_bound (k q : ℕ) (hk₀ : 2 ≤ k) (hk₁ : k ≤ 6)
    (hq : q ≤ 2 ^ (k - 1) + 1) : (q : ℝ) ≤ (33 : ℝ) ^ ((k : ℝ) / 6) := by
  have hfinite : (2 ^ (k - 1) + 1 : ℕ) ^ 6 ≤ 33 ^ k := by
    interval_cases k <;> decide
  have hpow : q ^ 6 ≤ 33 ^ k := (Nat.pow_le_pow_left hq 6).trans hfinite
  have hreal : (q : ℝ) ^ (6 : ℕ) ≤ (33 : ℝ) ^ k := by exact_mod_cast hpow
  have hroot := Real.rpow_le_rpow (by positivity : 0 ≤ (q : ℝ) ^ (6 : ℕ))
    hreal (by norm_num : 0 ≤ (1 / 6 : ℝ))
  rw [← Real.rpow_natCast (q : ℝ) 6, ← Real.rpow_natCast (33 : ℝ) k,
    ← Real.rpow_mul (by positivity : 0 ≤ (q : ℝ)),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 33)] at hroot
  norm_num at hroot
  simpa only [div_eq_mul_inv, one_mul] using hroot

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (C : Finset (Fin n))
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks) :
    (∀ S ∈ blocks, idealCount P S ≤ 2 ^ (S.card - 1) + 1) ∧
    (∀ S ∈ blocks, (idealCount P S : ℝ) ≤ (33 : ℝ) ^ ((S.card : ℝ) / 6)) ∧
    (blockIdealProduct P blocks : ℝ) ≤ (33 : ℝ) ^ ((C.card : ℝ) / 6) := by
  have hcount : ∀ S ∈ blocks, idealCount P S ≤ 2 ^ (S.card - 1) + 1 :=
    fun S hS => star_count P S (hblocks.1 S hS)
  have hbound : ∀ S ∈ blocks, (idealCount P S : ℝ) ≤ (33 : ℝ) ^ ((S.card : ℝ) / 6) :=
    fun S hS => star_numerical_bound S.card (idealCount P S)
      (hblocks.1 S hS).1 (hblocks.1 S hS).2.1 (hcount S hS)
  refine ⟨hcount, hbound, ?_⟩
  have hcard : C.card = ∑ S ∈ blocks, S.card := by
    rw [← hblocks.2.2]
    exact Finset.card_biUnion (t := id) (fun _ hS _ hT hne =>
      hblocks.2.1 _ (Finset.mem_coe.mp hS) _ (Finset.mem_coe.mp hT) hne)
  have hsum : (C.card : ℝ) / 6 = ∑ S ∈ blocks, (S.card : ℝ) / 6 := by
    rw [hcard, Nat.cast_sum, Finset.sum_div]
  rw [blockIdealProduct, Nat.cast_prod, hsum, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 33)]
  exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) hbound

end CertifiedBlock
end

section


open scoped BigOperators
open CountingLinExt33 CountingLinExt33.Main

namespace LinearExtensionStateBound

theorem choose_bound (b r s : ℕ) (hs : 2*s ≤ r) :
    (b+2*s+1).choose (2*s+1) ≤ (b+r+1) * (b+r).choose r := by
  have h1 : b+2*s+1 = b+(2*s+1) := by omega
  have h2 : b+r+1 = b+(r+1) := by omega
  calc
    (b+2*s+1).choose (2*s+1) = (b+2*s+1).choose b := Nat.choose_symm_of_eq_add (by omega)
    _ ≤ (b+r+1).choose b := Nat.choose_le_choose b (by omega)
    _ = (b+r+1).choose (r+1) := Nat.choose_symm_of_eq_add h2
    _ ≤ (b+r+1) * (b+r).choose r := by
      rw [Nat.add_one_mul_choose_eq]
      calc
        _ = (b+r+1).choose (r+1) * 1 := (Nat.mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem binomial_weighted_bound (b r : ℕ) (hr : 5*r ≤ b) :
    (2:ℝ)^r * ((b+r).choose r : ℝ) ≤ (33:ℝ)^(((b+r : ℕ):ℝ)/6) := by
  let N := b+r
  have hrN : 6*r ≤ N := by dsimp [N]; omega
  have hexp : ((1:ℝ)/5)^r * ((N.choose r):ℝ) ≤ ((6:ℝ)/5)^N := by
    let f := fun j : ℕ => ((1:ℝ)/5)^j * (1:ℝ)^(N-j) * ((N.choose j):ℝ)
    have hrange : r ∈ Finset.range (N+1) := Finset.mem_range.mpr (by dsimp [N]; omega)
    have hf : ∀ j ∈ Finset.range (N+1), 0 ≤ f j := by intro j _; dsimp [f]; positivity
    have hsum : ∑ j ∈ Finset.range (N+1), f j = ((6:ℝ)/5)^N := by
      calc
        _ = ((1:ℝ)/5 + 1)^N := (add_pow ((1:ℝ)/5) 1 N).symm
        _ = _ := by norm_num
    have hsingle := Finset.single_le_sum hf hrange
    rw [hsum] at hsingle
    simpa only [f, one_pow, mul_one] using hsingle
  have hweighted : (2:ℝ)^r * ((N.choose r):ℝ) ≤ (10:ℝ)^r * ((6:ℝ)/5)^N := by
    calc
      _ = (10:ℝ)^r * (((1:ℝ)/5)^r * ((N.choose r):ℝ)) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hroot : ((33:ℝ)^((N:ℝ)/6))^(6:ℕ) = (33:ℝ)^N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (33:ℝ))]
    rw [show (N:ℝ)/6 * ((6:ℕ):ℝ) = (N:ℝ) by push_cast; ring, Real.rpow_natCast]
  refine hweighted.trans ?_
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (6:ℕ) ≠ 0 by decide)).mp
  rw [hroot, mul_pow]
  have h10 : ((10:ℝ)^r)^(6:ℕ) ≤ (10:ℝ)^N := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hrat : ((((6:ℝ)/5)^N)^(6:ℕ)) = (((6:ℝ)/5)^(6:ℕ))^N := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm N 6]
  rw [hrat]
  calc
    _ ≤ (10:ℝ)^N * ((((6:ℝ)/5)^(6:ℕ))^N) :=
      mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = ((10:ℝ)*((6:ℝ)/5)^(6:ℕ))^N := (mul_pow _ _ _).symm
    _ ≤ (33:ℝ)^N := pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem numerical_total (T b r s c J : ℕ) (hsize : 5*r ≤ b) (hs : 2*s ≤ r)
    (hcount : T ≤ 2^r * J * (b+2*s+1).choose (2*s+1))
    (hblock : (J:ℝ) ≤ (33:ℝ)^((c:ℝ)/6)) :
    (T:ℝ) ≤ (((b+r+c:ℕ):ℝ)+1) * (33:ℝ)^(((b+r+c:ℕ):ℝ)/6) := by
  have hnat : T ≤ (b+r+1) * J * (2^r * (b+r).choose r) := by
    calc
      T ≤ _ := hcount
      _ ≤ (2^r * J) * ((b+r+1) * (b+r).choose r) := Nat.mul_le_mul_left _ (choose_bound b r s hs)
      _ = _ := by ring
  have hcast : (T:ℝ) ≤ ((b:ℝ)+r+1) * (J:ℝ) * (2^r * ((b+r).choose r : ℝ)) := by
    exact_mod_cast hnat
  have hmul := binomial_weighted_bound b r hsize
  have hr0 : 0 ≤ (2:ℝ)^r * ((b+r).choose r:ℝ) := by positivity
  have hpair :
      (J:ℝ) * ((2:ℝ)^r * ((b+r).choose r:ℝ)) ≤
        (33:ℝ)^((c:ℝ)/6) * (33:ℝ)^(((b+r:ℕ):ℝ)/6) :=
    mul_le_mul hblock hmul hr0 (by positivity)
  calc
    (T:ℝ) ≤ ((b:ℝ)+r+1) * ((J:ℝ) * (2^r * ((b+r).choose r : ℝ))) :=
      hcast.trans_eq (by ring)
    _ ≤ (((b+r+c:ℕ):ℝ)+1) *
        ((33:ℝ)^((c:ℝ)/6) * (33:ℝ)^(((b+r:ℕ):ℝ)/6)) := by
      gcongr
      push_cast
      linarith [show (0:ℝ) ≤ (c:ℝ) by positivity]
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : 0 < (33:ℝ))]
      push_cast
      ring

theorem total_state_bound_from_counts (n : ℕ) (P : PartialOrder (Fin n)) (B R C : Finset (Fin n))
    (f : Fin n → Fin n) (hdec : IsFlowDecomposition (comparability P) B R C f)
    (blocks : Finset (Finset (Fin n)))
    (hcount : totalStates P B ≤
      2 ^ R.card * blockIdealProduct P blocks *
        Nat.choose (B.card + 2 * (upperCore P B).card + 1) (2 * (upperCore P B).card + 1))
    (hblock : (blockIdealProduct P blocks : ℝ) ≤ (33:ℝ) ^ ((C.card:ℝ)/6))
    (hs : 2 * (upperCore P B).card ≤ R.card) :
    (totalStates P B : ℝ) ≤ ((n : ℝ) + 1) * (33 : ℝ) ^ ((n : ℝ) / 6) := by
  have hdis : Disjoint (B ∪ R) C := Finset.disjoint_union_left.mpr ⟨hdec.disjoint_BC,hdec.disjoint_RC⟩
  have htotal : B.card + R.card + C.card = n := by
    rw [← Finset.card_union_of_disjoint hdec.disjoint_BR, ← Finset.card_union_of_disjoint hdis, hdec.cover]
    simp
  have h := numerical_total _ _ _ _ _ _ hdec.card_le hs hcount hblock
  rwa [htotal] at h

#print axioms total_state_bound_from_counts
end LinearExtensionStateBound

end

section
namespace CertifiedStateCount


open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B R C : Finset (Fin n))
    (hB : Antichain P B) (hR : R = graphNeighbors (comparability P) B)
    (hC : C = Finset.univ \ (B ∪ R))
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks) :
    totalStates P B ≤
      2 ^ (R.card - (upperCore P B).card) * blockIdealProduct P blocks *
        stateSum B.card (upperCore P B).card ∧
    totalStates P B ≤
      2 ^ R.card * blockIdealProduct P blocks *
        Nat.choose (B.card + 2 * (upperCore P B).card + 1) (2 * (upperCore P B).card + 1) := by
  have hYsub : upperCore P B ⊆ R := by
    rw [hR, ← (CertifiedNeighborhood.solution n P B hB).2.1]
    exact Finset.subset_union_right
  let s := (upperCore P B).card
  let J := blockIdealProduct P blocks
  let K := 2 ^ (R.card-s) * J
  have hpow : 2 ^ (R.card-s) * 2 ^ s = 2 ^ R.card := by
    rw [← pow_add, Nat.sub_add_cancel (Finset.card_le_card hYsub)]
  have hcancel : K * 2 ^ s = 2 ^ R.card * J := by
    dsimp only [K]
    calc
      _ = (2 ^ (R.card-s) * 2 ^ s) * J := by ring
      _ = _ := by rw [hpow]
  have hmass g hg := (CertifiedInvariants.solution n P B hB g hg).1
  have hcount (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
      (dpStates P B g hg).card ≤ K * ((patternMult B g none+1) *
        ∏ u ∈ upperCore P B, (patternMult B g (some u)+2)) := by
    have hinv := (CertifiedInvariants.solution n P B hB g hg).2
    have hgeometry := exterior_state_ideals_card_le P B R C hR hC blocks hblocks g hg
      (fun st hst => (hinv st hst).1)
    have hencoded := eq6_restricted_of_state_invariants n P B g hg hinv
    apply hencoded.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ hgeometry
  have hsum := LinearExtensionStateBound.sum_bounds_by_multiplicities P B K
    (OkaMultiplicityDependency.solution n P B hB) hmass hcount
  obtain ⟨hs, he⟩ := Eq7SeriesDependency.solution B.card s
  refine ⟨hsum, hsum.trans ?_⟩
  rw [he] at hs
  calc
    _ ≤ K * (2 ^ s * _) := Nat.mul_le_mul_left K hs
    _ = _ := by rw [← mul_assoc, hcancel]

end CertifiedStateCount
end

open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B R C : Finset (Fin n))
    (f : Fin n → Fin n) (hdec : IsFlowDecomposition (comparability P) B R C f)
    (blocks : Finset (Finset (Fin n)))
    (hblocks : IsStarPartition (comparability P) C blocks)
    (hs : 2 * (upperCore P B).card ≤ R.card) :
    (totalStates P B : ℝ) ≤ ((n : ℝ) + 1) * (33 : ℝ) ^ ((n : ℝ) / 6) := by
  classical
  have hB : Antichain P B := by
    intro u hu v hv huv
    exact hdec.independent u hu v hv (Or.inl huv)
  have hC : C = Finset.univ \ (B ∪ R) := by
    ext x
    constructor
    · intro hxC
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ x, ?_⟩
      intro h
      rcases Finset.mem_union.mp h with hxB | hxR
      · exact Finset.disjoint_left.mp hdec.disjoint_BC hxB hxC
      · exact Finset.disjoint_left.mp hdec.disjoint_RC hxR hxC
    · intro hx
      have hu : x ∈ B ∪ R ∪ C := by rw [hdec.cover]; exact Finset.mem_univ x
      exact (Finset.mem_union.mp hu).resolve_left (Finset.mem_sdiff.mp hx).2
  have hcount := (CertifiedStateCount.solution n P B R C hB hdec.neighborhood hC blocks hblocks).2
  have hblock := (CertifiedBlock.solution n P C blocks hblocks).2.2
  exact LinearExtensionStateBound.total_state_bound_from_counts n P B R C f hdec blocks hcount hblock hs
