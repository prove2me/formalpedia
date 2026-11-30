-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.packing_rel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:41:33.489413+00:00
-- url     : https://prove2.me/submissions/10a397ee-75bc-4e61-bff7-575ae4576441

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB
import Theorems.hex_67.hex_da.Thm_WatsonPseudodeterminism_MASeparation_LB_core_pack
import Theorems.hex_62.hex_2c.Thm_WatsonPseudodeterminism_MASeparation_LB_prune
import Theorems.hex_07.hex_14.Thm_WatsonPseudodeterminism_MASeparation_LB_uniform_of_dense

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace STRUCTAux

def gcount (h : ℕ) (b : Bool) : ℕ :=
  (Finset.univ.filter (fun p : Block h × Block h => gadget p.1 p.2 = b)).card

lemma gcount_add (h : ℕ) : gcount h false + gcount h true = 4 ^ h := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Block h × Block h)))
    (fun p => gadget p.1 p.2 = false)
  have hc : (Finset.univ : Finset (Block h × Block h)).card = 4 ^ h := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← mul_pow]; norm_num
  rw [hc] at this
  rw [← this]
  unfold gcount
  congr 1
  apply congrArg
  apply Finset.filter_congr
  intro p _
  simp

lemma sign_eq (h : ℕ) (u v : Block h) :
    (if gadget u v = true then (-1 : ℤ) else 1) =
      ∏ j : Fin h, (if (u j && v j) = true then (-1 : ℤ) else 1) := by
  have h1 : ∀ j : Fin h, (if (u j && v j) = true then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (if (u j && v j) = true then 1 else 0) := by
    intro j; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => h1 j), Finset.prod_pow_eq_pow_sum]
  unfold gadget
  set S := (∑ i : Fin h, if (u i && v i) = true then 1 else 0 : ℕ)
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one S with h0 | h0 <;> simp [h0]

lemma sign_sum (h : ℕ) :
    (∑ p : Block h × Block h, (if gadget p.1 p.2 = true then (-1 : ℤ) else 1)) = 2 ^ h := by
  simp_rw [sign_eq]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => Bool) (fun _ => Bool)).sum_comp]
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  rw [← Fintype.prod_sum (fun (j : Fin h) (q : Bool × Bool) =>
    (if (q.1 && q.2) = true then (-1 : ℤ) else 1))]
  simp [Fintype.sum_prod_type]

lemma gcount_sub (h : ℕ) : (gcount h false : ℤ) - gcount h true = 2 ^ h := by
  rw [← sign_sum]
  unfold gcount
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [mul_neg, mul_one, nsmul_eq_mul]
  have e1 : (Finset.univ.filter (fun p : Block h × Block h => gadget p.1 p.2 = false)) =
      Finset.univ.filter (fun p : Block h × Block h => ¬ gadget p.1 p.2 = true) := by
    apply Finset.filter_congr; intro p _; simp
  rw [e1]; ring

lemma gcount_true_ge (h : ℕ) (hh : 1 ≤ h) : 2 ^ (2 * h - 2) ≤ gcount h true := by
  have a := gcount_add h
  have b := gcount_sub h
  have a2 : (gcount h false : ℤ) + gcount h true = 4 ^ h := by exact_mod_cast a
  have c : (2:ℤ) * gcount h true = 4 ^ h - 2 ^ h := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [this]
  have h24 : (2:ℤ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have : (2:ℤ) ^ (2 * k) ≤ gcount (k+1) true := by
    rw [pow_mul]; norm_num
    rw [pow_succ, pow_succ] at c
    linarith
  exact_mod_cast this

lemma gcount_le (h : ℕ) : gcount h true ≤ gcount h false := by
  have := gcount_sub h
  have : (gcount h true : ℤ) ≤ gcount h false := by
    have : (0:ℤ) ≤ 2 ^ h := by positivity
    linarith
  exact_mod_cast this

def T {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (i : Fin m) :
    Finset (Block h × Block h) :=
  Finset.univ.filter (fun p => (∀ u, s.a i = some u → p.1 = u) ∧
    (∀ v, s.b i = some v → p.2 = v) ∧ gadget p.1 p.2 = z i)

lemma card_slice_prod {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) :
    (slice s.rectangle z).card = ∏ i, (T s z i).card := by
  have e : slice s.rectangle z = (Fintype.piFinset (T s z)).map
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Block h) (fun _ => Block h)).toEmbedding := by
    ext ⟨x, y⟩
    rw [Finset.mem_map_equiv]
    simp only [slice, rectPoints, GadgetStructure.rectangle, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Fintype.mem_piFinset, T, gadgetPower, funext_iff]
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply]
    constructor
    · rintro ⟨⟨ha, hb⟩, hg⟩ i
      exact ⟨ha i, hb i, hg i⟩
    · intro H
      exact ⟨⟨fun i => (H i).1, fun i => (H i).2.1⟩, fun i => (H i).2.2⟩
  rw [e, Finset.card_map, Fintype.card_piFinset]

lemma card_T {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z)
    (i : Fin m) : (T s z i).card = if s.c i = none then gcount h (z i) else 1 := by
  rcases s.consistent i with ⟨ha, hb, hc⟩ | ⟨x, y, ha, hb, hc⟩
  · rw [if_pos hc]
    unfold T gcount
    congr 1
    apply Finset.filter_congr
    intro p _
    simp [ha, hb]
  · rw [if_neg (by simp [hc])]
    have hzi : z i = gadget x y := hz i _ hc
    rw [Finset.card_eq_one]
    refine ⟨(x, y), ?_⟩
    ext ⟨u, v⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ha, hb,
      Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1 x rfl, h2 y rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨fun _ h => h, fun _ h => h, hzi.symm⟩

lemma card_slice_free {h m : ℕ} (s : GadgetStructure h m) (z : Fin m → Bool) (hz : s.Agrees z) :
    (slice s.rectangle z).card = ∏ i ∈ freeSet s, gcount h (z i) := by
  classical
  rw [card_slice_prod, Finset.prod_congr rfl (fun i _ => card_T s z hz i), freeSet,
    Finset.prod_filter]

lemma width_add_free {h m : ℕ} (s : GadgetStructure h m) :
    s.width + (freeSet s).card = m := by
  classical
  unfold GadgetStructure.width freeSet
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => s.c i ≠ none)
  simp only [Finset.card_univ, Fintype.card_fin, not_not] at this
  convert this using 3

lemma gcount_pos (h : ℕ) (hh : 1 ≤ h) (b : Bool) : 0 < gcount h b := by
  have h1 := gcount_true_ge h hh
  have h2 := gcount_le h
  have : 0 < 2 ^ (2 * h - 2) := by positivity
  cases b <;> omega

lemma agrees_of_extends {h m : ℕ} {s s' : GadgetStructure h m} (hext : Extends s s')
    {z : Fin m → Bool} (hz : s'.Agrees z) : s.Agrees z := by
  intro i b hb
  have := (hext i (by simp [hb])).2.2
  exact hz i b (this.trans hb)

lemma free_subset {h m : ℕ} {s s' : GadgetStructure h m} (hext : Extends s s') :
    freeSet s' ⊆ freeSet s := by
  classical
  intro i hi
  simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hne
  have := (hext i hne).2.2
  rw [hi] at this; exact hne this.symm

end STRUCTAux

open STRUCTAux in
theorem card_slice_struct_pos' (h m : ℕ) (hh : 1 ≤ h) (s : GadgetStructure h m)
    (z : Fin m → Bool) (hz : s.Agrees z) : 0 < (slice s.rectangle z).card := by
  rw [card_slice_free s z hz]
  exact Finset.prod_pos (fun i _ => gcount_pos h hh _)

open STRUCTAux in
theorem card_slice_struct_mono' (h m : ℕ) (s : GadgetStructure h m) (z z' : Fin m → Bool)
    (hz : s.Agrees z) (hz' : s.Agrees z') (hle : ∀ i, z' i = true → z i = true) :
    ((slice s.rectangle z).card : ℝ) ≤ ((slice s.rectangle z').card : ℝ) := by
  rw [card_slice_free s z hz, card_slice_free s z' hz']
  exact_mod_cast Finset.prod_le_prod' (fun i _ => by
    cases hzi : z i <;> cases hz'i : z' i
    · exact le_rfl
    · have := hle i hz'i; rw [hzi] at this; exact absurd this (by simp)
    · exact gcount_le h
    · exact le_rfl)

open STRUCTAux in
theorem card_slice_struct_ext' (h m : ℕ) (hh : 1 ≤ h) (s s' : GadgetStructure h m)
    (hext : Extends s s') (z : Fin m → Bool) (hz : s'.Agrees z) :
    (2 : ℝ) ^ ((2 * (h : ℝ) - 2) * ((s'.width : ℝ) - s.width)) * ((slice s'.rectangle z).card : ℝ) ≤
      ((slice s.rectangle z).card : ℝ) := by
  have hzs := agrees_of_extends hext hz
  have hsub := free_subset hext
  rw [card_slice_free s z hzs, card_slice_free s' z hz, ← Finset.prod_sdiff hsub]
  have hw : (s'.width : ℝ) - s.width = ((freeSet s \ freeSet s').card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub]
    have a := width_add_free s; have b := width_add_free s'
    have : (freeSet s').card ≤ (freeSet s).card := Finset.card_le_card hsub
    rw [Nat.cast_sub this]
    have a' : (s.width : ℝ) + (freeSet s).card = m := by exact_mod_cast a
    have b' : (s'.width : ℝ) + (freeSet s').card = m := by exact_mod_cast b
    linarith
  rw [hw]
  have e2 : (2 * (h : ℝ) - 2) = ((2 * h - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e2, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => by
    have := gcount_le h; have := gcount_true_ge h hh
    cases z i
    · exact_mod_cast (show 2 ^ (2*h-2) ≤ gcount h false by omega)
    · exact_mod_cast this)

namespace STRUCTAux

lemma gadgetLength_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ gadgetLength n := by
  unfold gadgetLength
  have : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  omega

lemma width_le_of_extends {h m : ℕ} {s s' : GadgetStructure h m} (hext : Extends s s') :
    s.width ≤ s'.width := by
  have a := width_add_free s; have b := width_add_free s'
  have := Finset.card_le_card (free_subset hext)
  omega

lemma rectPoints_mono {X Y : Type} {A A' : Finset X} {B B' : Finset Y} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    rectPoints (A', B') ⊆ rectPoints (A, B) := by
  classical
  intro p hp
  simp only [rectPoints, Finset.mem_product] at hp ⊢
  exact ⟨hA hp.1, hB hp.2⟩

lemma slice_mono {h m : ℕ} {Q R : GadgetRectangle h m} (hQR : rectPoints Q ⊆ rectPoints R)
    (z : Fin m → Bool) : slice Q z ⊆ slice R z := by
  classical
  intro p hp
  simp only [slice, Finset.mem_filter] at hp ⊢
  exact ⟨hQR hp.1, hp.2⟩

/-- slice of a subrectangle of a structured rectangle is the free-coordinate filter. -/
lemma slice_eq_filter {h m : ℕ} (s : GadgetStructure h m) (A B : Finset (BlockInput h m))
    (hsub : rectPoints (A, B) ⊆ rectPoints s.rectangle) (z : Fin m → Bool) (hz : s.Agrees z) :
    slice (A, B) z = (A ×ˢ B).filter (fun p => ∀ i ∈ freeSet s, gadget (p.1 i) (p.2 i) = z i) := by
  classical
  ext p
  simp only [slice, rectPoints, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hg⟩
    refine ⟨hp, fun i _ => ?_⟩
    have := congrFun hg i
    simpa [gadgetPower] using this
  · rintro ⟨hp, hg⟩
    refine ⟨hp, ?_⟩
    funext i
    simp only [gadgetPower]
    by_cases hi : i ∈ freeSet s
    · exact hg i hi
    · have hp' : p ∈ rectPoints s.rectangle := hsub (by simpa [rectPoints] using hp)
      simp only [rectPoints, GadgetStructure.rectangle, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp'
      simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases s.consistent i with ⟨_, _, hc⟩ | ⟨x, y, ha, hb, hc⟩
      · exact absurd hc hi
      · rw [hp'.1 i x ha, hp'.2 i y hb]
        exact (hz i _ hc).symm

end STRUCTAux

open STRUCTAux in
theorem solution (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (s : GadgetStructure (gadgetLength n) m) (R : GadgetRectangle (gadgetLength n) m)
    (hR : Subrectangle R s.rectangle) (z : Fin m → Bool) (hz : s.Agrees z) (k : ℝ)
    (hdensity : (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ)) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) m),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.99 : ℝ) * ((slice R z).card : ℝ) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) m, Extends s s' ∧
        ((s'.width : ℝ) - s.width ≤ k + 8) ∧ s'.Agrees z ∧ StructureBalanced Q s' ∧
        (2 : ℝ) ^ (-(k + 8 - ((s'.width : ℝ) - s.width))) * ((slice s'.rectangle z).card : ℝ) ≤
          ((slice Q z).card : ℝ) := by
  classical
  have hh : 1 ≤ gadgetLength n := gadgetLength_pos n (by omega)
  obtain ⟨qs, hsub, hdisj, hcov, hprop⟩ := LB.core_pack n m hn hm s R hR z hz
  -- per-rectangle pruning
  have key : ∀ Q ∈ qs, ∃ (s' : GadgetStructure (gadgetLength n) m) (Q' : GadgetRectangle (gadgetLength n) m),
      rectPoints Q' ⊆ rectPoints Q ∧
      (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((slice Q z).card : ℝ) ≤ ((slice Q' z).card : ℝ) ∧
      Extends s s' ∧ ((s'.width : ℝ) - s.width ≤ k + 8) ∧ s'.Agrees z ∧
      StructureBalanced Q' s' ∧
      (2 : ℝ) ^ (-(k + 8 - ((s'.width : ℝ) - s.width))) * ((slice s'.rectangle z).card : ℝ) ≤
        ((slice Q' z).card : ℝ) := by
    intro Q hQ
    obtain ⟨s', hext, hagr, hQs', hdense, hmass⟩ := hprop Q hQ
    obtain ⟨A', B', hA', hB', hdA, hdB, hprune⟩ := LB.prune n m hn hm Q s' z hdense
    have hQ'Q : rectPoints (A', B') ⊆ rectPoints Q := by
      obtain ⟨QA, QB⟩ := Q; exact rectPoints_mono hA' hB'
    have hQ's : rectPoints (A', B') ⊆ rectPoints s'.rectangle := hQ'Q.trans hQs'
    -- balance
    have hbal : StructureBalanced (A', B') s' := by
      refine ⟨hQ's, fun z' hz' => ?_⟩
      have hu := LB.uniform_of_dense n m hn hm A' B' (freeSet s') hdA hdB z'
      rw [← slice_eq_filter s' A' B' hQ's z' hz'] at hu
      have hfree : (freeSet s').card = m - s'.width := by have := width_add_free s'; omega
      rw [hfree] at hu
      have hpts : ((rectPoints (A', B')).card : ℝ) = (A'.card : ℝ) * B'.card := by
        simp [rectPoints, Finset.card_product]
      rw [hpts]
      set μ := ((A'.card : ℝ) * B'.card) / 2 ^ (m - s'.width)
      have hμ : 0 ≤ μ := by positivity
      have h1 := (abs_le.mp hu).1
      have h2 := (abs_le.mp hu).2
      constructor
      · rw [div_le_iff₀ (by norm_num)]; nlinarith
      · nlinarith
    -- density
    have hΔ : (0 : ℝ) ≤ (s'.width : ℝ) - s.width := by
      have := width_le_of_extends hext; rw [sub_nonneg]; exact_mod_cast this
    have hext' := card_slice_struct_ext' (gadgetLength n) m hh s s' hext z hagr
    set Δ := (s'.width : ℝ) - s.width with hΔdef
    set S := ((slice s.rectangle z).card : ℝ)
    set S' := ((slice s'.rectangle z).card : ℝ)
    have hS'0 : 0 ≤ S' := by positivity
    have hdens : (2 : ℝ) ^ (-(k + 8 - Δ)) * S' ≤ ((slice (A', B') z).card : ℝ) := by
      have e1 : (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * Δ)) * (2 : ℝ) ^ (-k) *
          ((2 : ℝ) ^ ((2 * (gadgetLength n : ℝ) - 2) * Δ)) = (2 : ℝ) ^ (-k) * (2:ℝ) ^ (2 * Δ) := by
        rw [mul_comm ((2:ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * Δ))), mul_assoc, ← Real.rpow_add (by norm_num)]
        ring_nf
      have hc : (2 : ℝ) ^ (-(8:ℝ)) ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * (1 / 200) := by
        rw [Real.rpow_neg (by norm_num)]; norm_num
      have hp1 : (2 : ℝ) ^ (-(k + 8 - Δ)) = (2:ℝ) ^ (-(8:ℝ)) * ((2:ℝ) ^ (-k) * (2:ℝ) ^ Δ) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
      have hΔ2 : (2:ℝ) ^ Δ ≤ (2:ℝ) ^ (2 * Δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hpos1 : 0 ≤ (2:ℝ) ^ (-k) := by positivity
      have hpos2 : 0 ≤ (2:ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * Δ)) := by positivity
      have hpos3 : 0 ≤ (2:ℝ) ^ Δ := by positivity
      have hpos4 : 0 ≤ (2:ℝ) ^ (-(8:ℝ)) := by positivity
      calc (2 : ℝ) ^ (-(k + 8 - Δ)) * S'
          = (2:ℝ) ^ (-(8:ℝ)) * ((2:ℝ) ^ (-k) * (2:ℝ) ^ Δ) * S' := by rw [hp1]
        _ ≤ ((1 - (2 : ℝ) ^ (-20 : ℤ)) * (1 / 200)) * ((2:ℝ) ^ (-k) * (2:ℝ) ^ (2 * Δ)) * S' := by
            gcongr
        _ = (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((1 / 200) * (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * Δ)) *
              ((2 : ℝ) ^ (-k) * (2 : ℝ) ^ ((2 * (gadgetLength n : ℝ) - 2) * Δ) * S')) := by
            rw [← e1]; ring
        _ ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((1 / 200) * (2 : ℝ) ^ (-((2 * (gadgetLength n : ℝ) - 4) * Δ)) *
              ((slice R z).card : ℝ)) := by
            have hin : (2 : ℝ) ^ (-k) * (2 : ℝ) ^ ((2 * (gadgetLength n : ℝ) - 2) * Δ) * S' ≤
                ((slice R z).card : ℝ) := by
              calc (2 : ℝ) ^ (-k) * (2 : ℝ) ^ ((2 * (gadgetLength n : ℝ) - 2) * Δ) * S'
                  = (2 : ℝ) ^ (-k) * ((2 : ℝ) ^ ((2 * (gadgetLength n : ℝ) - 2) * Δ) * S') := by ring
                _ ≤ (2 : ℝ) ^ (-k) * S := by gcongr
                _ ≤ _ := hdensity
            have h20 : (0:ℝ) ≤ 1 - (2 : ℝ) ^ (-20 : ℤ) := by norm_num
            gcongr
        _ ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((slice Q z).card : ℝ) := by
            gcongr
        _ ≤ _ := hprune
    -- width bound
    have hwidth : Δ ≤ k + 8 := by
      have hpos : 0 < S' := by
        show (0:ℝ) < ((slice s'.rectangle z).card : ℝ)
        exact_mod_cast card_slice_struct_pos' (gadgetLength n) m hh s' z hagr
      have hle : ((slice (A', B') z).card : ℝ) ≤ S' := by
        show ((slice (A', B') z).card : ℝ) ≤ ((slice s'.rectangle z).card : ℝ)
        exact_mod_cast Finset.card_le_card (slice_mono hQ's z)
      by_contra hcon
      have : 1 < (2 : ℝ) ^ (-(k + 8 - Δ)) := Real.one_lt_rpow (by norm_num) (by linarith)
      nlinarith
    exact ⟨s', (A', B'), hQ'Q, hprune, hext, hwidth, hagr, hbal, hdens⟩
  have : Inhabited (GadgetStructure (gadgetLength n) m) := ⟨emptyStructure _ _⟩
  choose! sf Qf hQf using key
  set P : GadgetRectangle (gadgetLength n) m → Prop := fun Q => 0 < (slice (Qf Q) z).card
  refine ⟨(qs.filter P).image Qf, ?_, ?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    have hQ := (Finset.mem_filter.mp hQ).1
    exact ((hQf Q hQ).1).trans (hsub Q hQ)
  · intro Q1' h1 Q2' h2 hne
    obtain ⟨Q1, hQ1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨Q2, hQ2, rfl⟩ := Finset.mem_image.mp h2
    have hQ1' := (Finset.mem_filter.mp hQ1).1
    have hQ2' := (Finset.mem_filter.mp hQ2).1
    have : Q1 ≠ Q2 := fun h => hne (by rw [h])
    exact Finset.disjoint_of_subset_left (hQf Q1 hQ1').1
      (Finset.disjoint_of_subset_right (hQf Q2 hQ2').1 (hdisj Q1 hQ1' Q2 hQ2' this))
  · have hinj : Set.InjOn Qf ↑(qs.filter P) := by
      intro Q1 h1 Q2 h2 heq
      have h1' := Finset.mem_filter.mp h1
      have h2' := Finset.mem_filter.mp h2
      by_contra hne
      have hd := hdisj Q1 h1'.1 Q2 h2'.1 hne
      obtain ⟨p, hp⟩ := Finset.card_pos.mp h1'.2
      have hp1 : p ∈ rectPoints Q1 := (hQf Q1 h1'.1).1 (Finset.mem_filter.mp hp).1
      have hp2 : p ∈ rectPoints Q2 := by
        have : p ∈ slice (Qf Q2) z := by rw [← heq]; exact hp
        exact (hQf Q2 h2'.1).1 (Finset.mem_filter.mp this).1
      exact Finset.disjoint_left.mp hd hp1 hp2
    rw [Finset.sum_image hinj, Finset.sum_filter]
    have : ∑ Q ∈ qs, (if P Q then ((slice (Qf Q) z).card : ℝ) else 0) =
        ∑ Q ∈ qs, ((slice (Qf Q) z).card : ℝ) := by
      apply Finset.sum_congr rfl; intro Q _
      split_ifs with hP
      · rfl
      · simp only [P, not_lt, Nat.le_zero] at hP; simp [hP]
    rw [this]
    calc (0.99 : ℝ) * ((slice R z).card : ℝ)
        ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * (0.991 * ((slice R z).card : ℝ)) := by
          have : (0:ℝ) ≤ (slice R z).card := by positivity
          have : (0.99 : ℝ) ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * 0.991 := by norm_num
          nlinarith
      _ ≤ (1 - (2 : ℝ) ^ (-20 : ℤ)) * ∑ Q ∈ qs, ((slice Q z).card : ℝ) := by
          gcongr
      _ = ∑ Q ∈ qs, (1 - (2 : ℝ) ^ (-20 : ℤ)) * ((slice Q z).card : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ Q ∈ qs, ((slice (Qf Q) z).card : ℝ) :=
          Finset.sum_le_sum (fun Q hQ => (hQf Q hQ).2.1)
  · intro Q' hQ'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hQ'
    have hQ := (Finset.mem_filter.mp hQ).1
    obtain ⟨_, _, h3, h4, h5, h6, h7⟩ := hQf Q hQ
    exact ⟨sf Q, h3, h4, h5, h6, h7⟩
