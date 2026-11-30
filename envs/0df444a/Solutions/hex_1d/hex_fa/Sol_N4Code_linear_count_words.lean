-- Prove2me | solution 1 for N4Code.linear_count_words
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:13.212089+00:00
-- url     : https://prove2.me/submissions/f72857e8-5d48-40a0-975b-d60e23cd730e

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_19.hex_77.Thm_N4Code_linear_fiber_disjoint
import Theorems.hex_2f.hex_58.Thm_N4Code_linear_univ_cover
import Theorems.hex_7e.hex_59.Thm_N4Code_linear_first_col3
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (n3 n5 n6 k3 k5 k6 : ℕ) (hn3 : 0 < n3) (hk3 : 1 ≤ k3) :
    (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = true ∧
      w_i (linearCode n3 n5 n6) 3 y = k3 ∧
      w_i (linearCode n3 n5 n6) 5 y = k5 ∧
      w_i (linearCode n3 n5 n6) 6 y = k6).card =
    Nat.choose (n3 - 1) (k3 - 1) * Nat.choose n5 k5 * Nat.choose n6 k6 := by
  let t0 : Fin (n3 + n5 + n6) := ⟨0, by omega⟩
  let F3 := fiber (linearCode n3 n5 n6) 3
  let F5 := fiber (linearCode n3 n5 n6) 5
  let F6 := fiber (linearCode n3 n5 n6) 6
  let S : Finset (Word (n3 + n5 + n6)) :=
    Finset.univ.filter fun y => y t0 = true ∧
      w_i (linearCode n3 n5 n6) 3 y = k3 ∧
      w_i (linearCode n3 n5 n6) 5 y = k5 ∧
      w_i (linearCode n3 n5 n6) 6 y = k6
  let T : Finset (Finset (Fin (n3 + n5 + n6)) × (Finset (Fin (n3 + n5 + n6)) × Finset (Fin (n3 + n5 + n6)))) :=
    (Finset.powersetCard (k3 - 1) (F3.erase t0)) ×ˢ
      ((Finset.powersetCard k5 F5) ×ˢ (Finset.powersetCard k6 F6))
  have ht0F3 : t0 ∈ F3 := by simpa [F3] using (linear_first_col3 (n3 := n3) (n5 := n5) (n6 := n6) hn3)
  have hdis35 : Disjoint F3 F5 := by
    simp [F3, F5, linear_fiber_disjoint (n3 := n3) (n5 := n5) (n6 := n6) (by norm_num : (3 : ℕ) ≠ 5)]
  have hdis36 : Disjoint F3 F6 := by
    simp [F3, F6, linear_fiber_disjoint (n3 := n3) (n5 := n5) (n6 := n6) (by norm_num : (3 : ℕ) ≠ 6)]
  have hdis56 : Disjoint F5 F6 := by
    simp [F5, F6, linear_fiber_disjoint (n3 := n3) (n5 := n5) (n6 := n6) (by norm_num : (5 : ℕ) ≠ 6)]
  have honesF3 (y : Word (n3 + n5 + n6)) (hy : y t0 = true) :
      onesOn F3 y = insert t0 (onesOn (F3.erase t0) y) := by
    ext u
    constructor
    · intro hu
      have hu3 : u ∈ F3 := (Finset.mem_filter.mp hu).1
      by_cases hut : u = t0
      · simp [hut]
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hut, hu3⟩, (Finset.mem_filter.mp hu).2⟩))
    · intro hu
      rcases (Finset.mem_insert.mp hu) with rfl | hu
      · exact Finset.mem_filter.mpr ⟨ht0F3, hy⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).2, (Finset.mem_filter.mp hu).2⟩
  have hcardF3 : (F3.erase t0).card = n3 - 1 := by
    have hc : F3.card = n3 := by
      simpa [F3] using (fiber_card_eq_count (linearCode n3 n5 n6) 3).trans (linear_count_3 (n3 := n3) (n5 := n5) (n6 := n6))
    have hmem : t0 ∈ F3 := ht0F3
    rw [Finset.card_erase_of_mem hmem, hc]
  have hcardF5 : F5.card = n5 := by
    simpa [F5] using (fiber_card_eq_count (linearCode n3 n5 n6) 5).trans (linear_count_5 (n3 := n3) (n5 := n5) (n6 := n6))
  have hcardF6 : F6.card = n6 := by
    simpa [F6] using (fiber_card_eq_count (linearCode n3 n5 n6) 6).trans (linear_count_6 (n3 := n3) (n5 := n5) (n6 := n6))
  have hbij : S.card = T.card := by
    apply Finset.card_bij (fun y hy => (onesOn (F3.erase t0) y, (onesOn F5 y, onesOn F6 y)))
    · intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyt, hw3, hw5, hw6⟩
      have hA : onesOn (F3.erase t0) y ∈ Finset.powersetCard (k3 - 1) (F3.erase t0) := by
        rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.filter_subset _ _
        · have hfull : (onesOn F3 y).card = k3 := by simpa [w_i_eq_card_onesOn] using hw3
          have hsplit : onesOn F3 y = insert t0 (onesOn (F3.erase t0) y) := honesF3 y hyt
          have ht0not : t0 ∉ onesOn (F3.erase t0) y := by
            intro ht
            have : t0 ∈ F3.erase t0 := (Finset.mem_filter.mp ht).1
            exact (Finset.mem_erase.mp this).1 rfl
          have hcard : (insert t0 (onesOn (F3.erase t0) y)).card = (onesOn (F3.erase t0) y).card + 1 :=
            Finset.card_insert_of_notMem ht0not
          rw [hsplit, hcard] at hfull
          omega
      have hB : onesOn F5 y ∈ Finset.powersetCard k5 F5 := by
        rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.filter_subset _ _
        · simpa [w_i_eq_card_onesOn] using hw5
      have hC : onesOn F6 y ∈ Finset.powersetCard k6 F6 := by
        rw [Finset.mem_powersetCard]
        constructor
        · exact Finset.filter_subset _ _
        · simpa [w_i_eq_card_onesOn] using hw6
      simp [T, hA, hB, hC]
    · intro a ha b hb hab
      ext u
      have haS := (Finset.mem_filter.mp ha).2
      have hbS := (Finset.mem_filter.mp hb).2
      have hpair : (onesOn (F3.erase t0) a, (onesOn F5 a, onesOn F6 a)) =
          (onesOn (F3.erase t0) b, (onesOn F5 b, onesOn F6 b)) := by
        simpa using hab
      have hAeq : onesOn (F3.erase t0) a = onesOn (F3.erase t0) b := congrArg Prod.fst hpair
      have hBeq : onesOn F5 a = onesOn F5 b := congrArg (fun p => p.2.1) hpair
      have hCeq : onesOn F6 a = onesOn F6 b := congrArg (fun p => p.2.2) hpair
      have hcover : u = t0 ∨ u ∈ F3.erase t0 ∨ u ∈ F5 ∨ u ∈ F6 := by
        have huniv := linear_univ_cover (n3 := n3) (n5 := n5) (n6 := n6)
        have hu : u ∈ F3 ∪ F5 ∪ F6 := by
          rw [← huniv]
          simp
        rcases (Finset.mem_union.mp hu) with hu35 | hu6
        · rcases (Finset.mem_union.mp hu35) with hu3 | hu5
          · by_cases hut : u = t0
            · exact Or.inl hut
            · exact Or.inr (Or.inl (Finset.mem_erase.mpr ⟨hut, hu3⟩))
          · exact Or.inr (Or.inr (Or.inl hu5))
        · exact Or.inr (Or.inr (Or.inr hu6))
      rcases hcover with rfl | hu3 | hu5 | hu6
      · simp [haS.1, hbS.1]
      · have ha' : a u = true ↔ u ∈ onesOn (F3.erase t0) a := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu3, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        have hb' : b u = true ↔ u ∈ onesOn (F3.erase t0) b := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu3, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        by_cases hat : a u = true
        · have : b u = true := by
            have huA : u ∈ onesOn (F3.erase t0) a := ha'.mp hat
            have huB : u ∈ onesOn (F3.erase t0) b := by rwa [← hAeq]
            exact (hb'.mpr huB)
          simp [hat, this]
        · have : b u = false := by
            by_contra hbfalse
            have hbt : b u = true := by
              cases hb2 : b u
              · exfalso; exact hbfalse hb2
              · rfl
            have huB : u ∈ onesOn (F3.erase t0) b := hb'.mp hbt
            have huA : u ∈ onesOn (F3.erase t0) a := by rwa [hAeq]
            exact hat (ha'.mpr huA)
          simp [hat, this]
      · have ha' : a u = true ↔ u ∈ onesOn F5 a := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu5, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        have hb' : b u = true ↔ u ∈ onesOn F5 b := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu5, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        by_cases hat : a u = true
        · have : b u = true := by
            have huA : u ∈ onesOn F5 a := ha'.mp hat
            have huB : u ∈ onesOn F5 b := by rwa [← hBeq]
            exact (hb'.mpr huB)
          simp [hat, this]
        · have : b u = false := by
            by_contra hbfalse
            have hbt : b u = true := by
              cases hb2 : b u
              · exfalso; exact hbfalse hb2
              · rfl
            have huB : u ∈ onesOn F5 b := hb'.mp hbt
            have huA : u ∈ onesOn F5 a := by rwa [hBeq]
            exact hat (ha'.mpr huA)
          simp [hat, this]
      · have ha' : a u = true ↔ u ∈ onesOn F6 a := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu6, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        have hb' : b u = true ↔ u ∈ onesOn F6 b := by
          constructor
          · intro h; exact Finset.mem_filter.mpr ⟨hu6, h⟩
          · intro h; exact (Finset.mem_filter.mp h).2
        by_cases hat : a u = true
        · have : b u = true := by
            have huA : u ∈ onesOn F6 a := ha'.mp hat
            have huB : u ∈ onesOn F6 b := by rwa [← hCeq]
            exact (hb'.mpr huB)
          simp [hat, this]
        · have : b u = false := by
            by_contra hbfalse
            have hbt : b u = true := by
              cases hb2 : b u
              · exfalso; exact hbfalse hb2
              · rfl
            have huB : u ∈ onesOn F6 b := hb'.mp hbt
            have huA : u ∈ onesOn F6 a := by rwa [hCeq]
            exact hat (ha'.mpr huA)
          simp [hat, this]
    · intro z hz
      -- surjectivity: build y from the triple
      rcases z with ⟨A, B, C⟩
      -- hz : (A, (B, C)) ∈ T
      have hA : A ∈ Finset.powersetCard (k3 - 1) (F3.erase t0) := (Finset.mem_product.mp hz).1
      have hBC : (B, C) ∈ (Finset.powersetCard k5 F5) ×ˢ Finset.powersetCard k6 F6 := (Finset.mem_product.mp hz).2
      have hB : B ∈ Finset.powersetCard k5 F5 := (Finset.mem_product.mp hBC).1
      have hC : C ∈ Finset.powersetCard k6 F6 := (Finset.mem_product.mp hBC).2
      let y : Word (n3 + n5 + n6) := fun u => decide (u ∈ A ∨ u ∈ B ∨ u ∈ C ∨ u = t0)
      have hA3 : onesOn F3 y = insert t0 A := by
        ext u
        constructor
        · intro hu
          have huF : u ∈ F3 := (Finset.mem_filter.mp hu).1
          have huy : y u := (Finset.mem_filter.mp hu).2
          have hsubA : A ⊆ F3.erase t0 := (Finset.mem_powersetCard.mp hA).1
          by_cases hut : u = t0
          · simp [hut]
          · have hmem : u ∈ A ∨ u ∈ B ∨ u ∈ C := by
              have hy' : u ∈ A ∨ u ∈ B ∨ u ∈ C ∨ u = t0 := by simpa [y] using huy
              rcases hy' with huA | huB | huC | hut'
              · exact Or.inl huA
              · have huB' : u ∈ F5 := (Finset.mem_powersetCard.mp hB).1 huB
                exact False.elim ((Finset.disjoint_left.mp hdis35) huF huB')
              · have huC' : u ∈ F6 := (Finset.mem_powersetCard.mp hC).1 huC
                exact False.elim ((Finset.disjoint_left.mp hdis36) huF huC')
              · exact False.elim (hut hut')
            rcases hmem with huA | huB | huC
            · simp [huA]
            · exact False.elim ((Finset.disjoint_left.mp hdis35) huF ((Finset.mem_powersetCard.mp hB).1 huB))
            · exact False.elim ((Finset.disjoint_left.mp hdis36) huF ((Finset.mem_powersetCard.mp hC).1 huC))
        · intro hu
          rcases (Finset.mem_insert.mp hu) with rfl | huA
          · exact Finset.mem_filter.mpr ⟨ht0F3, by simp [y]⟩
          · have hsubA : A ⊆ F3.erase t0 := (Finset.mem_powersetCard.mp hA).1
            have huF3 : u ∈ F3 := (Finset.mem_erase.mp (hsubA huA)).2
            exact Finset.mem_filter.mpr ⟨huF3, by simp [y, huA]⟩
      have hB5 : onesOn F5 y = B := by
        ext u
        constructor
        · intro hu
          have huF : u ∈ F5 := (Finset.mem_filter.mp hu).1
          have hy' : u ∈ A ∨ u ∈ B ∨ u ∈ C ∨ u = t0 := by
            simpa [y] using (Finset.mem_filter.mp hu).2
          rcases hy' with huA | huB | huC | hut
          · have huA' : u ∈ F3 := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 huA)).2
            exact False.elim ((Finset.disjoint_left.mp hdis35) huA' huF)
          · exact huB
          · have huC' : u ∈ F6 := (Finset.mem_powersetCard.mp hC).1 huC
            exact False.elim ((Finset.disjoint_left.mp hdis56) huF huC')
          · have hut' : u = t0 := hut
            have hu3 : t0 ∈ F3 := ht0F3
            exact False.elim ((Finset.disjoint_left.mp hdis35) hu3 (by simpa [hut'] using huF))
        · intro hu
          have huF : u ∈ F5 := (Finset.mem_powersetCard.mp hB).1 hu
          exact Finset.mem_filter.mpr ⟨huF, by simp [y, hu]⟩
      have hC6 : onesOn F6 y = C := by
        ext u
        constructor
        · intro hu
          have huF : u ∈ F6 := (Finset.mem_filter.mp hu).1
          have hy' : u ∈ A ∨ u ∈ B ∨ u ∈ C ∨ u = t0 := by
            simpa [y] using (Finset.mem_filter.mp hu).2
          rcases hy' with huA | huB | huC | hut
          · have huA' : u ∈ F3 := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 huA)).2
            exact False.elim ((Finset.disjoint_left.mp hdis36) huA' huF)
          · have huB' : u ∈ F5 := (Finset.mem_powersetCard.mp hB).1 huB
            exact False.elim ((Finset.disjoint_left.mp hdis56) huB' huF)
          · exact huC
          · have hut' : u = t0 := hut
            have hu3 : t0 ∈ F3 := ht0F3
            exact False.elim ((Finset.disjoint_left.mp hdis36) hu3 (by simpa [hut'] using huF))
        · intro hu
          have huF : u ∈ F6 := (Finset.mem_powersetCard.mp hC).1 hu
          exact Finset.mem_filter.mpr ⟨huF, by simp [y, hu]⟩
      have hA3' : onesOn (F3.erase t0) y = A := by
        ext u
        constructor
        · intro hu
          have huE : u ∈ F3.erase t0 := (Finset.mem_filter.mp hu).1
          have hy' : u ∈ A ∨ u ∈ B ∨ u ∈ C ∨ u = t0 := by
            simpa [y] using (Finset.mem_filter.mp hu).2
          rcases hy' with huA | huB | huC | hut
          · exact huA
          · have huB' : u ∈ F5 := (Finset.mem_powersetCard.mp hB).1 huB
            have huF : u ∈ F3 := (Finset.mem_erase.mp huE).2
            exact False.elim ((Finset.disjoint_left.mp hdis35) huF huB')
          · have huC' : u ∈ F6 := (Finset.mem_powersetCard.mp hC).1 huC
            have huF : u ∈ F3 := (Finset.mem_erase.mp huE).2
            exact False.elim ((Finset.disjoint_left.mp hdis36) huF huC')
          · exact False.elim ((Finset.mem_erase.mp huE).1 hut)
        · intro huA
          have hsub : A ⊆ F3.erase t0 := (Finset.mem_powersetCard.mp hA).1
          have huE : u ∈ F3.erase t0 := hsub huA
          exact Finset.mem_filter.mpr ⟨huE, by simp [y, huA]⟩
      have hyS : y ∈ S := by
        simp [S]
        constructor
        · simp [y]
        · constructor
          · rw [w_i_eq_card_onesOn, hA3]
            have hAcard : A.card = k3 - 1 := (Finset.mem_powersetCard.mp hA).2
            have ht0notA : t0 ∉ A := by
              intro ht
              have : t0 ∈ F3.erase t0 := (Finset.mem_powersetCard.mp hA).1 ht
              exact (Finset.mem_erase.mp this).1 rfl
            have hcard : (insert t0 A).card = A.card + 1 := Finset.card_insert_of_notMem ht0notA
            rw [hcard, hAcard]
            omega
          · constructor
            · rw [w_i_eq_card_onesOn, hB5]
              exact (Finset.mem_powersetCard.mp hB).2
            · rw [w_i_eq_card_onesOn, hC6]
              exact (Finset.mem_powersetCard.mp hC).2
      refine ⟨y, hyS, ?_⟩
      simp [hA3', hB5, hC6]
  calc
    S.card = T.card := hbij
    _ = (Finset.powersetCard (k3 - 1) (F3.erase t0)).card *
        ((Finset.powersetCard k5 F5).card * (Finset.powersetCard k6 F6).card) := by
          rw [Finset.card_product]
          rw [Finset.card_product]
    _ = Nat.choose (n3 - 1) (k3 - 1) * (Nat.choose n5 k5 * Nat.choose n6 k6) := by
          rw [Finset.card_powersetCard, hcardF3]
          rw [Finset.card_powersetCard, hcardF5]
          rw [Finset.card_powersetCard, hcardF6]
    _ = Nat.choose (n3 - 1) (k3 - 1) * Nat.choose n5 k5 * Nat.choose n6 k6 := by ring
end N4Code
