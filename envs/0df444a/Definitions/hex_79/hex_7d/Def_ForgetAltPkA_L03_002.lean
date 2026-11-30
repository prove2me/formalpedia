-- Prove2me | Definitions.hex_79.hex_7d.Def_ForgetAltPkA_L03_002
-- name    : ForgetAltPkA_L03_002
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:06:30.822141+00:00
-- url     : https://prove2.me/theorems/797d4c97-19c3-5349-91b2-3d629445a17e
-- title:
--   Forgetting Alternation packaged proof, part 03_002
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L03_002` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Theorems.hex_d7.hex_54.Thm_ForgetAlt_theorem_3_18
import Theorems.hex_b9.hex_83.Thm_ForgetAlt_ec_double_paths_eq
import Definitions.hex_6c.hex_5a.Def_ForgetAltPkA_L02_001
import Definitions.hex_dd.hex_1b.Def_ForgetAltPkA_L02_003
import Definitions.hex_13.hex_36.Def_ForgetAltPkA_L02_005
import Definitions.hex_50.hex_e9.Def_ForgetAltPkA_L02_006
set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def body14 : Stmt :=
  forL 1 (C 0) (hdE 3) <|
    .seq (.set 2 (subE (rdE 3 (rdE 0 (V 1))) (C 1))) <|
    .seq (.set 3 (subE (rdE 3 (rdE 1 (V 1))) (C 1))) <|
    .seq (.set 4 (rdE 2 (V 1))) <|
    .seq (wr 6 (V 1) (V 2)) <|
    .seq (wr 7 (V 1) (V 3)) <|
    .seq (wr 8 (V 1) (V 4)) <|
    .seq (wr 9 (V 1) (C 1)) <|
    .ite (.eq (V 4) (C 1)) (.seq (wr 5 (V 2) (addE (V 3) (C 1))) (wr 5 (V 3) (addE (V 2) (C 1))))
      .skip
def LoAt (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ hj : j < x.edges.length, ar c.m μ 6 j = (rl x x.edges[j].1 : ℤ) ∧
    ar c.m μ 7 j = (rl x x.edges[j].2.1 : ℤ) ∧ ar c.m μ 8 j = (if x.edges[j].2.2 then 1 else 0) ∧
    ar c.m μ 9 j = 1
def MI (c : Ctx) (x : AugInstance c.n) (j : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ v < n0 x, (ar c.m μ 5 v = 0 ↔ ∀ j' (hj' : j' < x.edges.length), j' < j →
      x.edges[j'].2.2 = true → v ≠ rl x x.edges[j'].1 ∧ v ≠ rl x x.edges[j'].2.1) ∧
    (ar c.m μ 5 v = 0 ∨ ∃ (w : ℕ) (hv : v < n0 x) (hw : w < n0 x), ar c.m μ 5 v = (w : ℤ) + 1 ∧
      (M0 x).Adj ⟨v, hv⟩ ⟨w, hw⟩)
def I14 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    Same c [] [5, 6, 7, 8, 9] (fun _ => False) μ0 σ.mem ∧ MI c x j σ.mem ∧
    ∀ j' < j, LoAt c x σ.mem j'
theorem LoAt.frame' {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {j : ℕ} (h : LoAt c x μ j)
    (hf : ∀ r, 6 ≤ r → r ≤ 9 → ar c.m μ' r j = ar c.m μ r j) : LoAt c x μ' j := by
  intro hj
  rw [hf 6 (by norm_num) (by norm_num), hf 7 (by norm_num) (by norm_num),
    hf 8 (by norm_num) (by norm_num), hf 9 (by norm_num) (by norm_num)]
  exact h hj
theorem MI.frame {c : Ctx} {x : AugInstance c.n} {j : ℕ} {μ μ' : ℕ → ℤ} (h : MI c x j μ)
    (h5 : ∀ v, ar c.m μ' 5 v = ar c.m μ 5 v) : MI c x j μ' := by
  intro v hv; rw [h5]; exact h v hv
theorem spec14 (c : Ctx) (x : AugInstance c.n) (hV : x.Valid) (hm : c.m = x.edges.length)
    (P : Program) :
    SpecP c P 0 body14 []
      (fun μ => μ 3 = x.edges.length ∧ (∀ j, EdgeAt c x μ j) ∧ RelInv c (vertsOf x) μ ∧
        ∀ i, ar c.m μ 5 i = 0)
      (fun _ => 300 * (c.m + 1))
      (fun μ μ' _ => MI c x x.edges.length μ' ∧ (∀ j, LoAt c x μ' j) ∧
        Same c [] [5, 6, 7, 8, 9] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨c3, cE, ⟨r16, rnd, rrel, rinv⟩, hz⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hn0 := n0_le x
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body14
  refine Ends.forL' 0 c.m (Nat.zero_le _) (I14 c x μ) (fun _ => 200)
    (safeE hPB0 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [frame_zero], hPB0.setl 1 le_rfl hB0, hstd.2, Same.refl _ _ _ _ _,
      fun v hv => ⟨?_, Or.inl (hz v)⟩, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
    simp only [hz v, true_iff]
    intro j' _ hj'; omega
  · intro j σ' _ _ hI
    obtain ⟨h1, _, hPB, _, hsame, _⟩ := hI
    refine ⟨h1, safeE hPB rfl, ?_⟩
    rw [val_hdE, hsame.hdr (by simp) (by norm_num), c3, hm]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h1, h0, hPB, h4, hsame, hmi, hlo⟩ := hI
    have hjm : j < x.edges.length := by omega
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    obtain ⟨g1, g2, g3⟩ := cE j hjm
    have ar0 : ∀ r, r < 5 → ar c.m σ'.mem r j = ar c.m μ r j := fun r hr =>
      hsame.arr (by simp) (by simp) (by omega) (by simp; omega) j
    obtain ⟨mu, mv⟩ := edge_mem x j hjm
    obtain ⟨lu, lv⟩ := rl_lt' x j hjm
    have relu : ar c.m σ'.mem 3 (x.edges[j].1 : ℕ) = (rl x x.edges[j].1 : ℤ) + 1 := by
      rw [hsame.arr (by simp) (by simp) (by norm_num) (by simp), rrel, if_pos mu]; rfl
    have relv : ar c.m σ'.mem 3 (x.edges[j].2.1 : ℕ) = (rl x x.edges[j].2.1 : ℤ) + 1 := by
      rw [hsame.arr (by simp) (by simp) (by norm_num) (by simp), rrel, if_pos mv]; rfl
    set a := rl x x.edges[j].1 with ha
    set b := rl x x.edges[j].2.1 with hb
    set f : ℤ := if x.edges[j].2.2 then 1 else 0 with hf
    have hab : a ≠ b := rl_ne x hV j hjm
    have hf01 : 0 ≤ f ∧ f ≤ 1 := by rw [hf]; split_ifs <;> norm_num
    refine Ends.seq' 25 175 (E_setv hPB rfl (show (subE (rdE 3 (rdE 0 (V 1))) (C 1)).val σ' = (a : ℤ) by
        simp only [val_sub, val_C]
        rw [val_rdE h4 3 _ (x.edges[j].1 : ℕ) (by rw [val_rdE h4 0 (V 1) j (by simp [h1]), ar0 0 (by norm_num), g1]),
          relu]; simp) (by decide) ?_) (by omega)
    have hPB1 := hPB.setl 2 (v := (a : ℤ)) (by positivity) (by omega)
    refine Ends.seq' 25 150 (E_setv hPB1 rfl (show (subE (rdE 3 (rdE 1 (V 1))) (C 1)).val _ = (b : ℤ) by
        simp only [val_sub, val_C]
        rw [val_rdE2 h4 3 _ (x.edges[j].2.1 : ℕ) (by rw [val_rdE2 h4 1 (V 1) j (by simp [h1]), ar0 1 (by norm_num), g2]),
          relv]; simp) (by decide) ?_) (by omega)
    have hPB2 := hPB1.setl 3 (v := (b : ℤ)) (by positivity) (by omega)
    refine Ends.seq' 15 135 (E_setv hPB2 rfl (show (rdE 2 (V 1)).val _ = f by
        rw [val_rdE2 h4 2 (V 1) j (by simp [h1]), ar0 2 (by norm_num), g3]) (by decide) ?_) (by omega)
    have hPB3 := hPB2.setl 4 (v := f) hf01.1 (by omega)
    refine Ends.seq' 15 120 (E_wrv (by norm_num) hPB3 h4 rfl rfl (by simp [h1]) hjB
      (show (V 2).val _ = (a : ℤ) by simp) (by decide) ?_) (by omega)
    have hPB4 := hPB3.setm (cell c.m 6 j) (v := (a : ℤ)) (by positivity) (by omega)
    have h4' : ∀ (μ' : ℕ → ℤ) r i v, μ' 4 = BASE c.m → Function.update μ' (cell c.m r i) v 4 = BASE c.m :=
      fun μ' r i v h => by rw [upd_cell_hdr (by norm_num)]; exact h
    refine Ends.seq' 15 105 (E_wrv (by norm_num) hPB4 (h4' _ _ _ _ h4) rfl rfl (by simp [h1]) hjB
      (show (V 3).val _ = (b : ℤ) by simp) (by decide) ?_) (by omega)
    have hPB5 := hPB4.setm (cell c.m 7 j) (v := (b : ℤ)) (by positivity) (by omega)
    refine Ends.seq' 15 90 (E_wrv (by norm_num) hPB5 (h4' _ _ _ _ (h4' _ _ _ _ h4)) rfl rfl
      (by simp [h1]) hjB (show (V 4).val _ = f by simp) (by decide) ?_) (by omega)
    have hPB6 := hPB5.setm (cell c.m 8 j) (v := f) hf01.1 (by omega)
    refine Ends.seq' 15 75 (E_wrv (by norm_num) hPB6 (h4' _ _ _ _ (h4' _ _ _ _ (h4' _ _ _ _ h4)))
      rfl rfl (by simp [h1]) hjB (show (C 1).val _ = 1 by simp) (by decide) ?_) (by omega)
    have hPB7 := hPB6.setm (cell c.m 9 j) (v := 1) (by norm_num) (by omega)
    set μ7 := Function.update (Function.update (Function.update (Function.update σ'.mem
      (cell c.m 6 j) (a : ℤ)) (cell c.m 7 j) (b : ℤ)) (cell c.m 8 j) f) (cell c.m 9 j) 1 with hμ7
    have h47 : μ7 4 = BASE c.m := h4' _ _ _ _ (h4' _ _ _ _ (h4' _ _ _ _ (h4' _ _ _ _ h4)))
    have hs7 : Same c [] [5, 6, 7, 8, 9] (fun _ => False) μ μ7 :=
      hsame.trans ((Same.store_arr (by simp) _ _).trans ((Same.store_arr (by simp) _ _).trans
        ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _))))
    have m7 : ∀ v, ar c.m μ7 5 v = ar c.m σ'.mem 5 v := by
      intro v; simp only [hμ7, ar_upd (show 9 < 64 by norm_num) (show 5 < 64 by norm_num),
        ar_upd (show 8 < 64 by norm_num) (show 5 < 64 by norm_num),
        ar_upd (show 7 < 64 by norm_num) (show 5 < 64 by norm_num),
        ar_upd (show 6 < 64 by norm_num) (show 5 < 64 by norm_num)]; simp
    have lo7 : ∀ j' < j + 1, LoAt c x μ7 j' := by
      intro j' hj' hj'm
      by_cases hjj : j' = j
      · subst hjj
        simp only [hμ7, ar_upd (show 9 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 9 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 6 < 64 by norm_num) (show 6 < 64 by norm_num)]
        simp [ha, hb, hf]
      · obtain ⟨l6, l7, l8, l9⟩ := hlo j' (by omega) hj'm
        simp only [hμ7, ar_upd (show 9 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 9 < 64 by norm_num) (show 9 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 8 < 64 by norm_num) (show 9 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 7 < 64 by norm_num) (show 9 < 64 by norm_num),
          ar_upd (show 6 < 64 by norm_num) (show 6 < 64 by norm_num),
          ar_upd (show 6 < 64 by norm_num) (show 7 < 64 by norm_num),
          ar_upd (show 6 < 64 by norm_num) (show 8 < 64 by norm_num),
          ar_upd (show 6 < 64 by norm_num) (show 9 < 64 by norm_num), hjj]
        simp [l6, l7, l8, l9]
    have hloc7 : ∀ y, 0 ≤ (Function.update (Function.update (Function.update σ'.loc 2 (a : ℤ)) 3 (b : ℤ)) 4 f) y ∧
        (Function.update (Function.update (Function.update σ'.loc 2 (a : ℤ)) 3 (b : ℤ)) 4 f) y ≤ c.B :=
      hPB7.1
    refine E_ite 40 hPB7 rfl ?_ ?_ (by decide)
    · intro hc
      have hf1 : x.edges[j].2.2 = true := by
        by_contra hn; simp only [Cond.Holds, val_V, val_C, Function.update_self] at hc
        rw [hf, if_neg hn] at hc; norm_num at hc
      refine Ends.seq' 15 15 (E_wrv (by norm_num) hPB7 h47 rfl rfl (by simp [h1]; rfl) (by omega)
        (show (addE (V 3) (C 1)).val _ = (b : ℤ) + 1 by simp) (by decide) ?_) (by omega)
      have hPB8 := hPB7.setm (cell c.m 5 a) (v := (b : ℤ) + 1) (by positivity) (by omega)
      refine E_wrv (by norm_num) hPB8 (h4' _ _ _ _ h47) rfl rfl (by simp [hab.symm]; rfl) (by omega)
        (show (addE (V 2) (C 1)).val _ = (a : ℤ) + 1 by simp [hab.symm]) (by decide) ?_
      refine ⟨by simp [hab.symm, hab, h1], ?_⟩
      refine ⟨by simp, by simp [h0], ⟨locs_update hloc7 1 (by positivity) (by push_cast; omega),
        (hPB8.setm _ (v := (a : ℤ) + 1) (by positivity) (by omega)).2⟩,
        h4' _ _ _ _ (h4' _ _ _ _ h47),
        hs7.trans ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _)),
        ?_, fun j' hj' => (lo7 j' hj').frame' (fun r hr1 hr2 => by
          have : r ≠ 5 := by omega
          rw [ar_upd (by norm_num) (by omega), ar_upd (by norm_num) (by omega)]; simp [this])⟩
      · intro v hv
        have hadj : (M0 x).Adj ⟨a, lu⟩ ⟨b, lv⟩ :=
          (M0_adj x _ _).mpr ⟨fun h => hab (congrArg Fin.val h), j, hjm, hf1, Or.inl ⟨rfl, rfl⟩⟩
        rw [ar_upd (by norm_num) (by norm_num), ar_upd (by norm_num) (by norm_num), m7]
        by_cases hvb : v = b
        · subst hvb
          simp only [and_self, if_true]
          refine ⟨⟨fun h => by omega, fun h => absurd rfl (h j hjm (by omega) hf1).2⟩,
            Or.inr ⟨a, hv, lu, rfl, hadj.symm⟩⟩
        · by_cases hva : v = a
          · subst hva
            simp only [hvb, and_false, if_false, and_self, if_true]
            refine ⟨⟨fun h => by omega, fun h => absurd rfl (h j hjm (by omega) hf1).1⟩,
              Or.inr ⟨b, hv, lv, rfl, hadj⟩⟩
          · simp only [hvb, hva, and_false, if_false]
            obtain ⟨i1, i2⟩ := hmi v hv
            refine ⟨i1.trans ⟨fun h j' hj'm hj' hf' => ?_, fun h j' hj'm hj' hf' => h j' hj'm (by omega) hf'⟩, i2⟩
            by_cases hjj : j' = j
            · subst hjj; exact ⟨hva, hvb⟩
            · exact h j' hj'm (by omega) hf'
    · intro hc
      have hf0 : x.edges[j].2.2 = false := by
        by_contra hn; simp only [Bool.not_eq_false] at hn
        simp only [Cond.Holds, val_V, val_C, Function.update_self] at hc
        rw [hf, if_pos hn] at hc; norm_num at hc
      refine Ends.skip' ⟨by simp [h1], ?_⟩
      refine ⟨by simp, by simp [h0], ⟨locs_update hloc7 1 (by positivity) (by push_cast; omega),
        hPB7.2⟩, h47, hs7, (hmi.frame m7 |> fun h => ?_), lo7⟩
      intro v hv
      obtain ⟨i1, i2⟩ := h v hv
      refine ⟨i1.trans ⟨fun h j' hj'm hj' hf' => ?_, fun h j' hj'm hj' hf' => h j' hj'm (by omega) hf'⟩, i2⟩
      by_cases hjj : j' = j
      · subst hjj; rw [hf0] at hf'; exact absurd hf' (by simp)
      · exact h j' hj'm (by omega) hf'
  · intro σ' hI
    obtain ⟨_, h0, hPB, h4, hsame, hmi, hlo⟩ := hI
    refine ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], by rw [← hm]; exact hmi,
      fun j hj => hlo j (by omega) hj, hsame⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def SlotOK (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) (e : ℕ) : Prop :=
  ar c.m μ 6 e = xu x e ∧ ar c.m μ 7 e = xv x e ∧ ar c.m μ 8 e = (if xm x e then 1 else 0) ∧
    (open Classical in ar c.m μ 9 e = if xp x e then 1 else 0)
def MateFin (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) : Prop :=
  ∀ v < n0 x, (ar c.m μ 5 v = 0 ↔ isFree x v) ∧ ar c.m μ 5 v ≤ n0 x ∧
    ∀ w : ℕ, ar c.m μ 5 v = (w : ℤ) + 1 →
      ∃ (hv : v < n0 x) (hw : w < n0 x), (M0 x).Adj ⟨v, hv⟩ ⟨w, hw⟩
theorem mate_fin {c : Ctx} {x : AugInstance c.n} (hV : x.Valid) {μ : ℕ → ℤ}
    (h : MI c x x.edges.length μ) : MateFin c x μ := by
  intro v hv
  obtain ⟨i1, i2⟩ := h v hv
  refine ⟨?_, ?_, ?_⟩
  · rw [i1, isFree_iff x hV v hv]
    exact ⟨fun h j hj hf => h j hj hj hf, fun h j hj _ hf => h j hj hf⟩
  · rcases i2 with h0 | ⟨w, _, hw, he, _⟩
    · rw [h0]; positivity
    · rw [he]; push_cast; omega
  · intro w hw
    rcases i2 with h0 | ⟨w', hv', hw', he, hadj⟩
    · rw [h0] at hw; omega
    · rw [he] at hw
      have : w' = w := by exact_mod_cast (by linarith : (w' : ℤ) = w)
      subst this
      exact ⟨hv', hw', hadj⟩
theorem SlotOK.frame {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {e : ℕ} (h : SlotOK c x μ e)
    (h6 : ar c.m μ' 6 e = ar c.m μ 6 e) (h7 : ar c.m μ' 7 e = ar c.m μ 7 e)
    (h8 : ar c.m μ' 8 e = ar c.m μ 8 e) (h9 : ar c.m μ' 9 e = ar c.m μ 9 e) : SlotOK c x μ' e := by
  unfold SlotOK; rw [h6, h7, h8, h9]; exact h
def body15 : Stmt :=
  .seq (.set 1 (hdE 16)) <|
  .seq (.set 2 (hdE 3)) <|
  .seq (.store (C 5) (V 1)) <|
  .seq (.store (C 6) (addE (mulE (C 2) (V 1)) (C 1))) <|
  .seq (.store (C 7) (addE (V 2) (mulE (C 2) (V 1)))) <|
  forL 3 (C 0) (V 1) <|
    .seq (.set 4 (addE (V 2) (mulE (C 2) (V 3)))) <|
    .seq (.ite (.eq (rdE 5 (V 3)) (C 0)) (.set 5 (C 1)) (.set 5 (C 0))) <|
    .seq (wr 6 (V 4) (mulE (C 2) (V 1))) <|
    .seq (wr 7 (V 4) (addE (V 1) (V 3))) <|
    .seq (wr 8 (V 4) (C 0)) <|
    .seq (wr 9 (V 4) (V 5)) <|
    .seq (wr 6 (addE (V 4) (C 1)) (addE (V 1) (V 3))) <|
    .seq (wr 7 (addE (V 4) (C 1)) (V 3)) <|
    .seq (wr 8 (addE (V 4) (C 1)) (C 1)) <|
    wr 9 (addE (V 4) (C 1)) (V 5)
def I15 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (u : ℕ) (σ : State) : Prop :=
  σ.loc 3 = u ∧ σ.loc 1 = n0 x ∧ σ.loc 2 = c.m ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    σ.mem 5 = n0 x ∧ σ.mem 6 = 2 * n0 x + 1 ∧ σ.mem 7 = mE x ∧
    Same c [5, 6, 7] [6, 7, 8, 9] (fun _ => False) μ0 σ.mem ∧ ∀ e < c.m + 2 * u, SlotOK c x σ.mem e
theorem spec15 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program) :
    SpecP c P 0 body15 []
      (fun μ => μ 3 = x.edges.length ∧ μ 16 = n0 x ∧ MateFin c x μ ∧ (∀ j, LoAt c x μ j))
      (fun _ => 1000 * (c.m + 1))
      (fun μ μ' _ => μ' 5 = n0 x ∧ μ' 6 = 2 * n0 x + 1 ∧ μ' 7 = mE x ∧
        (∀ e < mE x, SlotOK c x μ' e) ∧ Same c [5, 6, 7] [6, 7, 8, 9] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨c3, c16, hmate, hlo⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hn0 := n0_le x
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body15
  refine Ends.seq' 3 (1000 * (c.m + 1) - 3) (E_setv hPB0 rfl
    (show (hdE 16).val _ = (n0 x : ℤ) by simp [c16]) (by decide) ?_) (by omega)
  have hPB1 := hPB0.setl 1 (v := (n0 x : ℤ)) (by positivity) (by omega)
  refine Ends.seq' 3 (1000 * (c.m + 1) - 6) (E_setv hPB1 rfl
    (show (hdE 3).val _ = (c.m : ℤ) by simp [c3, hm]) (by decide) ?_) (by omega)
  have hPB2 := hPB1.setl 2 (v := (c.m : ℤ)) (by positivity) (by omega)
  refine Ends.seq' 4 (1000 * (c.m + 1) - 10) (E_sthv hPB2 rfl rfl
    (show (V 1).val _ = (n0 x : ℤ) by simp) (by decide) ?_) (by omega)
  have hPB3 := hPB2.setm 5 (v := (n0 x : ℤ)) (by positivity) (by omega)
  refine Ends.seq' 8 (1000 * (c.m + 1) - 18) (E_sthv hPB3 rfl rfl
    (show (addE (mulE (C 2) (V 1)) (C 1)).val _ = 2 * (n0 x : ℤ) + 1 by simp) (by decide) ?_)
    (by omega)
  have hPB4 := hPB3.setm 6 (v := 2 * (n0 x : ℤ) + 1) (by positivity) (by omega)
  refine Ends.seq' 8 (1000 * (c.m + 1) - 26) (E_sthv hPB4 rfl rfl
    (show (addE (V 2) (mulE (C 2) (V 1))).val _ = (mE x : ℤ) by simp [mE, hm]) (by decide) ?_)
    (by omega)
  have hPB5 := hPB4.setm 7 (v := (mE x : ℤ)) (by positivity) (by simp [mE]; omega)
  set μ5 := Function.update (Function.update (Function.update μ 5 (n0 x : ℤ)) 6
    (2 * (n0 x : ℤ) + 1)) 7 (mE x : ℤ) with hμ5
  have hs5 : Same c [5, 6, 7] [6, 7, 8, 9] (fun _ => False) μ μ5 :=
    (Same.store_hdr (by simp) _ _).trans ((Same.store_hdr (by simp) _ _).trans
      (Same.store_hdr (by simp) _ _))
  have hm5 : ∀ v, ar c.m μ5 5 v = ar c.m μ 5 v := fun v =>
    hs5.arr (by simp) (by simp) (by norm_num) (by simp) v
  refine Ends.forL' 0 (n0 x) (Nat.zero_le _) (I15 c x μ) (fun _ => 300)
    (safeE hPB5 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp, by simp, by simp [frame_zero], hPB5.setl 3 le_rfl hB0, ?_,
      by simp [hμ5], by simp [hμ5], by simp [hμ5], hs5, fun e he => ?_⟩
    · show μ5 4 = _
      rw [hs5.hdr (a := 4) (by simp) (by norm_num)]; exact hstd.2
    · have hem : e < x.edges.length := by omega
      obtain ⟨l6, l7, l8, l9⟩ := hlo e hem
      obtain ⟨u1, u2, u3⟩ := xu_lo x e hem
      have f : ∀ r, ar c.m μ5 r e = ar c.m μ r e := fun r => by
        simp only [hμ5, ar_update_hdr (show 7 < 7 * c.m + 200 by omega),
          ar_update_hdr (show 6 < 7 * c.m + 200 by omega), ar_update_hdr (show 5 < 7 * c.m + 200 by omega)]
      refine ⟨by rw [f, l6, u1], by rw [f, l7, u2], by rw [f, l8, u3], ?_⟩
      rw [f, l9, if_pos (xp_lo x e hem)]
  · intro j σ' _ _ hI
    exact ⟨hI.1, trivial, by simp [hI.2.1]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro u σ' _ hu hI
    obtain ⟨h3, h1, h2, h0, hPB, h4, g5, g6, g7, hsame, hslot⟩ := hI
    have huB : (u : ℤ) ≤ c.B := by push_cast; omega
    have hm' : ∀ v, ar c.m σ'.mem 5 v = ar c.m μ 5 v := fun v => by
      rw [hsame.arr (by simp) (by simp) (by norm_num) (by simp) v]
    set e0 := c.m + 2 * u with he0
    refine Ends.seq' 8 292 (E_setv hPB rfl (show (addE (V 2) (mulE (C 2) (V 3))).val σ' = (e0 : ℤ) by
      simp [h2, h3, he0]) (by decide) ?_) (by omega)
    have hPB1 := hPB.setl 4 (v := (e0 : ℤ)) (by positivity) (by push_cast; omega)
    open Classical in
    set fr : ℤ := if isFree x u then 1 else 0 with hfr
    have hfr01 : 0 ≤ fr ∧ fr ≤ 1 := by rw [hfr]; split_ifs <;> norm_num
    have hfrE : fr = 1 ↔ isFree x u := by rw [hfr]; split_ifs with h <;> simp [h]
    refine Ends.seq' 30 262 (Ends.mono' (E_ite 16 hPB1 rfl
      (Q := fun σ'' => σ'' = ⟨Function.update (Function.update σ'.loc 4 (e0 : ℤ)) 5 fr, σ'.mem⟩)
      (fun hc => E_setv hPB1 rfl (show (C 1).val _ = fr by
        have : isFree x u := by
          rw [← (hmate u hu).1, ← hm' u]
          simpa [Cond.Holds, val_rdE2 (l := Function.update σ'.loc 4 (e0 : ℤ)) h4 5 (V 3) u (by simp [h3])] using hc
        simp [hfr, this]) (by decide) rfl)
      (fun hc => E_setv hPB1 rfl (show (C 0).val _ = fr by
        have : ¬ isFree x u := by
          rw [← (hmate u hu).1, ← hm' u]
          simpa [Cond.Holds, val_rdE2 (l := Function.update σ'.loc 4 (e0 : ℤ)) h4 5 (V 3) u (by simp [h3])] using hc
        simp [hfr, this]) (by decide) rfl) (by decide)) le_rfl (fun σ'' h => ?_)) (by omega)
    subst h
    have hPB2 := hPB1.setl 5 (v := fr) hfr01.1 (by omega)
    have h4' : ∀ (μ' : ℕ → ℤ) r i v, μ' 4 = BASE c.m →
        Function.update μ' (cell c.m r i) v 4 = BASE c.m :=
      fun μ' r i v h => by rw [upd_cell_hdr (by norm_num)]; exact h
    have he0B : ((e0 + 1 : ℕ) : ℤ) ≤ c.B := by push_cast; omega
    have he0B' : ((e0 : ℕ) : ℤ) ≤ c.B := by push_cast; omega
    refine Ends.seq' 20 242 (E_wrw (by norm_num) hPB2 h4 rfl rfl (by simp) he0B'
      (show (mulE (C 2) (V 1)).val _ = 2 * (n0 x : ℤ) by simp [h1]) (by positivity) (by omega)
      (by decide) ?_) (by omega)
    intro hPB3 h43
    refine Ends.seq' 20 222 (E_wrw (by norm_num) hPB3 h43 rfl rfl (by simp) he0B'
      (show (addE (V 1) (V 3)).val _ = (n0 x : ℤ) + u by simp [h1, h3]) (by positivity) (by omega)
      (by decide) ?_) (by omega)
    intro hPB4 h44
    refine Ends.seq' 20 202 (E_wrw (by norm_num) hPB4 h44 rfl rfl
      (by simp) he0B' (show (C 0).val _ = 0 by simp) le_rfl hB0 (by decide) ?_) (by omega)
    intro hPB5 h45
    refine Ends.seq' 20 182 (E_wrw (by norm_num) hPB5 h45
      rfl rfl (by simp) he0B' (show (V 5).val _ = fr by simp) hfr01.1 (by omega) (by decide) ?_)
      (by omega)
    intro hPB6 h46
    refine Ends.seq' 20 162 (E_wrw (by norm_num) hPB6 h46 rfl rfl (by simp) he0B
      (show (addE (V 1) (V 3)).val _ = (n0 x : ℤ) + u by simp [h1, h3]) (by positivity) (by omega)
      (by decide) ?_) (by omega)
    intro hPB7 h47
    refine Ends.seq' 20 142 (E_wrw (by norm_num) hPB7 h47 rfl rfl (by simp) he0B
      (show (V 3).val _ = (u : ℤ) by simp [h3]) (by positivity) (by omega) (by decide) ?_) (by omega)
    intro hPB8 h48
    refine Ends.seq' 20 122 (E_wrw (by norm_num) hPB8 h48 rfl rfl
      (by simp) he0B (show (C 1).val _ = 1 by simp) (by norm_num) (by omega) (by decide) ?_)
      (by omega)
    intro hPB9 h49
    refine E_wrw (by norm_num) hPB9 h49 rfl rfl
      (by simp) he0B (show (V 5).val _ = fr by simp) hfr01.1 (by omega) (by decide) ?_
    intro hPB10 h410
    dsimp only
    refine ⟨by simp [h3], ?_⟩
    refine ⟨by simp, by simp [h1], by simp [h2], by simp [h0],
      hPB10.setl 3 (by positivity) (by push_cast; omega),
      h410, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [upd_cell_hdr (show 5 < 200 by norm_num)]; exact g5
    · simp only [upd_cell_hdr (show 6 < 200 by norm_num)]; exact g6
    · simp only [upd_cell_hdr (show 7 < 200 by norm_num)]; exact g7
    · exact hsame.trans ((Same.store_arr (by simp) _ _).trans ((Same.store_arr (by simp) _ _).trans
        ((Same.store_arr (by simp) _ _).trans ((Same.store_arr (by simp) _ _).trans
        ((Same.store_arr (by simp) _ _).trans ((Same.store_arr (by simp) _ _).trans
        ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _))))))))
    · intro e he
      have hxp : ∀ r, r < 2 → ((open Classical in if xp x (x.edges.length + 2 * u + r) then (1 : ℤ) else 0) = fr) := by
        intro r hr
        by_cases hf : isFree x u
        · rw [if_pos ((xp_hi x u r hr hu).mpr hf)]; simp [hfr, hf]
        · rw [if_neg (fun h => hf ((xp_hi x u r hr hu).mp h))]; simp [hfr, hf]
      have hne01 : ¬ (e0 = e0 + 1) := by omega
      by_cases hlt : e < e0
      · have hne0 : e ≠ e0 := by omega
        have hne1 : e ≠ e0 + 1 := by omega
        refine (hslot e hlt).frame ?_ ?_ ?_ ?_ <;>
        simp (disch := decide) only [ar_upd, hne0, hne1, and_false, if_false]
      · by_cases he0 : e = e0
        · subst he0
          obtain ⟨u1, u2, u3⟩ := xu_hi x u 0 (by norm_num)
          rw [Nat.add_zero, ← hm] at u1 u2 u3
          have := hxp 0 (by norm_num)
          rw [Nat.add_zero, ← hm] at this
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp (disch := decide) only [ar_upd, he0B, and_true, and_false, if_true, if_false,
            show c.m + 2 * u ≠ c.m + 2 * u + 1 by omega, hne01, true_and]
          · rw [u1]; simp
          · rw [u2]; simp
          · rw [u3]; simp
          · rw [← this]
        · have he1 : e = e0 + 1 := by omega
          subst he1
          obtain ⟨u1, u2, u3⟩ := xu_hi x u 1 (by norm_num)
          rw [← hm] at u1 u2 u3
          have := hxp 1 (by norm_num)
          rw [← hm] at this
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp (disch := decide) only [ar_upd, and_true, and_false, if_true, if_false, true_and]
          · rw [u1]; simp
          · rw [u2]; simp
          · rw [u3]; simp
          · rw [← this]
  · intro σ' hI
    obtain ⟨_, _, _, h0, hPB, h4, g5, g6, g7, hsame, hslot⟩ := hI
    refine ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], g5, g6, g7,
      fun e he => hslot e (by simp [mE] at he; omega), hsame⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
theorem mE_le {n : ℕ} (x : AugInstance n) : mE x ≤ 5 * x.edges.length := by
  have := n0_le x; unfold mE; omega
theorem upd4 {c : Ctx} {μ : ℕ → ℤ} (h : μ 4 = BASE c.m) (r i : ℕ) (v : ℤ) :
    Function.update μ (cell c.m r i) v 4 = BASE c.m := by
  rw [upd_cell_hdr (by norm_num)]; exact h
def body16 : Stmt :=
  forL 1 (C 0) (hdE 7) <|
    .ite (.eq (rdE 9 (V 1)) (C 1))
      (.seq (.set 2 (rdE 6 (V 1))) <|
       .seq (.set 3 (rdE 7 (V 1))) <|
       .seq (wr 10 (V 2) (addE (rdE 10 (V 2)) (C 1))) <|
       .ite (.eq (V 2) (V 3)) .skip (wr 10 (V 3) (addE (rdE 10 (V 3)) (C 1))))
      .skip
def I16 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    Same c [] [10] (fun _ => False) μ0 σ.mem ∧ ∀ i, ar c.m σ.mem 10 i = cnt x i j
theorem spec16 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program) :
    SpecP c P 0 body16 []
      (fun μ => μ 7 = mE x ∧ (∀ e < mE x, SlotOK c x μ e) ∧ ∀ i, ar c.m μ 10 i = 0)
      (fun _ => 2000 * (c.m + 1))
      (fun μ μ' _ => (∀ i, ar c.m μ' 10 i = deg x i) ∧
        Same c [] [10] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨c7, hslot, hz⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hmE := mE_le x
  have hn0 := n0_le x
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body16
  refine Ends.forL' 0 (mE x) (Nat.zero_le _) (I16 c x μ) (fun _ => 150)
    (safeE hPB0 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [frame_zero], hPB0.setl 1 le_rfl hB0, hstd.2, Same.refl _ _ _ _ _,
      fun i => ?_⟩
    rw [hz i]; simp [cnt, Lst]
  · intro j σ' _ _ hI
    obtain ⟨h1, _, hPB, _, hsame, _⟩ := hI
    refine ⟨h1, safeE hPB rfl, ?_⟩
    rw [val_hdE, hsame.hdr (by simp) (by norm_num), c7]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h1, h0, hPB, h4, hsame, hdeg⟩ := hI
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have sl : SlotOK c x σ'.mem j := by
      refine (hslot j hj).frame ?_ ?_ ?_ ?_ <;>
      exact hsame.arr (by simp) (by simp) (by norm_num) (by simp) j
    obtain ⟨s6, s7, _, s9⟩ := sl
    obtain ⟨la, lb⟩ := xuv_lt x j hj
    set a := xu x j with ha
    set b := xv x j with hb
    have hcj := cnt_le x a j
    have hcj' := cnt_le x b j
    refine E_ite 130 hPB rfl ?_ ?_ (by decide)
    · intro hc
      have hxp : xp x j := by
        by_contra hn
        have : ar c.m σ'.mem 9 j = 1 := by
          simpa [Cond.Holds, val_rdE h4 9 (V 1) j (by simp [h1])] using hc
        rw [s9, if_neg hn] at this; norm_num at this
      have hinc : ∀ i, inc x i j ↔ (i = a ∨ i = b) := fun i => by
        unfold inc; rw [ha, hb]; constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rintro (h | h) <;> [exact ⟨hxp, Or.inl h.symm⟩; exact ⟨hxp, Or.inr h.symm⟩]
      refine Ends.seq' 15 115 (E_setv hPB rfl (show (rdE 6 (V 1)).val σ' = (a : ℤ) by
        rw [val_rdE h4 6 (V 1) j (by simp [h1]), s6]) (by decide) ?_) (by omega)
      have hPB1 := hPB.setl 2 (v := (a : ℤ)) (by positivity) (by omega)
      refine Ends.seq' 15 100 (E_setv hPB1 rfl (show (rdE 7 (V 1)).val _ = (b : ℤ) by
        rw [val_rdE2 h4 7 (V 1) j (by simp [h1]), s7]) (by decide) ?_) (by omega)
      have hPB2 := hPB1.setl 3 (v := (b : ℤ)) (by positivity) (by omega)
      refine Ends.seq' 30 70 (E_wrv (by norm_num) hPB2 h4 rfl rfl (show (V 2).val _ = ((a : ℕ) : ℤ) by simp) (by omega)
        (show (addE (rdE 10 (V 2)) (C 1)).val _ = (cnt x a j : ℤ) + 1 by
          simp only [val_add, val_C]
          rw [val_rdE2 h4 10 (V 2) a (by simp), hdeg]; simp) (by decide) ?_) (by omega)
      have hPB3 := hPB2.setm (cell c.m 10 a) (v := (cnt x a j : ℤ) + 1) (by positivity)
        (by push_cast; omega)
      have h43 := upd4 h4 10 a ((cnt x a j : ℤ) + 1)
      have hs3 : Same c [] [10] (fun _ => False) μ
          (Function.update σ'.mem (cell c.m 10 a) ((cnt x a j : ℤ) + 1)) :=
        hsame.trans (Same.store_arr (by simp) _ _)
      have hloc3 := hPB3.1
      refine E_ite 50 hPB3 rfl ?_ ?_ (by decide)
      · intro hc
        have hab : a = b := by
          have : (a : ℤ) = b := by simpa [Cond.Holds] using hc
          exact_mod_cast this
        refine Ends.skip' ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], hPB3.setl 1 (by positivity) (by push_cast; omega), h43,
          hs3, fun i => ?_⟩
        rw [cnt_succ, ar_upd (by norm_num) (by norm_num)]
        by_cases hia : i = a
        · simp [hia, (hinc a).mpr (Or.inl rfl)]
        · have : ¬ inc x i j := fun h => by
            rcases (hinc i).mp h with h | h
            · exact hia h
            · exact hia (h.trans hab.symm)
          simp [hia, this, hdeg]
      · intro hc
        have hab : a ≠ b := by
          intro h; apply hc; simp [Cond.Holds, h]
        refine Ends.mono' (E_wrv (T := 25) (by norm_num) hPB3 h43 rfl rfl (show (V 3).val _ = ((b : ℕ) : ℤ) by simp) (by omega)
          (show (addE (rdE 10 (V 3)) (C 1)).val _ = (cnt x b j : ℤ) + 1 by
            simp only [val_add, val_C]
            rw [val_rdE2 h43 10 (V 3) b (by simp), ar_upd (by norm_num) (by norm_num),
              if_neg (by rintro ⟨_, h⟩; exact hab h.symm), hdeg]; norm_num) (by decide) ?_) (by omega)
          (fun σ'' h => h)
        refine ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], (hPB3.setm _ (v := (cnt x b j : ℤ) + 1) (by positivity)
          (by push_cast; omega)).setl 1 (by positivity) (by push_cast; omega), upd4 h43 _ _ _,
          hs3.trans (Same.store_arr (by simp) _ _), fun i => ?_⟩
        rw [cnt_succ, ar_upd (by norm_num) (by norm_num), ar_upd (by norm_num) (by norm_num)]
        by_cases hib : i = b
        · simp [hib, (hinc b).mpr (Or.inr rfl), Ne.symm hab, hdeg]
        · by_cases hia : i = a
          · simp [hia, (hinc a).mpr (Or.inl rfl), hab]
          · have : ¬ inc x i j := fun h => by
              rcases (hinc i).mp h with h | h
              · exact hia h
              · exact hib h
            simp [hia, hib, this, hdeg]
    · intro hc
      have hxp : ¬ xp x j := by
        intro hp
        apply hc
        have : ar c.m σ'.mem 9 j = 1 := by rw [s9, if_pos hp]
        simp [Cond.Holds, val_rdE h4 9 (V 1) j (by simp [h1]), this]
      refine Ends.skip' ⟨h1, ?_⟩
      refine ⟨by simp, by simp [h0], hPB.setl 1 (by positivity) (by push_cast; omega), h4, hsame,
        fun i => ?_⟩
      rw [cnt_succ, if_neg (fun h => hxp h.1), hdeg]; simp
  · intro σ' hI
    obtain ⟨_, h0, hPB, h4, hsame, hdeg⟩ := hI
    exact ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], fun i => hdeg i, hsame⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
def body17 : Stmt :=
  .seq (.set 1 (C 0)) <|
  forL 2 (C 0) (hdE 6) <|
    .seq (wr 11 (V 2) (V 1)) <|
    .seq (wr 13 (V 2) (V 1)) <|
    .set 1 (addE (V 1) (rdE 10 (V 2)))
def I17 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 2 = i ∧ σ.loc 1 = S x i ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    Same c [] [11, 13] (fun _ => False) μ0 σ.mem ∧
    ∀ i' < i, ar c.m σ.mem 11 i' = S x i' ∧ ar c.m σ.mem 13 i' = S x i'
theorem spec17 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program) :
    SpecP c P 0 body17 []
      (fun μ => μ 6 = 2 * n0 x + 1 ∧ ∀ i, ar c.m μ 10 i = deg x i)
      (fun _ => 1000 * (c.m + 1))
      (fun μ μ' _ => (∀ i < 2 * n0 x + 1, ar c.m μ' 11 i = S x i ∧ ar c.m μ' 13 i = S x i) ∧
        Same c [] [11, 13] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨c6, hdeg⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hmE := mE_le x
  have hn0 := n0_le x
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body17
  refine Ends.seq' 2 (1000 * (c.m + 1) - 2) (E_setv hPB0 rfl (show (C 0).val _ = 0 by simp)
    (by decide) ?_) (by omega)
  have hPB1 := hPB0.setl 1 (v := 0) le_rfl hB0
  refine Ends.forL' 0 (2 * n0 x + 1) (Nat.zero_le _) (I17 c x μ) (fun _ => 50)
    (safeE hPB1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [S], by simp [frame_zero], hPB1.setl 2 le_rfl hB0, hstd.2,
      Same.refl _ _ _ _ _, fun i' hi' => absurd hi' (Nat.not_lt_zero _)⟩
  · intro j σ' _ _ hI
    obtain ⟨h2, _, _, hPB, _, hsame, _⟩ := hI
    refine ⟨h2, safeE hPB rfl, ?_⟩
    rw [val_hdE, hsame.hdr (by simp) (by norm_num), c6]; push_cast; ring
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro i σ' _ hi hI
    obtain ⟨h2, h1, h0, hPB, h4, hsame, hdone⟩ := hI
    have hiB : (i : ℤ) ≤ c.B := by push_cast; omega
    have hSi := S_le x i
    have hSi' := S_le x (i + 1)
    refine Ends.seq' 15 35 (E_wrv (by norm_num) hPB h4 rfl rfl (by simp [h2]) hiB
      (show (V 1).val _ = (S x i : ℤ) by simp [h1]) (by decide) ?_) (by omega)
    have hPB1 := hPB.setm (cell c.m 11 i) (v := (S x i : ℤ)) (by positivity) (by push_cast; omega)
    refine Ends.seq' 15 20 (E_wrv (by norm_num) hPB1 (upd4 h4 _ _ _) rfl rfl (by simp [h2]) hiB
      (show (V 1).val _ = (S x i : ℤ) by simp [h1]) (by decide) ?_) (by omega)
    have hPB2 := hPB1.setm (cell c.m 13 i) (v := (S x i : ℤ)) (by positivity) (by push_cast; omega)
    have h42 := upd4 (upd4 h4 11 i (S x i : ℤ)) 13 i (S x i : ℤ)
    refine E_setv hPB2 rfl (show (addE (V 1) (rdE 10 (V 2))).val _ = (S x (i + 1) : ℤ) by
      simp only [val_add, val_V]
      rw [val_rdE2 h42 10 (V 2) i (by simp [h2]), ar_upd (by norm_num) (by norm_num),
        ar_upd (by norm_num) (by norm_num), if_neg (by omega), if_neg (by omega),
        hsame.arr (by simp) (by simp) (by norm_num) (by simp), hdeg, S_succ]
      simp [h1]) (by decide) ?_
    refine ⟨by simp [h2], ?_⟩
    refine ⟨by simp, by simp, by simp [h0], (hPB2.setl 1 (by positivity)
      (by push_cast; omega)).setl 2 (by positivity) (by push_cast; omega), h42,
      hsame.trans ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _)),
      fun i' hi' => ?_⟩
    simp only [ar_upd (show 13 < 64 by norm_num) (show 11 < 64 by norm_num),
      ar_upd (show 13 < 64 by norm_num) (show 13 < 64 by norm_num),
      ar_upd (show 11 < 64 by norm_num) (show 11 < 64 by norm_num),
      ar_upd (show 11 < 64 by norm_num) (show 13 < 64 by norm_num)]
    by_cases hii : i' = i
    · subst hii; simp
    · simp [hii, hdone i' (by omega)]
  · intro σ' hI
    obtain ⟨_, _, h0, hPB, h4, hsame, hdone⟩ := hI
    exact ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], hdone, hsame⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def FIL {n : ℕ} (m : ℕ) (x : AugInstance n) (N : ℕ) (L : ℕ → List ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ i < N, ar m μ 13 i = ((S x i + (L i).length : ℕ) : ℤ) ∧
    ∀ k (hk : k < (L i).length), ar m μ 12 (S x i + k) = (((L i)[k] : ℕ) : ℤ)
theorem FIL.congr {n m N : ℕ} {x : AugInstance n} {L L' : ℕ → List ℕ} {μ : ℕ → ℤ}
    (h : FIL m x N L μ) (hL : ∀ i < N, L i = L' i) : FIL m x N L' μ := by
  intro i hi; rw [← hL i hi]; exact h i hi
theorem S_disj {n : ℕ} (x : AugInstance n) {i a k l : ℕ} (hia : i ≠ a) (hk : k < deg x i)
    (hl : l < deg x a) : S x i + k ≠ S x a + l := by
  rcases Nat.lt_or_gt_of_ne hia with h | h
  · have := S_mono x (show i + 1 ≤ a by omega); rw [S_succ] at this; omega
  · have := S_mono x (show a + 1 ≤ i by omega); rw [S_succ] at this; omega
theorem push {n m N : ℕ} {x : AugInstance n} {L : ℕ → List ℕ} {μ : ℕ → ℤ} (hP : FIL m x N L μ)
    (hL : ∀ i < N, (L i).length ≤ deg x i) {a : ℕ} (hla : (L a).length < deg x a) (j : ℕ) :
    FIL m x N (Function.update L a (L a ++ [j]))
      (Function.update (Function.update μ (cell m 12 (S x a + (L a).length)) (j : ℤ)) (cell m 13 a)
        (((S x a + (L a).length : ℕ) : ℤ) + 1)) := by
  intro i hi
  by_cases hia : i = a
  · subst hia
    simp only [Function.update_self, List.length_append, List.length_singleton]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [ar_upd (by norm_num) (by norm_num), if_pos ⟨rfl, rfl⟩]; push_cast; ring
    · rw [ar_upd (by norm_num) (by norm_num), if_neg (by omega), ar_upd (by norm_num) (by norm_num)]
      by_cases hk' : k = (L i).length
      · subst hk'; simp
      · rw [if_neg (by omega), (hP i hi).2 k (by omega), List.getElem_append_left]
  · simp only [Function.update_of_ne hia]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [ar_upd (by norm_num) (by norm_num), if_neg (by omega),
        ar_upd (by norm_num) (by norm_num), if_neg (by omega)]
      exact (hP i hi).1
    · have hne := S_disj x hia (show k < deg x i by have := hL i hi; omega) hla
      rw [ar_upd (by norm_num) (by norm_num), if_neg (by omega),
        ar_upd (by norm_num) (by norm_num), if_neg (by omega)]
      exact (hP i hi).2 k hk
def body18 : Stmt :=
  forL 1 (C 0) (hdE 7) <|
    .ite (.eq (rdE 9 (V 1)) (C 1))
      (.seq (.set 2 (rdE 6 (V 1))) <|
       .seq (.set 3 (rdE 7 (V 1))) <|
       .seq (.set 4 (rdE 13 (V 2))) <|
       .seq (wr 12 (V 4) (V 1)) <|
       .seq (wr 13 (V 2) (addE (V 4) (C 1))) <|
       .ite (.eq (V 2) (V 3)) .skip
         (.seq (.set 4 (rdE 13 (V 3))) <|
          .seq (wr 12 (V 4) (V 1)) <|
          wr 13 (V 3) (addE (V 4) (C 1))))
      .skip
def I18 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    Same c [] [12, 13] (fun _ => False) μ0 σ.mem ∧ FIL c.m x (2 * n0 x + 1) (fun i => Lst x i j) σ.mem
open Classical in
theorem Lst_succ' {n : ℕ} (x : AugInstance n) (i j : ℕ) (h : inc x i j) :
    Lst x i (j + 1) = Lst x i j ++ [j] := by rw [Lst_succ, if_pos h]
theorem Lst_succ_not {n : ℕ} (x : AugInstance n) (i j : ℕ) (h : ¬ inc x i j) :
    Lst x i (j + 1) = Lst x i j := by
  classical
  rw [Lst_succ]; simp [h]
theorem spec18 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program) :
    SpecP c P 0 body18 []
      (fun μ => μ 7 = mE x ∧ (∀ e < mE x, SlotOK c x μ e) ∧ ∀ i < 2 * n0 x + 1, ar c.m μ 13 i = S x i)
      (fun _ => 3000 * (c.m + 1))
      (fun μ μ' _ => FIL c.m x (2 * n0 x + 1) (fun i => Lst x i (mE x)) μ' ∧
        Same c [] [12, 13] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨c7, hslot, hpos⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hmE := mE_le x
  have hn0 := n0_le x
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body18
  refine Ends.forL' 0 (mE x) (Nat.zero_le _) (I18 c x μ) (fun _ => 300)
    (safeE hPB0 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [frame_zero], hPB0.setl 1 le_rfl hB0, hstd.2, Same.refl _ _ _ _ _,
      fun i hi => ⟨by rw [hpos i hi]; simp [Lst], fun k hk => absurd hk (by simp [Lst])⟩⟩
  · intro j σ' _ _ hI
    obtain ⟨h1, _, hPB, _, hsame, _⟩ := hI
    refine ⟨h1, safeE hPB rfl, ?_⟩
    rw [val_hdE, hsame.hdr (by simp) (by norm_num), c7]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h1, h0, hPB, h4, hsame, hfil⟩ := hI
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have sl : SlotOK c x σ'.mem j := by
      refine (hslot j hj).frame ?_ ?_ ?_ ?_ <;>
      exact hsame.arr (by simp) (by simp) (by norm_num) (by simp) j
    obtain ⟨s6, s7, _, s9⟩ := sl
    obtain ⟨la, lb⟩ := xuv_lt x j hj
    set a := xu x j with ha
    set b := xv x j with hb
    have hL0 : ∀ i < 2 * n0 x + 1, (Lst x i j).length ≤ deg x i :=
      fun i _ => cnt_le_deg x i (by omega)
    have hSN := S_le x (2 * n0 x + 1)
    have hSa := S_mono x (show a + 1 ≤ 2 * n0 x + 1 by omega)
    have hSb := S_mono x (show b + 1 ≤ 2 * n0 x + 1 by omega)
    rw [S_succ] at hSa hSb
    refine E_ite 280 hPB rfl ?_ ?_ (by decide)
    · intro hc
      have hxp : xp x j := by
        by_contra hn
        have : ar c.m σ'.mem 9 j = 1 := by
          simpa [Cond.Holds, val_rdE h4 9 (V 1) j (by simp [h1])] using hc
        rw [s9, if_neg hn] at this; norm_num at this
      have hinc : ∀ i, inc x i j ↔ (i = a ∨ i = b) := fun i => by
        unfold inc; rw [ha, hb]; constructor
        · rintro ⟨_, h | h⟩ <;> [exact Or.inl h.symm; exact Or.inr h.symm]
        · rintro (h | h) <;> [exact ⟨hxp, Or.inl h.symm⟩; exact ⟨hxp, Or.inr h.symm⟩]
      have hla : (Lst x a j).length < deg x a := cnt_lt_deg x hj ((hinc a).mpr (Or.inl rfl))
      have hlb : (Lst x b j).length < deg x b := cnt_lt_deg x hj ((hinc b).mpr (Or.inr rfl))
      refine Ends.seq' 15 220 (E_setv hPB rfl (show (rdE 6 (V 1)).val σ' = (a : ℤ) by
        rw [val_rdE h4 6 (V 1) j (by simp [h1]), s6]) (by decide) ?_) (by omega)
      have hPB1 := hPB.setl 2 (v := (a : ℤ)) (by positivity) (by omega)
      refine Ends.seq' 15 205 (E_setv hPB1 rfl (show (rdE 7 (V 1)).val _ = (b : ℤ) by
        rw [val_rdE2 h4 7 (V 1) j (by simp [h1]), s7]) (by decide) ?_) (by omega)
      have hPB2 := hPB1.setl 3 (v := (b : ℤ)) (by positivity) (by omega)
      set pa := S x a + (Lst x a j).length with hpa
      refine Ends.seq' 15 190 (E_setv hPB2 rfl (show (rdE 13 (V 2)).val _ = (pa : ℤ) by
        rw [val_rdE2 h4 13 (V 2) a (by simp), (hfil a la).1]) (by decide) ?_) (by omega)
      have hPB3 := hPB2.setl 4 (v := (pa : ℤ)) (by positivity) (by push_cast; omega)
      refine Ends.seq' 15 175 (E_wrv (by norm_num) hPB3 h4 rfl rfl (show (V 4).val _ = ((pa : ℕ) : ℤ) by simp) (by push_cast; omega)
        (show (V 1).val _ = (j : ℤ) by simp [h1]) (by decide) ?_) (by omega)
      have hPB4 := hPB3.setm (cell c.m 12 pa) (v := (j : ℤ)) (by positivity) (by omega)
      refine Ends.seq' 15 160 (E_wrv (by norm_num) hPB4 (upd4 h4 _ _ _) rfl rfl (show (V 2).val _ = ((a : ℕ) : ℤ) by simp)
        (by push_cast; omega) (show (addE (V 4) (C 1)).val _ = (pa : ℤ) + 1 by simp) (by decide) ?_)
        (by omega)
      have hPB5 := hPB4.setm (cell c.m 13 a) (v := (pa : ℤ) + 1) (by positivity) (by push_cast; omega)
      have h45 := upd4 (upd4 h4 12 pa (j : ℤ)) 13 a ((pa : ℤ) + 1)
      have hfil1 := push hfil hL0 hla j
      have hs5 : Same c [] [12, 13] (fun _ => False) μ (Function.update (Function.update σ'.mem
          (cell c.m 12 pa) (j : ℤ)) (cell c.m 13 a) ((pa : ℤ) + 1)) :=
        hsame.trans ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _))
      refine E_ite 150 hPB5 rfl ?_ ?_ (by decide)
      · intro hc
        have hab : a = b := by
          have : (a : ℤ) = b := by simpa [Cond.Holds] using hc
          exact_mod_cast this
        refine Ends.skip' ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], hPB5.setl 1 (by positivity) (by push_cast; omega), h45,
          hs5, hfil1.congr fun i hi => ?_⟩
        by_cases hia : i = a
        · rw [hia]; simp [Lst_succ' x a j ((hinc a).mpr (Or.inl rfl))]
        · rw [Function.update_of_ne hia, Lst_succ_not x i j (fun h => by
            rcases (hinc i).mp h with h | h
            · exact hia h
            · exact hia (h.trans hab.symm))]
      · intro hc
        have hab : a ≠ b := by
          intro h; apply hc; simp [Cond.Holds, h]
        have hL1 : ∀ i < 2 * n0 x + 1,
            ((Function.update (fun i => Lst x i j) a (Lst x a j ++ [j])) i).length ≤ deg x i := by
          intro i hi
          by_cases hia : i = a
          · subst hia; simp; omega
          · rw [Function.update_of_ne hia]; exact hL0 i hi
        have hlb' : ((Function.update (fun i => Lst x i j) a (Lst x a j ++ [j])) b).length <
            deg x b := by rw [Function.update_of_ne (Ne.symm hab)]; exact hlb
        have hfil2 := push hfil1 hL1 hlb' j
        set pb := S x b + ((Function.update (fun i => Lst x i j) a (Lst x a j ++ [j])) b).length
          with hpb
        have hpb' : pb = S x b + (Lst x b j).length := by
          rw [hpb, Function.update_of_ne (Ne.symm hab)]
        refine Ends.seq' 15 130 (E_setv hPB5 rfl (show (rdE 13 (V 3)).val _ = (pb : ℤ) by
          rw [val_rdE2 h45 13 (V 3) b (by simp), (hfil1 b lb).1]) (by decide) ?_) (by omega)
        have hPB6 := hPB5.setl 4 (v := (pb : ℤ)) (by positivity) (by rw [hpb']; push_cast; omega)
        refine Ends.seq' 15 115 (E_wrv (by norm_num) hPB6 h45 rfl rfl (show (V 4).val _ = ((pb : ℕ) : ℤ) by simp)
          (by rw [hpb']; push_cast; omega)
          (show (V 1).val _ = (j : ℤ) by simp [h1]) (by decide) ?_) (by omega)
        have hPB7 := hPB6.setm (cell c.m 12 pb) (v := (j : ℤ)) (by positivity) (by omega)
        refine Ends.mono' (E_wrv (T := 25) (by norm_num) hPB7 (upd4 h45 _ _ _) rfl rfl (show (V 3).val _ = ((b : ℕ) : ℤ) by simp)
          (by push_cast; omega) (show (addE (V 4) (C 1)).val _ = (pb : ℤ) + 1 by simp) (by decide) ?_)
          (by omega) (fun σ'' h => h)
        have hPB8 := hPB7.setm (cell c.m 13 b) (v := (pb : ℤ) + 1) (by positivity)
          (by rw [hpb']; push_cast; omega)
        refine ⟨by simp [h1], ?_⟩
        refine ⟨by simp, by simp [h0], hPB8.setl 1 (by positivity) (by push_cast; omega),
          upd4 (upd4 h45 _ _ _) _ _ _,
          hs5.trans ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _)),
          hfil2.congr fun i hi => ?_⟩
        by_cases hib : i = b
        · rw [hib]
          simp [Function.update_of_ne (Ne.symm hab), Lst_succ' x b j ((hinc b).mpr (Or.inr rfl))]
        · rw [Function.update_of_ne hib]
          by_cases hia : i = a
          · rw [hia]; simp [Lst_succ' x a j ((hinc a).mpr (Or.inl rfl))]
          · rw [Function.update_of_ne hia, Lst_succ_not x i j (fun h => by
              rcases (hinc i).mp h with h | h
              · exact hia h
              · exact hib h)]
    · intro hc
      have hxp : ¬ xp x j := by
        intro hp
        apply hc
        have : ar c.m σ'.mem 9 j = 1 := by rw [s9, if_pos hp]
        simp [Cond.Holds, val_rdE h4 9 (V 1) j (by simp [h1]), this]
      refine Ends.skip' ⟨h1, ?_⟩
      refine ⟨by simp, by simp [h0], hPB.setl 1 (by positivity) (by push_cast; omega), h4, hsame,
        hfil.congr fun i _ => ?_⟩
      rw [Lst_succ_not x i j (fun h => hxp h.1)]
  · intro σ' hI
    obtain ⟨_, h0, hPB, h4, hsame, hfil⟩ := hI
    exact ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], hfil, hsame⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def body10 : Stmt :=
  .seq (.call 11 [C 0] 1) <|
  .seq (.call 12 [C 0] 1) <|
  .seq (.call 14 [C 0] 1) <|
  .seq (.call 15 [C 0] 1) <|
  .seq (.call 16 [C 0] 1) <|
  .seq (.call 17 [C 0] 1) <|
  .call 18 [C 0] 1
def bodies : List (ℕ × Stmt) :=
  [(10, body10), (11, body11), (12, body12), (13, body13), (14, body14), (15, body15),
   (16, body16), (17, body17), (18, body18)]
theorem bodies_range : InRange bodies 10 20 := by
  intro p hp
  simp only [bodies, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem initMem_arr (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (r i : ℕ) :
    ar c.m (initMem x) r i = 0 := by
  unfold ar; apply initMem_big
  have := @cell_ge c.m r i; omega
theorem spec10 (c : Ctx) (P : Program) (x : AugInstance c.n) (hV : x.Valid)
    (hm : c.m = x.edges.length) (hP : HasBodies P bodies) :
    SpecP0 c P 8 body10 [] (fun μ => μ = initMem x) (fun _ => 10000 * (c.m + 1))
      (fun _ μ' _ => Std c μ' ∧ St1 c x μ') := by
  have hp : ∀ k b, (k, b) ∈ bodies → P[k]? = some b := fun k b h => hP (k, b) h
  have hp11 := hp 11 body11 (by simp [bodies])
  have hp12 := hp 12 body12 (by simp [bodies])
  have hp13 := hp 13 body13 (by simp [bodies])
  have hp14 := hp 14 body14 (by simp [bodies])
  have hp15 := hp 15 body15 (by simp [bodies])
  have hp16 := hp 16 body16 (by simp [bodies])
  have hp17 := hp 17 body17 (by simp [bodies])
  have hp18 := hp 18 body18 (by simp [bodies])
  intro _ d μ hd hMB hpre
  subst hpre
  beta_reduce
  have hB0 := c.B_nonneg
  have hz : ∀ r i, ar c.m (initMem x) r i = 0 := initMem_arr c x hm
  unfold body10
  refine Ends.seq' (100 * (c.m + 1) + 3) (10000 * (c.m + 1) - (100 * (c.m + 1) + 3))
    (SpecP0.call (spec11 c x hm P) hp11 (by omega) (by omega) (by simp) (by simp) (by simp) hMB rfl ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ1 r1 hMB1 _ _ ⟨hcopy, hs1⟩
  dsimp only at hs1
  have hstd1 : Std c μ1 := ⟨hMB1, hcopy.2.2.1⟩
  refine Ends.seq' (300 * (c.m + 1) + 3) (10000 * (c.m + 1) - (400 * (c.m + 1) + 6))
    ((spec12 c x hm P hp13).call hp12 (by omega) (by omega) (by simp) (by simp) (by simp) hstd1
      ⟨hcopy, fun i => by rw [hs1.arr (by simp) (by simp) (by norm_num) (by simp), hz]⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ2 r2 hstd2 _ _ ⟨hrel, hs2⟩
  dsimp only at hs2
  have e2 : ∀ r, r < 64 → r ≠ 3 → r ≠ 4 → ∀ i, ar c.m μ2 r i = ar c.m μ1 r i := fun r hr h3 h4 i =>
    hs2.arr (by simp) (by simp) hr (by simp [h3, h4]) i
  refine Ends.seq' (300 * (c.m + 1) + 3) (10000 * (c.m + 1) - (700 * (c.m + 1) + 9))
    ((spec14 c x hV hm P).call hp14 (by omega) (by omega) (by simp) (by simp) (by simp) hstd2
      ⟨(hs2.hdr (a := 3) (by simp) (by norm_num)).trans hcopy.2.1,
       fun j => (hcopy.2.2.2 j).frame (e2 0 (by norm_num) (by norm_num) (by norm_num) j)
         (e2 1 (by norm_num) (by norm_num) (by norm_num) j)
         (e2 2 (by norm_num) (by norm_num) (by norm_num) j),
       hrel,
       fun i => by rw [e2 5 (by norm_num) (by norm_num) (by norm_num),
         hs1.arr (by simp) (by simp) (by norm_num) (by simp), hz]⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ3 r3 hstd3 _ _ ⟨hmi, hlo, hs3⟩
  dsimp only at hs3
  have e3 : ∀ r, r < 64 → (r < 5 ∨ 9 < r) → ∀ i, ar c.m μ3 r i = ar c.m μ2 r i := fun r hr h i =>
    hs3.arr (by simp) (by simp) hr (by simp; omega) i
  have hmate := mate_fin hV hmi
  refine Ends.seq' (1000 * (c.m + 1) + 3) (10000 * (c.m + 1) - (1700 * (c.m + 1) + 12))
    ((spec15 c x hm P).call hp15 (by omega) (by omega) (by simp) (by simp) (by simp) hstd3
      ⟨((hs3.hdr (a := 3) (by simp) (by norm_num)).trans (hs2.hdr (a := 3) (by simp) (by norm_num))).trans hcopy.2.1,
       (hs3.hdr (a := 16) (by simp) (by norm_num)).trans hrel.1,
       hmate, hlo⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ4 r4 hstd4 _ _ ⟨g5, g6, g7, hslot, hs4⟩
  dsimp only at hs4
  have e4 : ∀ r, r < 64 → (r < 6 ∨ 9 < r) → ∀ i, ar c.m μ4 r i = ar c.m μ3 r i := fun r hr h i =>
    hs4.arr (by simp) (by simp) hr (by simp; omega) i
  refine Ends.seq' (2000 * (c.m + 1) + 3) (10000 * (c.m + 1) - (3700 * (c.m + 1) + 15))
    ((spec16 c x hm P).call hp16 (by omega) (by omega) (by simp) (by simp) (by simp) hstd4
      ⟨g7, hslot, fun i => by
        rw [e4 10 (by norm_num) (by norm_num), e3 10 (by norm_num) (by norm_num),
          e2 10 (by norm_num) (by norm_num) (by norm_num),
          hs1.arr (by simp) (by simp) (by norm_num) (by simp), hz]⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ5 r5 hstd5 _ _ ⟨hdeg, hs5⟩
  dsimp only at hs5
  refine Ends.seq' (1000 * (c.m + 1) + 3) (10000 * (c.m + 1) - (4700 * (c.m + 1) + 18))
    ((spec17 c x hm P).call hp17 (by omega) (by omega) (by simp) (by simp) (by simp) hstd5
      ⟨(hs5.hdr (a := 6) (by simp) (by norm_num)).trans g6, hdeg⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega)
  intro μ6 r6 hstd6 _ _ ⟨hstart, hs6⟩
  dsimp only at hs6
  have hslot6 : ∀ e < mE x, SlotOK c x μ6 e := fun e he =>
    (hslot e he).frame
      (by rw [hs6.arr (by simp) (by simp) (by norm_num) (by simp),
        hs5.arr (by simp) (by simp) (by norm_num) (by simp)])
      (by rw [hs6.arr (by simp) (by simp) (by norm_num) (by simp),
        hs5.arr (by simp) (by simp) (by norm_num) (by simp)])
      (by rw [hs6.arr (by simp) (by simp) (by norm_num) (by simp),
        hs5.arr (by simp) (by simp) (by norm_num) (by simp)])
      (by rw [hs6.arr (by simp) (by simp) (by norm_num) (by simp),
        hs5.arr (by simp) (by simp) (by norm_num) (by simp)])
  refine Ends.mono' ((spec18 c x hm P).call (TT := 3000 * (c.m + 1) + 3) hp18 (by omega) (by omega) (by simp) (by simp)
      (by simp) hstd6
      ⟨((hs6.hdr (a := 7) (by simp) (by norm_num)).trans (hs5.hdr (a := 7) (by simp) (by norm_num))).trans g7,
       hslot6, fun i hi => (hstart i hi).2⟩ ?_
      (by beta_reduce; simp only [List.map_nil, List.sum_nil]; omega)) (by omega) (fun _ h => h)
  intro μ7 r7 hstd7 _ _ ⟨hfil, hs7⟩
  dsimp only at hs7 ⊢
  refine ⟨hstd7.1, by simp [frame_zero], by simp [frame_zero, hB0], hstd7, ?_⟩
  have H : ∀ a, a < 200 → a ≠ 5 → a ≠ 6 → a ≠ 7 → a ≠ 16 → μ7 a = μ1 a := by
    intro a ha h5 h6 h7 h16
    rw [hs7.hdr (by simp) ha, hs6.hdr (by simp) ha, hs5.hdr (by simp) ha,
      hs4.hdr (by simp [h5, h6, h7]) ha, hs3.hdr (by simp) ha, hs2.hdr (by simp [h16]) ha]
  have H4 : ∀ a, a < 200 → μ7 a = μ4 a := by
    intro a ha
    rw [hs7.hdr (by simp) ha, hs6.hdr (by simp) ha, hs5.hdr (by simp) ha]
  have A47 : ∀ r, r < 64 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → ∀ i, ar c.m μ7 r i = ar c.m μ4 r i := by
    intro r hr h10 h11 h12 h13 i
    rw [hs7.arr (by simp) (by simp) hr (by simp [h12, h13]),
      hs6.arr (by simp) (by simp) hr (by simp [h11, h13]),
      hs5.arr (by simp) (by simp) hr (by simp [h10])]
  refine ⟨by rw [H 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hcopy.1,
    by rw [H 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hcopy.2.1,
    hstd7.2, by rw [H4 5 (by norm_num)]; exact g5, by rw [H4 6 (by norm_num)]; exact g6,
    by rw [H4 7 (by norm_num)]; exact g7, ?_, ?_, ?_, ?_⟩
  · intro i hi
    show ar c.m μ7 4 i = _
    rw [A47 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      e4 4 (by norm_num) (by norm_num), e3 4 (by norm_num) (by norm_num), hrel.2.2.2 i hi, il_eq]
  · intro v hv
    show (ar c.m μ7 5 v = 0 ↔ _) ∧ ar c.m μ7 5 v ≤ _ ∧ ∀ w : ℕ, ar c.m μ7 5 v = (w : ℤ) + 1 → _
    rw [A47 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      e4 5 (by norm_num) (by norm_num)]
    exact hmate v hv
  · intro e he
    obtain ⟨s6, s7, s8, s9⟩ := hslot e he
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ar c.m μ7 6 e = _
      rw [A47 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact s6
    · show ar c.m μ7 7 e = _
      rw [A47 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact s7
    · show ar c.m μ7 8 e = _
      rw [A47 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact s8
    · show ar c.m μ7 9 e = _
      rw [A47 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact s9
  · intro i hi
    have hst : ar c.m μ7 11 i = S x i := by
      rw [hs7.arr (by simp) (by simp) (by norm_num) (by simp)]; exact (hstart i hi).1
    have hdg : ar c.m μ7 10 i = deg x i := by
      rw [hs7.arr (by simp) (by simp) (by norm_num) (by simp),
        hs6.arr (by simp) (by simp) (by norm_num) (by simp)]; exact hdeg i
    have hadj := (hfil i hi).2
    show 0 ≤ ar c.m μ7 11 i ∧ 0 ≤ ar c.m μ7 10 i ∧ ar c.m μ7 11 i + ar c.m μ7 10 i ≤ 2 * mE x ∧ _
    simp only [rADJ, rSTART, rDEG, hst, hdg, Int.toNat_natCast]
    have h1 := S_mono x (show i + 1 ≤ 2 * n0 x + 1 by omega)
    have h2 := S_le x (2 * n0 x + 1)
    rw [S_succ] at h1
    refine ⟨by positivity, by positivity, by push_cast; omega, ?_⟩
    have hl : (List.range (deg x i)).map
        (fun k => (ar c.m μ7 12 (S x i + k)).toNat) = Lst x i (mE x) := by
      apply List.ext_getElem
      · simp [deg, cnt]
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_range]
        rw [hadj k hk2, Int.toNat_natCast]
    rw [hl]
    refine ⟨Lst_nodup x i _, fun e => ?_⟩
    rw [mem_Lst]; rfl
theorem ok : S_IN bodies :=
  ⟨bodies_range, 10000, body10, by simp [bodies],
    fun c P x hV hm _ hP => spec10 c P x hV hm hP⟩
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.FIN
open ForgetAlt BergeMatching.Core
theorem eV_fin {N : ℕ} (v : Fin N) : eV N (v : ℕ) = .orig v := by
  unfold eV
  rw [dif_pos (by omega)]
  simp [extOfIdx, v.2]
theorem eV_int {N : ℕ} (v : Fin N) : eV N (((v : ℕ) : ℤ)).toNat = .orig v := by
  rw [Int.toNat_natCast]; exact eV_fin v
theorem filterMap_unOrig {n : ℕ} (x : AugInstance n) (l : List (Fin (n0 x))) :
    (l.map ExtV.orig).filterMap (unOrig x) = l.map (il x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [unOrig, ih]
theorem pc_one {V : Type} [Finite V] (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hfd : M_freeDist) (hrf : M_rootFree) (hpc : MG2.M_pcMirrorFix)
    (par : ExtV V → ExtV V) (mie : ExtV V → Sym2 (ExtV V)) (ori : ExtV V → ExtV V × ExtV V)
    (hT : IsABT G M par) (hmie : MIEChoice G M par mie)
    (hori : ∀ t, (∃ e, IsIncoming G M par t e) → mie t = s((ori t).1, (ori t).2) ∧
        ¬ InSubtree G M par t (ori t).1 ∧ InSubtree G M par t (ori t).2)
    (d : List V × List V × V × V)
    (hP : IsH0PathToU G M d.2.2.1 d.1) (hQ : IsH0PathToU G M d.2.2.2 d.2.1)
    (hPQ : List.Disjoint d.1 d.2.1) (hRes : RespectsDP par d)
    (hv : vlevelE G M s(.orig d.2.2.1, .orig d.2.2.2) < ⊤)
    {s t : V} (hs : d.1.getLast? = some s) (ht : d.2.1.getLast? = some t)
    (l : List V) (haug : IsAugOfDP G M par mie d l) :
    ∃ fuel, pcG G M par ori fuel (.orig s) (.orig t) .odd (.orig d.2.2.1, .orig d.2.2.2) =
      some (l.map .orig) := by
  have hrs := hrf G M hM (fun _ _ => True) par hT _ _ _ hP hRes.1 hs
  have hrt := hrf G M hM (fun _ _ => True) par hT _ _ _ hQ hRes.2 ht
  obtain ⟨-, hsP, -, huniqP⟩ := chain_of_H0 par hT hP hRes.1 hs
  obtain ⟨htfree, htQ, hinQ, -⟩ := chain_of_H0 par hT hQ hRes.2 ht
  obtain ⟨fuel, hfuel⟩ := haug
  refine ⟨fuel, ?_⟩
  have h := hfuel fuel le_rfl
  rw [hrs, hrt] at h
  have halpha : Parity.odd ≠ alpha G M (.orig t) := by
    obtain ⟨he, ho⟩ := hfd G M hM t htfree
    unfold alpha
    rw [if_neg (by
      rw [he]; intro hlt
      have h32 : (3 : ℕ∞) < 2 := lt_of_le_of_lt ho hlt
      exact absurd h32 (by decide))]
    exact nofun
  have hnot : ¬ InSubtree G M par (.orig t) (.orig d.2.2.1) := by
    rintro ⟨-, j, hj⟩
    have := huniqP j t htfree hj
    subst this
    exact hPQ hsP htQ
  have hfL : ExtV.f ∉ l.map ExtV.orig := by simp
  exact (hpc G M hM par mie ori hT hmie hori _ _ _ _ _ halpha hnot hinQ hv fuel _ hfL).1 h
theorem ok (h1 : M_dpIff) (h2 : M_modPar) (h3 : M_rootFree) (h4 : MG2.M_pcMirrorFix)
    (h5 : M_relabel) (h6 : M_noAug) (h7 : M_sapSum) (h8 : M_freeDist) : M_final := by
  intro c n x hx _hm _hm1 D μ hSt5 hMIE
  have hM : (M0 x).IsMatching := M0_isMatching x hx
  have hDfam : (dpInst x).IsDisjointFamily D := hSt5.1.2.1
  by_cases hA : HasAugPath (M0 x)
  · have hDP : ∀ d ∈ D, IsDoublePathABD (G0 x) (M0 x) (InEc (G0 x) (M0 x)) d :=
      fun d hd => (h1 x hx hA d).1 (hDfam.1 d hd)
    have hDabd : IsDisjointDPFamilyABD (G0 x) (M0 x) (InEstar (G0 x) (M0 x)) D :=
      ⟨fun d hd => (ec_double_paths_eq (G0 x) (M0 x) hM hA d).1 (hDP d hd), hDfam.2⟩
    have hpar : par2 c x μ = modPar (parOf (n0 x) (ar c.m μ rPAR)) D := funext hSt5.2.2.1
    obtain ⟨hT, hRes⟩ := h2 (G0 x) (M0 x) hM (InEstar (G0 x) (M0 x)) _ hSt5.1.1.2.2.2 D hDabd
    rw [← hpar] at hT hRes
    have hmie : MIEChoice (G0 x) (M0 x) (par2 c x μ)
        (fun t => s((ori2 c x μ t).1, (ori2 c x μ t).2)) := fun t ht => (hMIE.2 t ht).1
    have hori : ∀ t, (∃ e, IsIncoming (G0 x) (M0 x) (par2 c x μ) t e) →
        (fun t => s((ori2 c x μ t).1, (ori2 c x μ t).2)) t =
          s((ori2 c x μ t).1, (ori2 c x μ t).2) ∧
        ¬ InSubtree (G0 x) (M0 x) (par2 c x μ) t (ori2 c x μ t).1 ∧
        InSubtree (G0 x) (M0 x) (par2 c x μ) t (ori2 c x μ t).2 :=
      fun t ht => ⟨rfl, (hMIE.2 t ht).2⟩
    obtain ⟨A, hAug, hDisj, hMax⟩ :=
      (theorem_3_18 (G0 x) (M0 x) hM hA D hDabd).2 _ hT hRes _ hmie
    have hlen : D.length = A.length := hAug.length_eq
    have hmapeq : (A.map (List.map ExtV.orig)).map (·.filterMap (unOrig x)) =
        A.map (List.map (il x)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro l _
      exact filterMap_unOrig x l
    refine ⟨A.map (List.map ExtV.orig), by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hkA : k < A.length := by simpa using hk
      have hkD : k < D.length := hlen ▸ hkA
      obtain ⟨hy, hz, ⟨s, hs, hS⟩, ⟨t, ht, hT'⟩⟩ := hSt5.2.2.2.2 k hkD
      have hd : D[k] ∈ D := List.getElem_mem hkD
      obtain ⟨hEc, hP, hQ, hPQ⟩ := hDP _ hd
      have hv : vlevelE (G0 x) (M0 x) s(.orig D[k].2.2.1, .orig D[k].2.2.2) < ⊤ := by
        rw [hEc.2]; exact ENat.natCast_lt_top _
      have haug : IsAugOfDP (G0 x) (M0 x) (par2 c x μ)
          (fun t => s((ori2 c x μ t).1, (ori2 c x μ t).2)) D[k] A[k] := by
        have := hAug.get hkD hkA
        simpa using this
      obtain ⟨fuel, hfuel⟩ := pc_one (G0 x) (M0 x) hM h8 h3 h4 _ _ (ori2 c x μ) hT hmie hori
        D[k] hP hQ hPQ (hRes _ hd) hv hs ht A[k] haug
      refine ⟨fuel, ?_⟩
      unfold pcCall
      rw [hy, hz, hS, hT', eV_int, eV_int, eV_int, eV_int]
      simpa using hfuel
    · have := h7 (M0 x) A hDisj
      simpa [List.map_map, Function.comp_def] using this
    · intro L hL v hv
      simp only [List.mem_map] at hL
      obtain ⟨l, -, rfl⟩ := hL
      simp only [List.mem_map] at hv
      obtain ⟨w, -, rfl⟩ := hv
      exact ⟨w, rfl⟩
    · rw [hmapeq]; exact (h5 x hx A).1 hDisj
    · intro hmaxD
      rw [hmapeq]
      apply (h5 x hx A).2
      apply hMax
      refine ⟨hDabd, fun d hd => ?_⟩
      exact hmaxD.2 d ((h1 x hx hA d).2 ((ec_double_paths_eq (G0 x) (M0 x) hM hA d).2 hd))
  · have hDnil : D = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro d hd
      obtain ⟨hb, -⟩ := hDfam.1 d hd
      rcases hb with hb | hb <;>
      · simp only [dpInst, List.mem_filterMap] at hb
        obtain ⟨e, -, he⟩ := hb
        simp [bridgeOf, hA] at he
    subst hDnil
    refine ⟨[], rfl, fun k hk => absurd hk (by simp), by simp, by simp,
      ⟨by simp, List.Pairwise.nil⟩, fun _ => ?_⟩
    simpa using (h5 x hx []).2 (h6 (G0 x) (M0 x) hA)
theorem ok' (h1 : M_dpIff) (h6 : M_noAug) (h7 : M_sapSum) (h8 : M_freeDist) : M_final :=
  ok h1 MG2.modParOk MG2.rootFreeOk MG2.pcMirrorFix MG2.relabel h6 h7 h8
end ForgetAlt.FA.FIN
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.LT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem phase1_ok : T_phase1 := by
  intro bsIN bsCD bsABD hIN hCD hABD
  obtain ⟨-, C1, b1, hb1, hs1⟩ := hIN
  obtain ⟨-, C2, b2, hb2, hs2⟩ := hCD
  obtain ⟨-, C3, b3, hb3, hs3⟩ := hABD
  refine ⟨C1 + C2 + C3 + 100, ?_⟩
  intro c P x hv hm h1 hP0 hP1 hB1 hB2 hB3
  have hp10 : P[10]? = some b1 := hB1 _ hb1
  have hp20 : P[20]? = some b2 := hB2 _ hb2
  have hp40 : P[40]? = some b3 := hB3 _ hb3
  have hdep := c.hdepth
  have hBg := c.B_ge
  have hw1 : (1 : ℤ) ≤ c.lim.word := c.small_word (by omega)
  set L := Nat.log 2 c.n + 1 with hLdef
  have hL : 1 ≤ L := by omega
  have hbound : 5 + (3 + C1 * (c.m + 1) + (3 + C2 * (c.m + 1) * L + (3 + C3 * (c.m + 1)))) + 20 ≤
      (C1 + C2 + C3 + 100) * (c.m + 1) * L := by
    have e : (C1 + C2 + C3 + 100) * (c.m + 1) * L =
        C1 * (c.m + 1) * L + C2 * (c.m + 1) * L + C3 * (c.m + 1) * L + 100 * (c.m + 1) * L := by ring
    have f1 : C1 * (c.m + 1) ≤ C1 * (c.m + 1) * L := Nat.le_mul_of_pos_right _ hL
    have f3 : C3 * (c.m + 1) ≤ C3 * (c.m + 1) * L := Nat.le_mul_of_pos_right _ hL
    have f4 : 100 ≤ 100 * (c.m + 1) * L := by
      have : 1 ≤ (c.m + 1) * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 100 = 100 * 1 := by ring
        _ ≤ 100 * ((c.m + 1) * L) := Nat.mul_le_mul_left _ this
        _ = 100 * (c.m + 1) * L := by ring
    omega
  refine Ends.mono' (run_main1 (R := fun μ => Std c μ ∧ St3 c x μ) hw1 (by omega) hP0 hP1 ?_)
    hbound (fun _ h => h)
  have hMB : MB c.B (initMem x) := by
    intro a
    have hb := initMem_bnd x a
    have hB := c.hB
    refine ⟨hb.1, ?_⟩
    have h2 := hb.2
    rw [← hm] at h2
    omega
  unfold phase1Body
  refine Ends.ite' (3 + C1 * (c.m + 1) + (3 + C2 * (c.m + 1) * L + (3 + C3 * (c.m + 1)))) ⟨⟨c.small_word (by omega), ?_⟩, c.small_word (by omega)⟩
    (fun hc => absurd hc ?_) (fun _ => ?_) (le_of_eq ?_)
  · show c.lim.Addr ((1 : ℕ) : ℤ)
    exact c.addr_lt (by push_cast; omega)
  · show ¬ (Expr.load (C 1)).val _ < (C 1).val _
    simp only [Expr.val, C, Nat.cast_one, Int.toNat_one]
    rw [initMem_one x, ← hm]; omega
  · refine Ends.seq' (3 + C1 * (c.m + 1)) (3 + C2 * (c.m + 1) * L + (3 + C3 * (c.m + 1))) (SpecP0.call (hs1 c P x hv hm h1 hB1) hp10 (by omega) (by omega)
      (by simp) rfl (by simp) hMB rfl ?_ le_rfl) le_rfl
    rintro μ1 r1 - - - ⟨hstd1, hst1⟩
    refine Ends.seq' (3 + C2 * (c.m + 1) * L) (3 + C3 * (c.m + 1)) (SpecP.call (hs2 c P x hv hm h1 hB2) hp20 (by omega) (by omega)
      (by simp) rfl (by simp) hstd1 hst1 ?_ le_rfl) le_rfl
    rintro μ2 r2 hstd2 - - ⟨hst2, -⟩
    refine SpecP.call (hs3 c P x hv hm h1 hB3) hp40 (by omega) (by omega)
      (by simp) rfl (by simp) hstd2 hst2 ?_ le_rfl
    rintro μ3 r3 hstd3 - - ⟨hst3, -⟩
    exact ⟨hstd3, hst3⟩
  · simp [C, ldE, Expr.cost, Cond.cost]
end ForgetAlt.FA.LT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.LT
open ForgetAlt BergeMatching.Core ForgetAlt.FA
variable {n : ℕ}
theorem rl_inj (x : AugInstance n) {p q : Fin n} (hp : p ∈ vertsOf x) (_hq : q ∈ vertsOf x)
    (h : rl x p = rl x q) : p = q := by
  unfold rl at h
  exact (List.idxOf_inj hp).mp h
theorem M0_adj (x : AugInstance n) (v w : Fin (n0 x)) (h : (M0 x).Adj v w) :
    ∃ e0 ∈ x.edges, e0.2.2 = true ∧
      ((rl x e0.1 = v ∧ rl x e0.2.1 = w) ∨ (rl x e0.1 = w ∧ rl x e0.2.1 = v)) := by
  change (x0 x).matchGraph.Adj v w at h
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨_, ⟨e, he, hf, h1, h2⟩ | ⟨e, he, hf, h1, h2⟩⟩ := h
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inl ⟨by rw [← h1], by rw [← h2]⟩⟩
  · simp only [x0, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨e0, he0, rfl⟩ := he
    exact ⟨e0, he0, hf, Or.inr ⟨by rw [← h1], by rw [← h2]⟩⟩
theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b := by
  have : Std.Symm R := ⟨hs⟩
  exact h.forall ha hb hab
theorem M0_isMatching (x : AugInstance n) (hx : x.Valid) : (M0 x).IsMatching := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨w, hw, fun w' hw' => ?_⟩
  have hvw : v ≠ w := (M0 x).adj_sub hw |>.ne
  have hvw' : v ≠ w' := (M0 x).adj_sub hw' |>.ne
  obtain ⟨e, he, hf, he'⟩ := M0_adj x v w hw
  obtain ⟨e', he2, hf', he2'⟩ := M0_adj x v w' hw'
  have hV := fun (y : Fin n × Fin n × Bool) (hy : y ∈ x.edges) => mem_vertsOf_of_edge (x := x) hy
  by_cases hee : e = e'
  · subst hee
    apply Fin.ext
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← h4, ← h2]
    · exfalso; apply hvw'; apply Fin.ext; rw [← h1, ← h3]
    · exfalso; apply hvw; apply Fin.ext; rw [← h1, ← h3]
    · rw [← h3, ← h1]
  · exfalso
    have hF := hx.2.2
    have hme : e ∈ x.edges.filter (fun e => e.2.2) := by simp [he, hf]
    have hme' : e' ∈ x.edges.filter (fun e => e.2.2) := by simp [he2, hf']
    have hR := pw_forall (by
      intro a b ⟨h1, h2, h3, h4⟩; exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩) hF hme hme' hee
    obtain ⟨r1, r2, r3, r4⟩ := hR
    have hv1 := hV e he
    have hv2 := hV e' he2
    rcases he' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact r1 (rl_inj x hv1.1 hv2.1 (by rw [h1, h3]))
    · exact r2 (rl_inj x hv1.1 hv2.2 (by rw [h1, h4]))
    · exact r3 (rl_inj x hv1.2 hv2.1 (by rw [h2, h3]))
    · exact r4 (rl_inj x hv1.2 hv2.2 (by rw [h2, h4]))
end ForgetAlt.FA.LT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.LT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem encPaths_length {n : ℕ} (A : List (List (Fin n))) :
    (encPaths A).length = 1 + A.length + (A.map List.length).sum := by
  induction A with
  | nil => simp [encPaths]
  | cons l A ih => simp [encPaths, List.flatMap_cons] at ih ⊢; omega
theorem sum_filterMap_le {α β : Type} (f : α → Option β) (Ls : List (List α)) :
    ((Ls.map (·.filterMap f)).map List.length).sum ≤ (Ls.map List.length).sum := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    have := List.length_filterMap_le f L
    omega
theorem disjointFamily_length {N : ℕ} {I : DPInstance N}
    {D : List (List (Fin N) × List (Fin N) × Fin N × Fin N)} (hD : I.IsDisjointFamily D) :
    D.length ≤ N := by
  have hy : ∀ d ∈ D, d.2.2.1 ∈ d.1 := by
    intro d hd
    obtain ⟨-, ⟨-, hh, -⟩, -, -⟩ := hD.1 d hd
    exact List.mem_of_mem_head? hh
  have hnd : (D.map (fun d => d.2.2.1)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hD.2.imp_of_mem (fun {d d'} hd hd' hdis heq => ?_)
    have h1 : d.2.2.1 ∈ d.1 ++ d.2.1 := List.mem_append_left _ (hy d hd)
    have h2 : d.2.2.1 ∈ d'.1 ++ d'.2.1 := List.mem_append_left _ (heq ▸ hy d' hd')
    exact hdis h1 h2
  have := hnd.length_le_card
  simpa using this
theorem phase2_ok (hfin : M_final) (hmod : M_modPar) (hdp : M_dpIff) : T_phase2 := by
  intro bsPARSE bsMIE bsEMIT hPA hMI hEM
  obtain ⟨-, C1, b1, hb1, hs1⟩ := hPA
  obtain ⟨-, C2, b2, hb2, hs2⟩ := hMI
  obtain ⟨-, C3, b3, hb3, hs3⟩ := hEM
  refine ⟨C1 + C2 + C3 + 100, ?_⟩
  intro c P x hv hm h1 hP0 hP2 hB1 hB2 hB3 D μ hstd hst4
  have hp50 : P[50]? = some b1 := hB1 _ hb1
  have hp60 : P[60]? = some b2 := hB2 _ hb2
  have hp80 : P[80]? = some b3 := hB3 _ hb3
  have hdep := c.hdepth
  have hBg := c.B_ge
  have hw1 : (1 : ℤ) ≤ c.lim.word := c.small_word (by omega)
  set L := Nat.log 2 c.n + 1 with hLdef
  have hL : 1 ≤ L := by omega
  have hbound : 3 + C1 * (c.m + 1) + (3 + C2 * (c.m + 1) * L + (3 + C3 * (c.m + 1))) + 20 ≤
      (C1 + C2 + C3 + 100) * (c.m + 1) * L := by
    have e : (C1 + C2 + C3 + 100) * (c.m + 1) * L =
        C1 * (c.m + 1) * L + C2 * (c.m + 1) * L + C3 * (c.m + 1) * L + 100 * (c.m + 1) * L := by ring
    have f1 : C1 * (c.m + 1) ≤ C1 * (c.m + 1) * L := Nat.le_mul_of_pos_right _ hL
    have f3 : C3 * (c.m + 1) ≤ C3 * (c.m + 1) * L := Nat.le_mul_of_pos_right _ hL
    have f4 : 100 ≤ 100 * (c.m + 1) * L := by
      have : 1 ≤ (c.m + 1) * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 100 = 100 * 1 := by ring
        _ ≤ 100 * ((c.m + 1) * L) := Nat.mul_le_mul_left _ this
        _ = 100 * (c.m + 1) * L := by ring
    omega
  refine Ends.mono' (run_main2 (R := fun μ' => ∃ A : List (List (Fin c.n)),
      IsDisjointSAPFamily x.matching A ∧
      ((dpInst x).IsMaximalFamily D → IsMaximalSAPFamily x.matching A) ∧
      (encPaths A).length ≤ 4 * (c.n + c.m) + 4 ∧
      ∀ a (ha : a < (encPaths A).length), μ' (3 * c.m + 2 + a) = (encPaths A)[a])
    hw1 (by omega) hP0 hP2 ?_) hbound (fun _ h => h)
  unfold phase2Body
  refine Ends.seq' (3 + C1 * (c.m + 1)) (3 + C2 * (c.m + 1) * L + (3 + C3 * (c.m + 1)))
    (SpecP.call (hs1 c P x hv hm h1 hB1 D) hp50 (by omega) (by omega)
      (by simp) rfl (by simp) hstd hst4 ?_ le_rfl) le_rfl
  rintro μ1 r1 hstd1 - - ⟨hst5, -⟩
  have habt : IsABT (G0 x) (M0 x) (par2 c x μ1) := by
    have hpar : par2 c x μ1 = modPar (parOf (n0 x) (ar c.m μ1 rPAR)) D := funext hst5.2.2.1
    have habt0 : IsABT (G0 x) (M0 x) (parOf (n0 x) (ar c.m μ1 rPAR)) := hst5.1.1.2.2.2
    have hD := hst5.1.2.1
    rw [hpar]
    by_cases hA : HasAugPath (M0 x)
    · have hDF : IsDisjointDPFamilyABD (G0 x) (M0 x) (InEc (G0 x) (M0 x)) D :=
        ⟨fun d hd => (hdp x hv hA d).mp (hD.1 d hd), hD.2⟩
      exact (hmod (G0 x) (M0 x) (M0_isMatching x hv) _ _ habt0 D hDF).1
    · have hbr : (dpInst x).bridges = [] := by
        simp [dpInst, bridgeOf, hA]
      have hD0 : D = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro d hd
        obtain ⟨hb, -⟩ := hD.1 d hd
        rcases hb with hb | hb <;> simp [hbr] at hb
      subst hD0
      exact habt0
  refine Ends.seq' (3 + C2 * (c.m + 1) * L) (3 + C3 * (c.m + 1))
    (SpecP.call (hs2 c P x hv hm h1 hB2 D) hp60 (by omega) (by omega)
      (by simp) rfl (by simp) hstd1 ⟨hst5, habt⟩ ?_ le_rfl) le_rfl
  rintro μ2 r2 hstd2 - - ⟨hmie, hsame2⟩
  have hst5' : St5 c x D μ2 :=
    St5_congr (Agr.of_same hsame2 (by decide) (by decide) (by decide) (by decide)) hst5
  obtain ⟨Ls, hlen, hcall, hsum, horig, hdisj, hmax⟩ := hfin c x hv hm h1 D μ2 hst5' hmie
  refine SpecP.call (hs3 c P x hv hm h1 hB3 D Ls) hp80 (by omega) (by omega)
    (by simp) rfl (by simp) hstd2 ⟨hst5', hmie, hlen, hcall, hsum, horig⟩ ?_ le_rfl
  rintro μ3 r3 - - - ⟨-, hout⟩
  refine ⟨Ls.map (·.filterMap (unOrig x)), hdisj, hmax, ?_, hout⟩
  rw [encPaths_length, List.length_map, hlen]
  have h1' := sum_filterMap_le (unOrig x) Ls
  have h2' := disjointFamily_length hst5'.1.2.1
  have h3' := n0_le_n x
  omega
end ForgetAlt.FA.LT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.LT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem skip_ok : T_skip := by
  intro lim P n x hm hd hs hw hn hP0 hP1
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.mono' (run_main1 (T := 80) (R := fun μ => μ 2 = 0 ∧ μ 8 = 1) hw1 hd hP0 hP1 ?_)
    (by norm_num) (fun _ h => h)
  have hc : ∀ k : ℕ, k ≤ 200 → (k : ℤ) ≤ lim.word := fun k hk => by omega
  have haddr : ∀ k : ℕ, k < 9 → lim.Addr (k : ℤ) := fun k hk => ⟨by positivity, by omega⟩
  unfold phase1Body
  refine Ends.ite' 70 ⟨⟨hc 1 (by norm_num), haddr 1 (by norm_num)⟩, hc 1 (by norm_num)⟩
    (fun _ => ?_) (fun hc' => absurd ?_ hc') ?_
  · refine Ends.seq' 3 3 (Ends.store' (hc 2 (by norm_num)) (hc 0 (by norm_num))
      (haddr 2 (by norm_num)) (by simp [C, Expr.cost]) ?_) (by norm_num)
    refine Ends.store' (hc 8 (by norm_num)) (hc 1 (by norm_num))
      (haddr 8 (by norm_num)) (by simp [C, Expr.cost]) ?_
    simp [C, Expr.val, Function.update_apply]
  · show (Expr.load (C 1)).val _ < (C 1).val _
    simp only [Expr.val, C]
    have := initMem_one x
    simp only [Nat.cast_one, Int.toNat_one]
    rw [this, hm]; norm_num
  · simp [C, ldE, Expr.cost, Cond.cost]
end ForgetAlt.FA.LT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.LT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem mu4_other (m : ℕ) (μ3 out : ℕ → ℤ) {a : ℕ} (h2 : 2 ≤ a) (h64 : ¬ (64 ≤ a ∧ a < 128))
    (hd : ∀ k, a ≠ cell m rDEC k) : mu4 m μ3 out a = μ3 a := by
  unfold mu4
  rw [if_neg (by omega), dif_neg]
  rintro ⟨k, -, hk⟩
  exact hd k hk
theorem mu4_dec (m : ℕ) (μ3 out : ℕ → ℤ) {k : ℕ} (hk : k < (μ3 10).toNat) :
    mu4 m μ3 out (cell m rDEC k) = clampDec (2 ^ (μ3 11).toNat) (out k) := by
  unfold mu4
  have hc := @cell_ge m rDEC k
  rw [if_neg (by omega)]
  have h : ∃ k', k' < (μ3 10).toNat ∧ cell m rDEC k = cell m rDEC k' := ⟨k, hk, rfl⟩
  rw [dif_pos h]
  have := cell_inj (by decide) (by decide) (Classical.choose_spec h).2
  rw [← this.2]
theorem clampDec_bnd (X : ℕ) (v : ℤ) : 0 ≤ clampDec X v ∧ clampDec X v ≤ X := by
  unfold clampDec
  split_ifs with h
  · exact ⟨h.1, h.2.le⟩
  · exact ⟨by positivity, le_rfl⟩
theorem clampDec_id {X : ℕ} {v : ℤ} (h0 : 0 ≤ v) (h1 : v < X) : clampDec X v = v := by
  unfold clampDec; rw [if_pos ⟨h0, h1⟩]
theorem mu4_ok (henc : M_encDP) : T_mu4 := by
  intro c n x hv hm h1 μ3 D out hstd hst3 hD hout
  obtain ⟨hst2, -, -, h10, ⟨J, h11, hJ1, hJ2⟩, -, -⟩ := hst3
  obtain ⟨hlen, hval⟩ := henc (dpInst x) D hD
  have hn0 : n0 x ≤ 2 * x.edges.length := n0_le_2m x
  have hB := c.hB
  have hBg := c.B_ge
  have hJt : (μ3 11).toNat = J := by rw [h11]; simp
  have h10t : (μ3 10).toNat = 3 * n0 x + 1 := by rw [h10]; omega
  have hcell : ∀ r i, r ≠ rDEC → r < 64 → mu4 c.m μ3 out (cell c.m r i) = μ3 (cell c.m r i) := by
    intro r i hr hr64
    have := @cell_ge c.m r i
    refine mu4_other _ _ _ (by omega) (by omega) (fun k hk => hr (cell_inj hr64 (by decide) hk).1)
  have hhdr : ∀ a, 2 ≤ a → a < 64 → mu4 c.m μ3 out a = μ3 a := by
    intro a h2 h64
    refine mu4_other _ _ _ h2 (by omega) (fun k hk => ?_)
    have := @cell_ge c.m rDEC k
    omega
  have hagr : Agr c hs2 rs2 μ3 (mu4 c.m μ3 out) := by
    refine ⟨fun a ha => hhdr a ?_ ?_, fun r hr i => hcell r i ?_ ?_⟩
    · have : 2 ≤ a := (by decide : ∀ a ∈ hs2, 2 ≤ a) a ha
      exact this
    · exact (by decide : ∀ a ∈ hs2, a < 64) a ha
    · have : r ≠ 33 := (by decide : ∀ r ∈ rs2, r ≠ 33) r hr
      exact this
    · exact (by decide : ∀ r ∈ rs2, r < 64) r hr
  refine ⟨⟨fun a => ?_, ?_⟩, St2_congr hagr hst2, hD, fun a ha => ?_⟩
  · have hMB := hstd.1 a
    unfold mu4
    split_ifs
    · exact ⟨le_rfl, by omega⟩
    · have := clampDec_bnd (2 ^ (μ3 11).toNat) (out (Classical.choose ‹_›))
      rw [hJt] at this ⊢
      have h2J : ((2 ^ J : ℕ) : ℤ) ≤ 2 * n0 x + 2 := by exact_mod_cast hJ2
      push_cast at h2J this
      exact ⟨this.1, by omega⟩
    · exact hMB
  · rw [hhdr 4 (by norm_num) (by norm_num)]; exact hstd.2
  · have hk : a < (μ3 10).toNat := by omega
    show mu4 c.m μ3 out (cell c.m rDEC a) = _
    rw [mu4_dec _ _ _ hk, hout a ha, hJt]
    have hw := hval _ (List.getElem_mem ha)
    have h2J : ((n0 x : ℕ) : ℤ) + 1 ≤ ((2 ^ J : ℕ) : ℤ) := by exact_mod_cast hJ1
    exact clampDec_id hw.1 (by omega)
end ForgetAlt.FA.LT
end
section

end


