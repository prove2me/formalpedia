-- Prove2me | Definitions.hex_be.hex_2a.Def_KCF_BSB_3
-- name    : KCF_BSB_3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:58.336438+00:00
-- url     : https://prove2.me/theorems/be2add43-93c1-5b11-9f20-18e16d939d14
-- title:
--   List bootstrap (Theorem 5.1), part 3: palette split, star selection and trial probabilities
-- statement:
--   Part 3 of 5 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2). This part contains the biased random palette split $Q$, the random selection of $\ell$ stars whose leaves are restricted to $Q$, the construction of the restricted two-block instance, and the probability estimates for one trial, with probabilistic Hoare triples and costs.
--
--   Together the five parts prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_11.hex_7a.Def_KCF_BSB_2

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def SPOST : St := .seq (.asg 101 (.v 60)) (.seq (.asg 102 (.v 43)) (.seq VERIFY
  (.seq (St.ifEq (.v 100) (.c 1) (.asg 44 (.c 1)) .skip) (.asg 43 (.add (.v 43) (.v 45))))))

def CSPOST (n L : ℕ) : ℕ := 2 + (2 + (CVER n L + 14))

def CCALLV (P : Program) (By n L : ℕ) : ℕ := 3 + (3 * P.length + 40) * (By + 1) + CSPOST n L

theorem reg_bound' (P : Program) (q : Polynomial ℕ) (c : ℕ → Bool) (y : List ℤ) (B : ℕ)
    (hR : RunBounded P noOracle c y B q 0) (t j : ℕ) :
    ((run P noOracle c y t).reg j).natAbs < 2 ^ q.eval (bitSize y) := by
  have h1 := hR.2 t j
  rw [run_ansBits] at h1
  simp only [Nat.add_zero] at h1
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) h1)

theorem readBlock_shift (r r' : ℕ → ℤ) (base len : ℕ) (h : ∀ j, r' (base + j) = r j) :
    readBlock r' base len = readBlock r 0 len := by
  simp only [readBlock]
  apply List.map_congr_left
  intro i _
  rw [show base + 1 + i = base + (1 + i) by ring, h, Nat.zero_add]

theorem callv {W : ℕ} (I : ListInstance) (hn : 1 ≤ I.n) (P : Program) (y : List ℤ) (By : ℕ)
    (q : Polynomial ℕ) (base STEP E : ℕ)
    (σ1 : ℕ → ℤ) (hpre : BuildPost y base σ1) (h43 : σ1 43 = base) (h45 : σ1 45 = STEP)
    (h60 : σ1 60 = zArr I 0) (hx : ∀ j, j < zL I → σ1 (zArr I 0 + j) = (encList I).getD j 0)
    (hxb : zArr I 0 + zL I ≤ base) (hb : 400 ≤ base)
    (hR : AllRunsBounded P q y By) (hqE : q.eval (bitSize y) ≤ E)
    (hST : 2 ^ E + y.length + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + base + CPof P) + 4 < 2 ^ W) (hroom2 : base + STEP + 2 < 2 ^ W)
    (f : (ℕ → ℤ) → ℝ) (S : ℕ → Prop) (hS : ∀ a, S a → 16 ≤ a ∧ a < base ∧ (a < 100 ∨ 109 < a))
    (hfS : ∀ σ σ', (∀ a, S a → σ a = σ' a) → f σ = f σ')
    (F : List ℤ → ℝ) (hF : ∀ o, F o ≤ f (postS base STEP σ1 (IsColoringOutput I o))) :
    PSHT W (.seq (.call P) (.st SPOST)) (· = σ1)
      (fun σ => (∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → (a < 100 ∨ 109 < a) → σ a = σ1 a) ∧
        σ 43 = (base + STEP : ℕ) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, σ 44 = if IsColoringOutput I (outputAfter P noOracle (extendCoins d) y By)
          then 1 else σ1 44)
      f (fun _ => ex By (fun d => F (outputAfter P noOracle d y By))) By (CCALLV P By I.n (zL I)) := by
  have hf : Inv16 f := Inv16_of' S (fun a h => (hS a h).1) hfS
  let fmid : (ℕ → ℤ) → ℝ := fun σ =>
    f (postS base STEP σ1 (IsColoringOutput I (readBlock σ base (σ base).toNat)))
  have hfmid : Inv16 fmid := fun r r' hA => by
    simp only [fmid]
    have e0 : r base = r' base := hA base (by omega)
    have e1 : readBlock r base (r base).toNat = readBlock r' base (r' base).toNat := by
      rw [e0]; simp only [readBlock]; apply List.map_congr_left; intro i _; exact hA _ (by omega)
    rw [e1]
  have hW0 : W ≠ 0 := by rintro rfl; simp at hroom2
  have hE1 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have hqE' : 2 ^ q.eval (bitSize y) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hqE
  have s2 : PSHT W (.call P) (· = σ1)
      (fun σ => (∀ a, 16 ≤ a → a < base → σ a = σ1 a) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        (σ base).natAbs < 2 ^ E ∧ ∃ d : Fin By → Bool,
          readBlock σ base (σ base).toNat = outputAfter P noOracle (extendCoins d) y By)
      fmid (fun _ => ex By (fun d => F (outputAfter P noOracle d y By))) By
      (3 + (3 * P.length + 40) * (By + 1)) := by
    refine PSHT.call P y By base q σ1 _ fmid F hR hpre (by omega) (by omega) ?_
    intro σ' d hfr' hreg
    have hrz := run_reg_zero P (extendCoins d) y By q (hR d) (2 ^ E + y.length + CPof P)
      (fun ins h => by have := insMax_le_CP P ins h; omega) (by omega) (by omega) By
    have hro : readBlock σ' base (σ' base).toNat = outputAfter P noOracle (extendCoins d) y By := by
      have h0 := hreg 0; rw [Nat.add_zero] at h0
      simp only [outputAfter, outputOf]
      rw [h0]; exact readBlock_shift _ _ base _ hreg
    refine ⟨⟨fun a ha ha' => hfr' a ha ha', fun a ha => ?_, ?_, d, hro⟩, ?_⟩
    · rw [show a = base + (a - base) by omega, hreg]
      exact hrz _ (by omega)
    · have h0 := hreg 0; rw [Nat.add_zero] at h0
      rw [h0]; exact (reg_bound' P q _ y By (hR d) By 0).trans_le hqE'
    · simp only [fmid]; rw [hro]; exact hF _
  have s3 : PSHT W (.st SPOST)
      (fun σ => (∀ a, 16 ≤ a → a < base → σ a = σ1 a) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        (σ base).natAbs < 2 ^ E ∧ ∃ d : Fin By → Bool,
          readBlock σ base (σ base).toNat = outputAfter P noOracle (extendCoins d) y By)
      (fun σ => (∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → (a < 100 ∨ 109 < a) → σ a = σ1 a) ∧
        σ 43 = (base + STEP : ℕ) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool, σ 44 = if IsColoringOutput I (outputAfter P noOracle (extendCoins d) y By)
          then 1 else σ1 44)
      f fmid 0 (CSPOST I.n (zL I)) := by
    apply PSHT.st _ hf hfmid
    rintro σ2 ⟨hfr2, hz2, hbd, d, hd⟩
    set yo := readBlock σ2 base (σ2 base).toNat with hyo
    set b := IsColoringOutput I yo with hbdef
    have c43 : σ2 43 = base := by rw [hfr2 43 (by norm_num) (by omega)]; exact h43
    have c45 : σ2 45 = STEP := by rw [hfr2 45 (by norm_num) (by omega)]; exact h45
    have c60 : σ2 60 = zArr I 0 := by rw [hfr2 60 (by norm_num) (by omega)]; exact h60
    have c44 : σ2 44 = σ1 44 := hfr2 44 (by norm_num) (by omega)
    have hz0 := zArr_ge I 0
    have hzl : (encList I).length = zL I := rfl
    set σ3 := Function.update σ2 101 (zArr I 0 : ℤ) with hσ3
    set σ4 := Function.update σ3 102 (base : ℤ) with hσ4
    have e1 : SHT W (.asg 101 (.v 60)) (· = σ2) (· = σ3) (1 + 1) := by
      have := asgE (W := W) 101 (.v 60) σ2 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
      simpa [Ex.eval, Ex.size, c60] using this
    have e2 : SHT W (.asg 102 (.v 43)) (· = σ3) (· = σ4) (1 + 1) := by
      have := asgE (W := W) 102 (.v 43) σ3 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])
      have c43' : σ3 43 = base := by rw [hσ3, Function.update_of_ne (by norm_num), c43]
      simpa [Ex.eval, Ex.size, c43'] using this
    have hag : ∀ a, a ≠ 101 → a ≠ 102 → σ4 a = σ2 a := fun a h1 h2 => by
      rw [hσ4, hσ3, Function.update_of_ne h2, Function.update_of_ne h1]
    have hyl : yo.length = (σ2 base).toNat := by simp [hyo, readBlock]
    have hVP : VPre I yo (zArr I 0) base W σ4 := by
      refine ⟨by simp [hσ4, hσ3], by simp [hσ4], fun j hj => ?_, ?_, fun j hj => ?_, by omega, by omega, ?_⟩
      · rw [hag _ (by omega) (by omega), hfr2 _ (by omega) (by omega)]; exact hx j hj
      · rw [hag _ (by omega) (by omega)]; exact hyl
      · rw [hag _ (by omega) (by omega)]
        have : yo.getD j 0 = σ2 (base + 1 + j) := by rw [List.getD_eq_getElem _ _ hj]; simp [hyo, readBlock]
        rw [this]
      · rw [hyl]; omega
    have e3 := verify_ht hVP
    have hbit : ∀ σv : ℕ → ℤ, σv 100 = bit (VOK I yo ∧ σ4 base = yo.length) → (σv 100 = 1 ↔ b) := by
      intro σv hv
      rw [hv, hbdef, ← VOK_iff]
      have e4 : σ4 base = σ2 base := hag base (by omega) (by omega)
      constructor
      · intro h; unfold bit at h; split_ifs at h with hh
        · exact hh.1
        · simp at h
      · intro h
        have hl : yo.length = I.n := h.1
        have hpos : 0 ≤ σ2 base := by
          by_contra hneg
          have : (σ2 base).toNat = 0 := by omega
          rw [hyl, this] at hl; omega
        unfold bit; rw [if_pos ⟨h, by rw [e4, hyl]; omega⟩]
    have fin : ∀ σv : ℕ → ℤ, VF σ4 σv → σv 100 = bit (VOK I yo ∧ σ4 base = yo.length) →
        SHT W (.seq (St.ifEq (.v 100) (.c 1) (.asg 44 (.c 1)) .skip) (.asg 43 (.add (.v 43) (.v 45)))) (· = σv)
          (fun σ => ((∀ a, 16 ≤ a → a < base → a ≠ 43 → a ≠ 44 → (a < 100 ∨ 109 < a) → σ a = σ1 a) ∧
            σ 43 = (base + STEP : ℕ) ∧ (∀ a, base + STEP ≤ a → σ a = 0) ∧
            ∃ d : Fin By → Bool, σ 44 = if IsColoringOutput I (outputAfter P noOracle (extendCoins d) y By)
              then 1 else σ1 44) ∧ fmid σ2 ≤ f σ) 14 := by
      intro σv hvf hv
      have hb := hbit σv hv
      have g : ∀ a, a ≠ 100 → (a < 103 ∨ 109 < a) → a ≠ 101 → a ≠ 102 → σv a = σ2 a :=
        fun a h1 h2 h3 h4 => (hvf a h1 h2).trans (hag a h3 h4)
      have v43 : σv 43 = base := by rw [g 43 (by norm_num) (by omega) (by norm_num) (by norm_num), c43]
      have v45 : σv 45 = STEP := by rw [g 45 (by norm_num) (by omega) (by norm_num) (by norm_num), c45]
      have v44 : σv 44 = σ1 44 := by rw [g 44 (by norm_num) (by omega) (by norm_num) (by norm_num), c44]
      have hsW : ((base : ℤ) + (STEP : ℤ)).natAbs < 2 ^ W := by omega
      set σw := Function.update σv 44 (if b then 1 else σ1 44) with hσw
      have i1 : SHT W (St.ifEq (.v 100) (.c 1) (.asg 44 (.c 1)) .skip) (· = σv) (· = σw) 10 := by
        have := SHT.ifEq (W := W) (a := .v 100) (b := .c 1) (s1 := .asg 44 (.c 1)) (s2 := .skip) (P := (· = σv))
          (Q := (· = σw)) (T1 := 2) (T2 := 0) (by simp [Ex.depth]) (by simp [Ex.depth])
          (fun σ e => by rw [e]; simp [Ex.ok]; omega)
          (by
            apply SHT.asg (by simp [Ex.depth]); rintro σ ⟨e, h1⟩; rw [e] at h1 ⊢
            simp only [Ex.eval] at h1
            refine ⟨by norm_num, by simp [Ex.ok]; omega, ?_⟩
            rw [hσw, if_pos (hb.mp h1)]; rfl)
          (by
            rintro σ ⟨e, h1⟩; rw [e] at h1
            simp only [Ex.eval] at h1
            have : σw = σv := by rw [hσw, if_neg (fun h' => h1 (hb.mpr h')), ← v44]; simp
            exact (HT.skip _).post (fun r hr => ⟨σv, this.symm ▸ rfl, by rw [e] at hr; exact hr⟩))
        exact this.mono (fun _ h => h) (fun _ h => h) (by simp [Ex.size])
      have w43 : σw 43 = base := by rw [hσw, Function.update_of_ne (by norm_num), v43]
      have w45 : σw 45 = STEP := by rw [hσw, Function.update_of_ne (by norm_num), v45]
      have i2 := asgE (W := W) 43 (.add (.v 43) (.v 45)) σw (by simp [Ex.depth]) (by norm_num)
        (by simp only [Ex.ok, Ex.eval, w43, w45]; exact ⟨by norm_num, by norm_num, hsW⟩)
      refine (seqE i1 i2).mono (fun _ h => h) (fun σ e => ?_) (by simp [Ex.size])
      rw [e]
      simp only [Ex.eval, w43, w45]
      refine ⟨⟨fun a ha ha' h1 h2 h3 => ?_, by simp, fun a ha => ?_, d, ?_⟩, ?_⟩
      · rw [Function.update_of_ne h1, hσw, Function.update_of_ne h2]
        rw [g a (by omega) (by omega) (by omega) (by omega)]; exact hfr2 a ha ha'
      · rw [Function.update_of_ne (by omega), hσw, Function.update_of_ne (by omega),
          g a (by omega) (by omega) (by omega) (by omega)]; exact hz2 a ha
      · rw [Function.update_of_ne (by norm_num), hσw, Function.update_self, hbdef, hd]
      · apply le_of_eq; apply hfS; intro a ha
        obtain ⟨a1, a2, a3⟩ := hS a ha
        unfold postS
        by_cases e3 : a = 43
        · subst e3; simp
        · by_cases e4 : a = 44
          · subst e4; rw [Function.update_of_ne (by norm_num), Function.update_self,
              Function.update_of_ne (by norm_num), hσw, Function.update_self]
          · rw [Function.update_of_ne e3, Function.update_of_ne e4, Function.update_of_ne e3, hσw,
              Function.update_of_ne e4, g a (by omega) (by omega) (by omega) (by omega)]
            exact (hfr2 a a1 a2).symm
    refine (seqE e1 (seqE e2 (SHT.seq e3 (SHT.of_forall'' (fun σv ⟨hvf, hv⟩ => fin σv hvf hv))))).mono
      (fun _ h => h) (fun _ h => h) (by unfold CSPOST; exact le_of_eq rfl)
  have := PSHT.seq s2 s3
  simpa [CCALLV] using this

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem wrE {W : ℕ} (a v : Ex) (σ : ℕ → ℤ) (hda : a.depth ≤ 16) (hdv : v.depth ≤ 15) (hoa : a.ok W σ)
    (hov : v.ok W σ) (h16 : 16 ≤ a.eval σ) :
    SHT W (.wr a v) (· = σ) (· = Function.update σ (a.eval σ).toNat (v.eval σ)) (a.size + v.size + 1) := by
  apply SHT.wr hda hdv; intro σ' e; rw [e]; exact ⟨hoa, hov, h16, rfl⟩

theorem iteT {W : ℕ} {a b : Ex} {s1 s2 : St} {σ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {T1 : ℕ} (T2 : ℕ)
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15) (hoa : a.ok W σ) (hob : b.ok W σ)
    (hc : a.eval σ ≤ b.eval σ) (h1 : SHT W s1 (· = σ) Q T1) :
    SHT W (.ite a b s1 s2) (· = σ) Q (a.size + b.size + (T1 + T2 + 2)) := by
  apply SHT.ite hda hdb (fun σ' e => by rw [e]; exact ⟨hoa, hob⟩)
  · exact h1.mono (fun σ' h => h.1) (fun _ h => h) le_rfl
  · intro σ' ⟨e, h⟩; rw [e] at h; exact absurd hc h

theorem iteF {W : ℕ} {a b : Ex} {s1 s2 : St} {σ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (T1 : ℕ) {T2 : ℕ}
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15) (hoa : a.ok W σ) (hob : b.ok W σ)
    (hc : ¬ a.eval σ ≤ b.eval σ) (h2 : SHT W s2 (· = σ) Q T2) :
    SHT W (.ite a b s1 s2) (· = σ) Q (a.size + b.size + (T1 + T2 + 2)) := by
  apply SHT.ite hda hdb (fun σ' e => by rw [e]; exact ⟨hoa, hob⟩)
  · intro σ' ⟨e, h⟩; rw [e] at h; exact absurd h hc
  · exact h2.mono (fun σ' h => h.1) (fun _ h => h) le_rfl

theorem ifEqT {W : ℕ} {a b : Ex} {s1 s2 : St} {σ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {T1 : ℕ} (T2 : ℕ)
    (hda : a.depth ≤ 15) (hdb : b.depth ≤ 15) (hoa : a.ok W σ) (hob : b.ok W σ)
    (hc : a.eval σ = b.eval σ) (h1 : SHT W s1 (· = σ) Q T1) :
    SHT W (St.ifEq a b s1 s2) (· = σ) Q (a.size + b.size + ((b.size + a.size + (T1 + T2 + 2)) + T2 + 2)) := by
  apply SHT.ifEq hda hdb (fun σ' e => by rw [e]; exact ⟨hoa, hob⟩)
  · exact h1.mono (fun σ' h => h.1) (fun _ h => h) le_rfl
  · intro σ' ⟨e, h⟩; rw [e] at h; exact absurd hc h

theorem ifEqF {W : ℕ} {a b : Ex} {s1 s2 : St} {σ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (T1 : ℕ) {T2 : ℕ}
    (hda : a.depth ≤ 15) (hdb : b.depth ≤ 15) (hoa : a.ok W σ) (hob : b.ok W σ)
    (hc : a.eval σ ≠ b.eval σ) (h2 : SHT W s2 (· = σ) Q T2) :
    SHT W (St.ifEq a b s1 s2) (· = σ) Q (a.size + b.size + ((b.size + a.size + (T1 + T2 + 2)) + T2 + 2)) := by
  apply SHT.ifEq hda hdb (fun σ' e => by rw [e]; exact ⟨hoa, hob⟩)
  · intro σ' ⟨e, h⟩; rw [e] at h; exact absurd h hc
  · exact h2.mono (fun σ' h => h.1) (fun _ h => h) le_rfl

theorem ent_decomp (I : ListInstance) (e : ℕ) (he : e < NE I) :
    ∃ v t, v < I.n ∧ t < szN I v ∧ e = eN I v + t := by
  rw [NE_eq] at he
  suffices h : ∀ N, N ≤ I.n → e < eN I N → ∃ v t, v < I.n ∧ t < szN I v ∧ e = eN I v + t from h I.n le_rfl he
  intro N
  induction N with
  | zero => intro _ h; simp [eN] at h
  | succ N ih =>
    intro hN h
    rw [eN_succ] at h
    by_cases h' : e < eN I N
    · exact ih (by omega) h'
    · exact ⟨N, e - eN I N, by omega, by omega, by omega⟩

theorem own_ent (I : ListInstance) (e : ℕ) (he : e < NE I) :
    own I e < I.n ∧ eN I (own I e) ≤ e ∧ e < eN I (own I e) + szN I (own I e) ∧
      val I e = colN I (own I e) (e - eN I (own I e)) := by
  obtain ⟨v, t, hv, ht, rfl⟩ := ent_decomp I e he
  obtain ⟨h1, h2⟩ := ents_at I v t hv ht
  rw [h2, h1]; refine ⟨hv, by omega, by omega, by congr 1; omega⟩

def ENr (e : Ex) : Ex := .rd (.add (.v 75) e)
def DIGr (e : Ex) : Ex := .rd (.add (.v 73) e)
def CHCr (e : Ex) : Ex := .rd (.add (.v 74) e)
def RKr (e : Ex) : Ex := .rd (.add (.v 65) e)
def STr (e : Ex) : Ex := .rd (.add (.v 69) e)
def EOr (e : Ex) : Ex := .rd (.add (.v 62) e)

def ENP : St := MAPL 162 163 (.v 40) (.v 75) (SUML 166 163 167 (.v 162) (.asg 167 (SZr (.v 166))))

def XE (a : ℕ) : Prop := 162 ≤ a ∧ a ≤ 167

def CENP (n : ℕ) : ℕ := forCost n 1 ((2 + forCost n 1 ((SZr (.v 166)).size + 1 + 4)) + (1 + 4))

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ : ℕ → ℤ}

theorem enp_ht (h : CP I inW W σ) :
    SHT W ENP (· = σ) (fun σ' => Fr (fun a => XE a ∨ Slot I 15 a) σ σ' ∧
      AH I σ' 15 I.n (fun u => (eN I u : ℤ))) (CENP I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g15 := zArr_ge I 15
  have l15 := zArr_lt I 15 (by norm_num)
  have hNE := NE_le_zL I
  have hm := map_ht (W := W) 162 163 (.v 40) (.v 75) (SUML 166 163 167 (.v 162) (.asg 167 (SZr (.v 166)))) XE σ
    I.n (zArr I 15) (fun u => (eN I u : ℤ)) (2 + forCost I.n 1 ((SZr (.v 166)).size + 1 + 4)) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun a ha => by unfold XE at ha; omega)
    (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XE]; omega), h.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 75 (by simp only [XE]; omega), h.regs.2 15 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h162 => by
      have h1 : CP I inW W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XE at ha; exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 15 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 (by omega))
      have hs := sum_ht (W := W) 166 163 167 (.v 162) (.asg 167 (SZr (.v 166))) (fun a => XE a ∧ a ≠ 162) σ1 u
        (fun v => (szN I v : ℤ)) ((SZr (.v 166)).size + 1) (by norm_num) (by norm_num)
        (by norm_num) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
        ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩ (by norm_num) (by norm_num) (by simp [Ex.depth])
        (fun σ2 hf2 => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf2 162 (by simp [XE]), h162]⟩)
        (by omega) (fun j hj => by
          have e : ∑ t ∈ Finset.range (j + 1), (szN I t : ℤ) = (eN I (j + 1) : ℤ) := by
            unfold eN; push_cast; rfl
          rw [e, Int.natAbs_natCast]
          have := eN_le_zL I (j + 1) (by omega); omega)
        (fun v hv σ2 hf2 h166 => by
          have h2 : CP I inW W σ2 := h1.fr hf2 (fun a ha => by
            unfold XE at ha; exact reg_not_CPa I a (by omega) (by omega))
          obtain ⟨o1, e1⟩ := sz_eval h2 166 v (by norm_num) h166 (by omega)
          refine (asgE (W := W) 167 (SZr (.v 166)) σ2 (by simp [SZr, Ex.depth]) (by norm_num) o1).mono
            (fun _ h => h) (fun σ' e => ?_) le_rfl
          rw [e]
          refine ⟨fun a ha => ?_, by rw [Function.update_self, e1]⟩
          rw [Function.update_of_ne (fun e' => ha (by rw [e']; simp [XE]))])
      refine hs.mono (fun _ h => h) (fun σ' ⟨hf', hv⟩ => ⟨hf', ?_⟩) (by
        have := forCost_monoN (S := 1) (T := (SZr (.v 166)).size + 1 + 4) hu.le
        simp only [Ex.size] at this ⊢; omega)
      rw [hv]; unfold eN; push_cast; rfl)
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

structure CW (I : ListInstance) (Wl : List ℕ) (W : ℕ) (σ : ℕ → ℤ) : Prop where
  hC : CP I (· ∈ Wl) W σ
  h52 : σ 52 = Wl.length
  hST : AH I σ 9 Wl.length (fun j => (Wl.getD j 0 : ℤ))
  hnd : Wl.Nodup
  hlt : ∀ u ∈ Wl, u < I.n
  hEN : AH I σ 15 I.n (fun u => (eN I u : ℤ))

def CWa (I : ListInstance) (a : ℕ) : Prop := CPa I a ∨ a = 52 ∨ Slot I 9 a ∨ Slot I 15 a

theorem CW.fr {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ0 σ : ℕ → ℤ} (h : CW I Wl W σ0)
    {X : ℕ → Prop} (hf : Fr X σ0 σ) (hX : ∀ a, X a → ¬ CWa I a) : CW I Wl W σ := by
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have hWn : Wl.length ≤ I.n := by
    have := List.toFinset_card_of_nodup h.hnd
    have hs : Wl.toFinset ⊆ Finset.range I.n := fun u hu => Finset.mem_range.mpr (h.hlt u (List.mem_toFinset.mp hu))
    have := Finset.card_le_card hs; simp at this; omega
  refine ⟨h.hC.fr hf (fun a ha h' => hX a ha (Or.inl h')), ?_, h.hST.fr I hf (fun a ha => ?_), h.hnd, h.hlt,
    h.hEN.fr I hf (fun a ha => ?_)⟩
  · rw [hf 52 (fun h' => hX 52 h' (Or.inr (Or.inl rfl)))]; exact h.h52
  · have := hX a ha; unfold CWa Slot at this; omega
  · have := hX a ha; unfold CWa Slot at this; omega

theorem CW.len_le {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ} (h : CW I Wl W σ) : Wl.length ≤ I.n := by
  have := List.toFinset_card_of_nodup h.hnd
  have hs : Wl.toFinset ⊆ Finset.range I.n := fun u hu => Finset.mem_range.mpr (h.hlt u (List.mem_toFinset.mp hu))
  have := Finset.card_le_card hs; simp at this; omega

theorem reg_not_CWa (I : ListInstance) (a : ℕ) (h1 : 76 ≤ a) (h2 : a < 400) (h3 : a ≠ 52) : ¬ CWa I a := by
  have h0 := reg_not_CPa I a h1 h2
  have g9 := zArr_ge I 9; have g15 := zArr_ge I 15
  unfold CWa Slot
  rintro (h | h | h | h)
  · exact h0 h
  · omega
  · omega
  · omega

theorem slot_not_CWa (I : ListInstance) (t : ℕ) (ht : t = 6 ∨ t = 8 ∨ (10 ≤ t ∧ t < 15)) (a : ℕ)
    (h1 : zArr I t ≤ a) (h2 : a < zArr I t + zS I) : ¬ CWa I a := by
  have h0 := slot_not_CPa I t (by omega) a h1 h2
  have g := zArr_ge I t
  have d9 : t < 9 → zArr I t + zS I ≤ zArr I 9 := fun h => zArr_disj I t 9 h
  have d9' : 9 < t → zArr I 9 + zS I ≤ zArr I t := fun h => zArr_disj I 9 t h
  have d15 : t < 15 → zArr I t + zS I ≤ zArr I 15 := fun h => zArr_disj I t 15 h
  unfold CWa Slot
  rintro (h | h | h | h)
  · exact h0 h
  · omega
  · rcases ht with rfl | rfl | ⟨h10, _⟩
    · have := d9 (by norm_num); omega
    · have := d9 (by norm_num); omega
    · have := d9' (by omega); omega
  · have := d15 (by omega); omega

def digit (k idx j : ℕ) : ℕ := idx / k ^ j % k

def DB (k : ℕ) : St := .seq (.asg 163 (STr (.v 162))) (.seq (.wr (.add (.v 73) (.v 163))
  (.mod (.div (.v 160) (.v 161)) (.c k))) (.asg 161 (.mul (.v 161) (.c k))))
def DIGP (k : ℕ) : St := .seq (.asg 161 (.c 1)) (St.forL 162 (.v 52) (DB k))

def XG (a : ℕ) : Prop := 161 ≤ a ∧ a ≤ 163

def CDIGP (n k : ℕ) : ℕ := 2 + forCost n 1 (5 + (((Ex.add (.v 73) (.v 163)).size +
  (Ex.mod (.div (.v 160) (.v 161)) (.c k)).size + 1) + 4))

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ}

theorem st_eval (h : CW I Wl W σ) (ri j : ℕ) (hri : 16 ≤ ri) (hj : σ ri = j) (hjl : j < Wl.length) :
    (STr (.v ri)).ok W σ ∧ (STr (.v ri)).eval σ = (Wl.getD j 0 : ℤ) := by
  have hn := n_lt_zL I
  have hl := h.len_le
  have := rdA_eval h.hC 9 (by norm_num) 69 (h.hC.regs.2 9 (by norm_num)) (by norm_num) ri j hri hj (by omega)
  exact ⟨this.1, by rw [STr, this.2]; exact h.hST j hjl⟩

theorem digp_ht (h : CW I Wl W σ) (k idx : ℕ) (hk : 1 ≤ k) (h160 : σ 160 = idx)
    (hpw : k * k ^ Wl.length + idx < 2 ^ W) :
    SHT W (DIGP k) (· = σ) (fun σ' => Fr (fun a => XG a ∨ Slot I 13 a) σ σ' ∧
      ∀ j, j < Wl.length → σ' (zArr I 13 + Wl.getD j 0) = (digit k idx j : ℤ)) (CDIGP I.n k) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g13 := zArr_ge I 13
  have l13 := zArr_lt I 13 (by norm_num)
  have hWn := h.len_le
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hkp : ∀ j, j ≤ Wl.length → k ^ j ≤ k ^ Wl.length := fun j hj => Nat.pow_le_pow_right hk hj
  have hk1 : ∀ j, 1 ≤ k ^ j := fun j => Nat.one_le_pow _ _ hk
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => Fr (fun a => XG a ∨ Slot I 13 a) σ σ' ∧ σ' 161 = (k ^ j : ℕ) ∧
    ∀ j', j' < j → σ' (zArr I 13 + Wl.getD j' 0) = (digit k idx j' : ℤ)
  have s0 : SHT W (.asg 161 (.c 1)) (· = σ) (fun σ' => Fr (fun a => XG a ∨ Slot I 13 a) σ σ' ∧ σ' 161 = 1) 2 := by
    apply SHT.asg (by simp [Ex.depth]); intro σ' e; rw [e]
    refine ⟨by norm_num, by simp [Ex.ok]; omega, fun a ha => ?_, by simp [Ex.eval]⟩
    rw [Function.update_of_ne (fun e' => ha (Or.inl (by rw [e']; simp [XG])))]
  have sl := SHT.forL (W := W) (i := 162) (hi := .v 52) (body := DB k)
    (P := fun σ' => Fr (fun a => XG a ∨ Slot I 13 a) σ σ' ∧ σ' 161 = 1) Wl.length Inv (Tb := 5 +
      (((Ex.add (.v 73) (.v 163)).size + (Ex.mod (.div (.v 160) (.v 161)) (.c k)).size + 1) + 4))
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ' ⟨h1, h2⟩ => ⟨h1.upd 162 0 (Or.inl (by simp [XG])), by rw [Function.update_of_ne (by norm_num), h2]; simp,
      fun j' hj' => absurd hj' (by omega)⟩)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 52 (by simp [XG, Slot]; have := zArr_ge I 13; omega), h.h52]⟩)
    (fun j σ' z ⟨h1, h2, h3⟩ => ⟨h1.upd 162 z (Or.inl (by simp [XG])), by rw [Function.update_of_ne (by norm_num), h2],
      fun j' hj' => by rw [Function.update_of_ne (by have := zArr_ge I 13; omega)]; exact h3 j' hj'⟩)
    (fun j hj => by
      apply SHT.of_forall''
      rintro σ1 ⟨⟨hf, h161, hd⟩, h162⟩
      have h1 : CW I Wl W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XG at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega)
        · exact slot_not_CWa I 13 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2)
      have hu := h.hlt (Wl.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
      obtain ⟨o1, e1⟩ := st_eval h1 162 j (by norm_num) h162 hj
      set u := Wl.getD j 0 with hu_def
      have s1 := asgE (W := W) 163 (STr (.v 162)) σ1 (by simp [STr, Ex.depth]) (by norm_num) o1
      set σ2 := Function.update σ1 163 ((STr (.v 162)).eval σ1) with hσ2
      have c160 : σ2 160 = idx := by
        rw [hσ2, Function.update_of_ne (by norm_num), hf 160 (by simp [XG, Slot]; have := zArr_ge I 13; omega), h160]
      have c161 : σ2 161 = (k ^ j : ℕ) := by rw [hσ2, Function.update_of_ne (by norm_num), h161]
      have c163 : σ2 163 = u := by rw [hσ2, Function.update_self, e1]
      have c73 : σ2 73 = zArr I 13 := by
        rw [hσ2, Function.update_of_ne (by norm_num)]; exact h1.hC.regs.2 13 (by norm_num)
      have hkj := hkp j hj.le
      have hk1j := hk1 j
      have hdv : ((idx : ℤ) / ((k ^ j : ℕ) : ℤ)) = ((idx / k ^ j : ℕ) : ℤ) := by push_cast; rfl
      have hdl : idx / k ^ j ≤ idx := Nat.div_le_self _ _
      have hdig : ((idx / k ^ j : ℕ) : ℤ) % (k : ℤ) = (digit k idx j : ℤ) := by
        unfold digit; push_cast; rfl
      have hdk : digit k idx j < k := Nat.mod_lt _ (by omega)
      have s2 := wrE (W := W) (.add (.v 73) (.v 163)) (.mod (.div (.v 160) (.v 161)) (.c k)) σ2 (by simp [Ex.depth])
        (by simp [Ex.depth]) (by simp only [Ex.ok, Ex.eval, c73, c163]; refine ⟨by norm_num, by norm_num, by omega⟩)
        (by simp only [Ex.ok, Ex.eval, c160, c161]; rw [hdv, hdig]
            have hkk : k ≤ k * k ^ Wl.length := Nat.le_mul_of_pos_right _ (hk1 _)
            refine ⟨⟨by norm_num, by norm_num, by rw [Int.natAbs_natCast]; omega⟩,
              by rw [Int.natAbs_natCast]; omega, by rw [Int.natAbs_natCast]; omega⟩)
        (by simp only [Ex.eval, c73, c163]; omega)
      set σ3 := Function.update σ2 (Ex.eval σ2 ((Ex.v 73).add (Ex.v 163))).toNat
        (Ex.eval σ2 ((Ex.v 160).div (Ex.v 161) |>.mod (Ex.c k))) with hσ3
      have ad : (Ex.eval σ2 ((Ex.v 73).add (Ex.v 163))).toNat = zArr I 13 + u := by
        simp only [Ex.eval, c73, c163]; omega
      have c161' : σ3 161 = (k ^ j : ℕ) := by rw [hσ3, ad, Function.update_of_ne (by omega), c161]
      have s3 := asgE (W := W) 161 (.mul (.v 161) (.c k)) σ3 (by simp [Ex.depth]) (by norm_num)
        (by simp only [Ex.ok, Ex.eval, c161']; have hkk : k ≤ k * k ^ Wl.length := Nat.le_mul_of_pos_right _ (hk1 _)
            refine ⟨by norm_num, by rw [Int.natAbs_natCast]; omega, ?_⟩
            rw [show ((k ^ j : ℕ) : ℤ) * (k : ℤ) = ((k ^ (j + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
            have := hkp (j + 1) hj; rw [pow_succ] at this ⊢; nlinarith)
      refine (seqE s1 (seqE s2 s3)).mono (fun _ h => h) (fun σ' e => ?_) (by simp [STr, Ex.size])
      rw [e]
      have hnd := h.hnd
      refine ⟨⟨fun a ha => ?_, ?_, fun j' hj' => ?_⟩, ?_⟩
      · have ha1 : a ≠ 161 := fun e' => ha (Or.inl (by rw [e']; simp [XG]))
        have ha3 : a ≠ 163 := fun e' => ha (Or.inl (by rw [e']; simp [XG]))
        have ha2 : a ≠ zArr I 13 + u := fun e' => ha (Or.inr ⟨by omega, by omega⟩)
        rw [Function.update_of_ne ha1, hσ3, ad, Function.update_of_ne ha2, hσ2, Function.update_of_ne ha3]
        exact hf a ha
      · rw [Function.update_self]; simp only [Ex.eval, c161']; push_cast; ring
      · rw [Function.update_of_ne (by omega), hσ3, ad]
        by_cases hjj : j' = j
        · subst hjj; rw [Function.update_self]; simp only [Ex.eval, c160, c161]; rw [hdv, hdig]
        · have hne : Wl.getD j' 0 ≠ u := by
            rw [hu_def, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
            intro e'; exact hjj ((List.Nodup.getElem_inj_iff hnd).mp e')
          rw [Function.update_of_ne (by omega), hσ2, Function.update_of_ne (by omega)]
          exact hd j' (by omega)
      · rw [Function.update_of_ne (by norm_num), hσ3, ad, Function.update_of_ne (by omega), hσ2,
          Function.update_of_ne (by norm_num), h162])
  refine (SHT.seq s0 sl).mono (fun _ h => h) (fun σ' ⟨⟨h1, _, h3⟩, _⟩ => ⟨h1, h3⟩) ?_
  unfold CDIGP; simp only [Ex.size]
  have := forCost_monoN (S := 1) (T := 5 + (((Ex.add (.v 73) (.v 163)).size +
    (Ex.mod (.div (.v 160) (.v 161)) (.c k)).size + 1) + 4)) hWn
  simp only [Ex.size] at this; omega

end

def wA : Ex := .add (.v 74) (.v 164)
def vR : Ex := RKr (.add (ENr (.v 164)) (DIGr (.v 164)))
def CB : St := St.ifEq (WFr (.v 164)) (.c 1)
  (.ite (.add (DIGr (.v 164)) (.c 1)) (SZr (.v 164)) (.wr wA vR) (.wr wA (.c (-1)))) (.wr wA (.c (-1)))
def CHCP : St := St.forL 164 (.v 40) CB

def TW1 : ℕ := wA.size + vR.size + 1
def TW2 : ℕ := wA.size + (Ex.c (-1)).size + 1
def TI : ℕ := (Ex.add (DIGr (.v 164)) (.c 1)).size + (SZr (.v 164)).size + (TW1 + TW2 + 2)
def TB : ℕ := (WFr (.v 164)).size + (Ex.c 1).size + (((Ex.c 1).size + (WFr (.v 164)).size + (TI + TW2 + 2)) + TW2 + 2)
def CCHCP (n : ℕ) : ℕ := forCost n 1 TB

noncomputable def chcV (I : ListInstance) (Wl : List ℕ) (dg : ℕ → ℕ) (z : ℕ) : ℤ :=
  if z ∈ Wl ∧ dg z < szN I z then (rk I (colN I z (dg z)) : ℤ) else -1

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ : ℕ → ℤ}

theorem rdE_eval (h : CP I inW W σ) (t : ℕ) (ht : t < 16) (rb : ℕ) (hrb : σ rb = zArr I t) (hrb16 : 16 ≤ rb)
    (e : Ex) (j : ℕ) (he : e.ok W σ) (hj : e.eval σ = j) (hjl : j < zL I + 2) :
    (Ex.rd (.add (.v rb) e)).ok W σ ∧ (Ex.rd (.add (.v rb) e)).eval σ = σ (zArr I t + j) := by
  obtain ⟨h1, h2, h3⟩ := h.big t ht
  simp only [Ex.ok, Ex.eval, hrb, hj]
  refine ⟨⟨⟨hrb16, he, by omega⟩, by omega⟩, by congr 1⟩

end

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ}

def XC (I : ListInstance) (a : ℕ) : Prop := a = 164 ∨ Slot I 14 a

theorem chcp_ht (h : CP I (· ∈ Wl) W σ) (dg : ℕ → ℕ) (hlt : ∀ u ∈ Wl, u < I.n)
    (hDG : ∀ z ∈ Wl, σ (zArr I 13 + z) = dg z) (hdgW : ∀ z ∈ Wl, dg z + 1 < 2 ^ W)
    (hEN : AH I σ 15 I.n (fun u => (eN I u : ℤ))) :
    SHT W CHCP (· = σ) (fun σ' => Fr (XC I) σ σ' ∧ AH I σ' 14 I.n (chcV I Wl dg)) (CCHCP I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g14 := zArr_ge I 14
  have l14 := zArr_lt I 14 (by norm_num)
  have d1314 := zArr_disj I 13 14 (by norm_num)
  have d1415 := zArr_disj I 14 15 (by norm_num)
  have hNE := NE_le_zL I
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => Fr (XC I) σ σ' ∧ AH I σ' 14 j (chcV I Wl dg)
  have sl := SHT.forL (W := W) (i := 164) (hi := .v 40) (body := CB) (P := (· = σ)) I.n Inv (Tb := TB)
    (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ' e => by
      rw [e]; exact ⟨fun a ha => by rw [Function.update_of_ne (fun e' => ha (Or.inl e'))],
        fun j hj => absurd hj (by omega)⟩)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 40 (by simp [XC, Slot]; omega),
      h.regs.1]⟩)
    (fun j σ' z ⟨h1, h2⟩ => ⟨fun a ha => by
        rw [Function.update_of_ne (fun e' => ha (Or.inl e'))]; exact h1 a ha,
      fun j' hj' => by rw [Function.update_of_ne (by omega)]; exact h2 j' hj'⟩)
    (fun j hj => by
      apply SHT.of_forall''
      rintro σ1 ⟨⟨hf, hd⟩, h164⟩
      have h1 : CP I (· ∈ Wl) W σ1 := h.fr hf (fun a ha => by
        rcases ha with rfl | ha
        · exact reg_not_CPa I 164 (by norm_num) (by norm_num)
        · exact slot_not_CPa I 14 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)
      have r74 : σ1 74 = zArr I 14 := h1.regs.2 14 (by norm_num)
      have hDG1 : ∀ z ∈ Wl, σ1 (zArr I 13 + z) = dg z := fun z hz => by
        have := hlt z hz; have := zArr_ge I 13
        rw [hf _ (by rintro (e' | ⟨e1, e2⟩) <;> omega)]; exact hDG z hz
      have hEN1 : AH I σ1 15 I.n (fun u => (eN I u : ℤ)) := hEN.fr I hf (fun a ha => by
        rcases ha with rfl | ⟨e1, e2⟩
        · have := zArr_ge I 15; omega
        · omega)
      obtain ⟨owf, ewf⟩ := wf_eval h1 164 j (by norm_num) h164 hj

      have owA : wA.ok W σ1 := by simp only [wA, Ex.ok, Ex.eval, r74, h164]; refine ⟨by norm_num, by norm_num, by omega⟩
      have ewA : (wA.eval σ1).toNat = zArr I 14 + j := by simp only [wA, Ex.eval, r74, h164]; omega
      have ewA16 : 16 ≤ wA.eval σ1 := by simp only [wA, Ex.eval, r74, h164]; omega
      have post : ∀ v : ℤ, v = chcV I Wl dg j → Inv (j + 1) (Function.update σ1 (wA.eval σ1).toNat v) ∧
          Function.update σ1 (wA.eval σ1).toNat v 164 = j := fun v hv => by
        rw [ewA]
        refine ⟨⟨fun a ha => ?_, fun j' hj' => ?_⟩, ?_⟩
        · rw [Function.update_of_ne (fun e' => ha (Or.inr ⟨by omega, by omega⟩))]; exact hf a ha
        · by_cases hjj : j' = j
          · subst hjj; rw [Function.update_self, hv]
          · rw [Function.update_of_ne (by omega)]; exact hd j' (by omega)
        · rw [Function.update_of_ne (by omega), h164]
      have sM : SHT W (.wr wA (.c (-1))) (· = σ1) (fun σ' => Inv (j + 1) σ' ∧ σ' 164 = j) TW2 → True := fun _ => trivial
      clear sM
      by_cases hin : j ∈ Wl
      · rw [if_pos hin] at ewf
        have hdg := hDG1 j hin
        have hdgw := hdgW j hin
        have oD : (DIGr (.v 164)).ok W σ1 ∧ (DIGr (.v 164)).eval σ1 = (dg j : ℤ) := by
          have := rdA_eval h1 13 (by norm_num) 73 (h1.regs.2 13 (by norm_num)) (by norm_num) 164 j (by norm_num) h164 (by omega)
          exact ⟨this.1, by rw [DIGr, this.2, hdg]⟩
        obtain ⟨osz, esz⟩ := sz_eval h1 164 j (by norm_num) h164 hj
        have oa : (Ex.add (DIGr (.v 164)) (.c 1)).ok W σ1 := by
          simp only [Ex.ok, Ex.eval]; rw [oD.2]
          refine ⟨oD.1, by simp; omega, ?_⟩
          rw [show ((dg j : ℤ) + 1) = ((dg j + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega
        refine ifEqT (W := W) TW2 (by simp [WFr, Ex.depth]) (by simp [Ex.depth]) owf (by simp [Ex.ok]; omega)
          (by rw [ewf]; simp [Ex.eval]) ?_
        by_cases hlt2 : dg j < szN I j
        · have he := ent_lt (I := I) j (dg j) hj hlt2
          have oE : (ENr (.v 164)).ok W σ1 ∧ (ENr (.v 164)).eval σ1 = (eN I j : ℤ) := by
            have := rdA_eval h1 15 (by norm_num) 75 (h1.regs.2 15 (by norm_num)) (by norm_num) 164 j (by norm_num) h164 (by omega)
            exact ⟨this.1, by rw [ENr, this.2]; exact hEN1 j hj⟩
          have oI : (Ex.add (ENr (.v 164)) (DIGr (.v 164))).ok W σ1 ∧
              (Ex.add (ENr (.v 164)) (DIGr (.v 164))).eval σ1 = ((eN I j + dg j : ℕ) : ℤ) := by
            simp only [Ex.ok, Ex.eval]; rw [oE.2, oD.2]; push_cast
            refine ⟨⟨oE.1, oD.1, by omega⟩, rfl⟩
          have oR := rdE_eval h1 5 (by norm_num) 65 (h1.regs.2 5 (by norm_num)) (by norm_num) _ _ oI.1 oI.2 (by omega)
          have eR : vR.eval σ1 = chcV I Wl dg j := by
            rw [vR, RKr, oR.2, h1.hB.hRK _ he, rkZ, (ents_at I j (dg j) hj hlt2).1, chcV, if_pos ⟨hin, hlt2⟩]
          refine iteT (W := W) TW2 (by simp [DIGr, Ex.depth]) (by simp [SZr, Ex.depth]) oa osz
            (by simp only [Ex.eval]; rw [oD.2, esz]; push_cast; omega) ?_
          refine (wrE (W := W) wA vR σ1 (by simp [wA, Ex.depth]) (by simp [vR, RKr, ENr, DIGr, Ex.depth]) owA ?_ ewA16).mono
            (fun _ h => h) (fun σ' e => by rw [e]; exact post _ eR) le_rfl
          refine ⟨oR.1.1, ?_⟩
          simp only [Ex.ok] at oR ⊢
          exact oR.1.2
        · refine iteF (W := W) TW1 (by simp [DIGr, Ex.depth]) (by simp [SZr, Ex.depth]) oa osz
            (by simp only [Ex.eval]; rw [oD.2, esz]; push_cast; omega) ?_
          refine (wrE (W := W) wA (.c (-1)) σ1 (by simp [wA, Ex.depth]) (by simp [Ex.depth]) owA
            (by simp [Ex.ok]; omega) ewA16).mono (fun _ h => h) (fun σ' e => by
              rw [e]; exact post _ (by simp [Ex.eval, chcV, hlt2])) le_rfl
      · rw [if_neg hin] at ewf
        refine ifEqF (W := W) TI (by simp [WFr, Ex.depth]) (by simp [Ex.depth]) owf (by simp [Ex.ok]; omega)
          (by rw [ewf]; simp [Ex.eval]) ?_
        refine (wrE (W := W) wA (.c (-1)) σ1 (by simp [wA, Ex.depth]) (by simp [Ex.depth]) owA
          (by simp [Ex.ok]; omega) ewA16).mono (fun _ h => h) (fun σ' e => by
            rw [e]; exact post _ (by simp [Ex.eval, chcV, hin])) le_rfl)
  exact sl.mono (fun _ h => h) (fun σ' ⟨h1, _⟩ => h1) le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def kpV (I : ListInstance) (Wl : List ℕ) (dg : ℕ → ℕ) (e : ℕ) : ℤ :=
  if own I e ∈ Wl then (if e - eN I (own I e) = dg (own I e) then 1 else 0)
  else if ((Finset.range I.n).filter (fun z => adjN I (own I e) z ∧ chcV I Wl dg z = (rk I (val I e) : ℤ))).card = 0
    then 1 else 0

def KIN : St := .seq (IEQ 186 (CHCr (.v 184)) (RKr (.v 180))) (.asg 185 (.mul (ADJ 182 184) (.v 186)))
def KNW : St := .seq (SUML 184 183 185 (.v 40) KIN) (IEQ 181 (.v 183) (.c 0))
def KWB : St := IEQ 181 (.sub (.v 180) (ENr (.v 182))) (DIGr (.v 182))
def KB : St := .seq (.asg 182 (EOr (.v 180))) (St.ifEq (WFr (.v 182)) (.c 1) KWB KNW)
def KEP : St := MAPL 180 181 (.v 41) (.v 71) KB

def XK (a : ℕ) : Prop := 180 ≤ a ∧ a ≤ 186

def TKIN : ℕ := cIEQ (CHCr (.v 184)) (RKr (.v 180)) + ((Ex.mul (ADJ 182 184) (.v 186)).size + 1)
def TKNW (n : ℕ) : ℕ := (2 + forCost n 1 (TKIN + 4)) + cIEQ (.v 183) (.c 0)
def TKWB : ℕ := cIEQ (.sub (.v 180) (ENr (.v 182))) (DIGr (.v 182))
def TKB (n : ℕ) : ℕ := ((EOr (.v 180)).size + 1) + ((WFr (.v 182)).size + (Ex.c 1).size +
  (((Ex.c 1).size + (WFr (.v 182)).size + (TKWB + TKNW n + 2)) + TKNW n + 2))
def CKEP (n NE : ℕ) : ℕ := forCost NE 1 (TKB n + ((Ex.v 71).size + 4))

structure KC (I : ListInstance) (Wl : List ℕ) (dg : ℕ → ℕ) (W : ℕ) (σ : ℕ → ℤ) : Prop where
  hC : CP I (· ∈ Wl) W σ
  hlt : ∀ u ∈ Wl, u < I.n
  hDG : ∀ z ∈ Wl, σ (zArr I 13 + z) = dg z
  hdgW : ∀ z ∈ Wl, dg z + 1 < 2 ^ W
  hEN : AH I σ 15 I.n (fun u => (eN I u : ℤ))
  hCH : AH I σ 14 I.n (chcV I Wl dg)

theorem KC.fr {I : ListInstance} {Wl : List ℕ} {dg : ℕ → ℕ} {W : ℕ} {σ0 σ : ℕ → ℤ} (h : KC I Wl dg W σ0)
    {X : ℕ → Prop} (hf : Fr X σ0 σ) (hX : ∀ a, X a → (76 ≤ a ∧ a < 400) ∨ Slot I 11 a ∨ Slot I 10 a) :
    KC I Wl dg W σ := by
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have d1 := zArr_disj I 10 13 (by norm_num); have d2 := zArr_disj I 11 13 (by norm_num)
  have d3 := zArr_disj I 13 14 (by norm_num); have d4 := zArr_disj I 14 15 (by norm_num)
  have g := zArr_ge I 10
  have d5 := zArr_disj I 10 11 (by norm_num)
  refine ⟨h.hC.fr hf (fun a ha => ?_), h.hlt, fun z hz => ?_, h.hdgW, h.hEN.fr I hf (fun a ha => ?_),
    h.hCH.fr I hf (fun a ha => ?_)⟩
  · rcases hX a ha with h' | h' | h'
    · exact reg_not_CPa I a h'.1 h'.2
    · exact slot_not_CPa I 11 (Or.inr ⟨by norm_num, by norm_num⟩) a h'.1 h'.2
    · exact slot_not_CPa I 10 (Or.inr ⟨by norm_num, by norm_num⟩) a h'.1 h'.2
  · have := h.hlt z hz
    rw [hf _ (fun ha => by rcases hX _ ha with h' | h' | h' <;> unfold Slot at * <;> omega)]; exact h.hDG z hz
  · rcases hX a ha with h' | h' | h' <;> unfold Slot at * <;> omega
  · rcases hX a ha with h' | h' | h' <;> unfold Slot at * <;> omega

section
variable {I : ListInstance} {Wl : List ℕ} {dg : ℕ → ℕ} {W : ℕ} {σ : ℕ → ℤ}

theorem kin_ht (h : KC I Wl dg W σ) (e u z : ℕ) (he : e < NE I) (hu : u < I.n) (hz : z < I.n)
    (h180 : σ 180 = e) (h182 : σ 182 = u) (h184 : σ 184 = z) :
    SHT W KIN (· = σ) (fun σ' => Fr (fun a => a = 185 ∨ a = 186) σ σ' ∧
      σ' 185 = if adjN I u z ∧ chcV I Wl dg z = (rk I (val I e) : ℤ) then 1 else 0) TKIN := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hNE := NE_le_zL I
  have oC := rdA_eval h.hC 14 (by norm_num) 74 (h.hC.regs.2 14 (by norm_num)) (by norm_num) 184 z (by norm_num) h184 (by omega)
  have oR := rdA_eval h.hC 5 (by norm_num) 65 (h.hC.regs.2 5 (by norm_num)) (by norm_num) 180 e (by norm_num) h180 (by omega)
  have eC : (CHCr (.v 184)).eval σ = chcV I Wl dg z := by rw [CHCr, oC.2]; exact h.hCH z hz
  have eR : (RKr (.v 180)).eval σ = (rk I (val I e) : ℤ) := by rw [RKr, oR.2]; exact h.hC.hB.hRK e he
  have s1 := ieq_ht (W := W) 186 (CHCr (.v 184)) (RKr (.v 180)) (by norm_num) (by simp [CHCr, Ex.depth])
    (by simp [RKr, Ex.depth]) σ ⟨oC.1, oR.1⟩ hW0
  set σ1 := Function.update σ 186 (if (CHCr (.v 184)).eval σ = (RKr (.v 180)).eval σ then 1 else 0) with hσ1
  have hfr1 : Fr (fun a => a = 186) σ σ1 := fun a ha => Function.update_of_ne ha _ _
  have h1 : CP I (· ∈ Wl) W σ1 := h.hC.fr hfr1 (fun a ha => by subst ha; exact reg_not_CPa I _ (by norm_num) (by norm_num))
  obtain ⟨oA, eA⟩ := adj_eval h1 182 184 u z (by norm_num) (by norm_num)
    (by rw [hfr1 182 (by norm_num), h182]) (by rw [hfr1 184 (by norm_num), h184]) hu hz
  have v186 : σ1 186 = if chcV I Wl dg z = (rk I (val I e) : ℤ) then 1 else 0 := by
    rw [hσ1, Function.update_self, eC, eR]
  have s2 := asgE (W := W) 185 (.mul (ADJ 182 184) (.v 186)) σ1 (by simp [ADJ, Ex.depth]) (by norm_num)
    (by simp only [Ex.ok, Ex.eval, eA, v186]; refine ⟨oA, by norm_num, ?_⟩; split_ifs <;> simp [hW0])
  refine (seqE s1 s2).mono (fun _ h => h) (fun σ' e' => ⟨fun a ha => ?_, ?_⟩) (by unfold TKIN; simp)
  · rw [e', Function.update_of_ne (fun h' => ha (Or.inl h')), hfr1 a (fun h' => ha (Or.inr h'))]
  · rw [e', Function.update_self]; simp only [Ex.eval, eA, v186]
    by_cases a1 : adjN I u z <;> by_cases a2 : chcV I Wl dg z = (rk I (val I e) : ℤ) <;> simp [a1, a2]

theorem kb_ht (h : KC I Wl dg W σ) (e : ℕ) (he : e < NE I) (h180 : σ 180 = e) :
    SHT W KB (· = σ) (fun σ' => Fr (fun a => XK a ∧ a ≠ 180) σ σ' ∧ σ' 181 = kpV I Wl dg e) (TKB I.n) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hz0 := zArr_lt I 0 (by norm_num); have hz0' := zArr_ge I 0; have hzs0 : zS I = zL I + 2 := rfl
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hNE := NE_le_zL I
  obtain ⟨hu, hle, hlt', hval⟩ := own_ent I e he
  set u := own I e with hu_def
  have oO := rdA_eval h.hC 2 (by norm_num) 62 (h.hC.regs.2 2 (by norm_num)) (by norm_num) 180 e (by norm_num) h180 (by omega)
  have s1 := asgE (W := W) 182 (EOr (.v 180)) σ (by simp [EOr, Ex.depth]) (by norm_num) oO.1
  have eO : (EOr (.v 180)).eval σ = (u : ℤ) := by rw [EOr, oO.2]; exact h.hC.hB.hR.hEO e he
  set σ1 := Function.update σ 182 ((EOr (.v 180)).eval σ) with hσ1
  have hfr1 : Fr (fun a => a = 182) σ σ1 := fun a ha => Function.update_of_ne ha _ _
  have h1 : KC I Wl dg W σ1 := h.fr hfr1 (fun a ha => Or.inl ⟨by omega, by omega⟩)
  have c182 : σ1 182 = u := by rw [hσ1, Function.update_self, eO]
  have c180 : σ1 180 = e := by rw [hfr1 180 (by norm_num), h180]
  obtain ⟨owf, ewf⟩ := wf_eval h1.hC 182 u (by norm_num) c182 hu
  have main : SHT W (St.ifEq (WFr (.v 182)) (.c 1) KWB KNW) (· = σ1)
      (fun σ' => Fr (fun a => XK a ∧ a ≠ 180) σ1 σ' ∧ σ' 181 = kpV I Wl dg e)
      ((WFr (.v 182)).size + (Ex.c 1).size + (((Ex.c 1).size + (WFr (.v 182)).size + (TKWB + TKNW I.n + 2)) +
        TKNW I.n + 2)) := by
    by_cases hin : u ∈ Wl
    · rw [if_pos hin] at ewf
      refine ifEqT (W := W) (TKNW I.n) (by simp [WFr, Ex.depth]) (by simp [Ex.depth]) owf (by simp [Ex.ok]; omega)
        (by rw [ewf]; simp [Ex.eval]) ?_
      have oE := rdA_eval h1.hC 15 (by norm_num) 75 (h1.hC.regs.2 15 (by norm_num)) (by norm_num) 182 u (by norm_num) c182 (by omega)
      have oD := rdA_eval h1.hC 13 (by norm_num) 73 (h1.hC.regs.2 13 (by norm_num)) (by norm_num) 182 u (by norm_num) c182 (by omega)
      have eE : (ENr (.v 182)).eval σ1 = (eN I u : ℤ) := by rw [ENr, oE.2]; exact h1.hEN u hu
      have eD : (DIGr (.v 182)).eval σ1 = (dg u : ℤ) := by rw [DIGr, oD.2]; exact h1.hDG u hin
      have hdgw := h1.hdgW u hin
      refine (ieq_ht (W := W) 181 (.sub (.v 180) (ENr (.v 182))) (DIGr (.v 182)) (by norm_num) (by simp [ENr, Ex.depth])
        (by simp [DIGr, Ex.depth]) σ1 ⟨?_, oD.1⟩ hW0).mono (fun _ h => h) (fun σ' e' => ⟨fun a ha => ?_, ?_⟩) le_rfl
      · have := zArr_lt I 0 (by norm_num); have hzs : zS I = zL I + 2 := rfl
        simp only [Ex.ok, Ex.eval, eE, c180]
        refine ⟨by norm_num, oE.1, ?_⟩
        rw [show (e : ℤ) - (eN I u : ℤ) = ((e - eN I u : ℕ) : ℤ) by push_cast [hle]; ring, Int.natAbs_natCast]; omega
      · rw [e', Function.update_of_ne (fun h' => ha ⟨by rw [h']; simp [XK], by rw [h']; norm_num⟩)]
      · rw [e', Function.update_self]; simp only [Ex.eval, eE, eD, c180]; rw [kpV, if_pos hin]
        rw [show (e : ℤ) - (eN I u : ℤ) = ((e - eN I u : ℕ) : ℤ) by push_cast [hle]; ring]
        simp only [Nat.cast_inj]; rfl
    · rw [if_neg hin] at ewf
      refine ifEqF (W := W) TKWB (by simp [WFr, Ex.depth]) (by simp [Ex.depth]) owf (by simp [Ex.ok]; omega)
        (by rw [ewf]; simp [Ex.eval]) ?_
      let p : ℕ → Prop := fun z => adjN I u z ∧ chcV I Wl dg z = (rk I (val I e) : ℤ)
      have hs := sum_ht (W := W) 184 183 185 (.v 40) KIN (fun a => 183 ≤ a ∧ a ≤ 186) σ1 I.n
        (fun z => if p z then 1 else 0) TKIN (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by simp [Ex.depth])
        (fun σ2 hf2 => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf2 40 (by omega), h1.hC.regs.1]⟩)
        (by omega) (fun j hj => by have := sum_ind_abs I.n (j + 1) p; omega)
        (fun z hz σ2 hf2 h184 => by
          have h2 : KC I Wl dg W σ2 := h1.fr hf2 (fun a ha => Or.inl ⟨by omega, by omega⟩)
          refine (kin_ht h2 e u z he hu hz (by rw [hf2 180 (by omega), c180]) (by rw [hf2 182 (by omega), c182])
            h184).mono (fun _ h => h) (fun σ' ⟨hf', hv⟩ => ⟨fun a ha => hf' a (fun h' => ha (by omega)), hv⟩) le_rfl)
      refine SHT.seq hs ?_
      apply SHT.of_forall''
      rintro σ2 ⟨hf2, h183⟩
      refine (ieq_ht (W := W) 181 (.v 183) (.c 0) (by norm_num) (by simp [Ex.depth]) (by simp [Ex.depth]) σ2
        ⟨by simp [Ex.ok], by simp [Ex.ok]⟩ hW0).mono (fun _ h => h) (fun σ' e' => ⟨fun a ha => ?_, ?_⟩) le_rfl
      · rw [e', Function.update_of_ne (fun h' => ha ⟨by rw [h']; simp [XK], by rw [h']; norm_num⟩)]
        exact hf2 a (fun h' => ha ⟨⟨by omega, by omega⟩, by omega⟩)
      · rw [e', Function.update_self]; have hc : (∑ t ∈ Finset.range I.n, if p t then (1 : ℤ) else 0) = (((Finset.range I.n).filter p).card : ℤ) :=
          sum_ind_card' I.n p
        simp only [Ex.eval, h183, hc, Nat.cast_eq_zero]; rw [kpV, if_neg hin]
  refine (seqE s1 main).mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => ?_, hv⟩) (by unfold TKB; omega)
  rw [hf a ha, hfr1 a (fun h' => ha ⟨by rw [h']; simp [XK], by rw [h']; norm_num⟩)]

theorem kep_ht (h : KC I Wl dg W σ) :
    SHT W KEP (· = σ) (fun σ' => Fr (fun a => XK a ∨ Slot I 11 a) σ σ' ∧
      AH I σ' 11 (NE I) (kpV I Wl dg)) (CKEP I.n (NE I)) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g11 := zArr_ge I 11
  have l11 := zArr_lt I 11 (by norm_num)
  have hNE := NE_le_zL I
  have hm := map_ht (W := W) 180 181 (.v 41) (.v 71) KB XK σ (NE I) (zArr I 11) (kpV I Wl dg) (TKB I.n)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by unfold XK at ha; omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 41 (by simp only [XK]; omega), h.hC.hB.hR.h41],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 71 (by simp only [XK]; omega), h.hC.regs.2 11 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun e he σ1 hf h180 => by
      have h1 : KC I Wl dg W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XK at ha; exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨ha.1, by omega⟩))
      exact kb_ht h1 e he h180)
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) (by unfold CKEP; rfl)

end

def EFP : St := MAPL 180 181 (.v 40) (.v 70) (.asg 181 (WFr (.v 180)))
def CEFP (n : ℕ) : ℕ := forCost n 1 (((WFr (.v 180)).size + 1) + ((Ex.v 70).size + 4))

section
variable {I : ListInstance} {inW : ℕ → Prop} {W : ℕ} {σ : ℕ → ℤ}

theorem efp_ht (h : CP I inW W σ) :
    SHT W EFP (· = σ) (fun σ' => Fr (fun a => XK a ∨ Slot I 10 a) σ σ' ∧
      AH I σ' 10 I.n (fun u => if inW u then 1 else 0)) (CEFP I.n) := by
  have hW := h.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g10 := zArr_ge I 10
  have l10 := zArr_lt I 10 (by norm_num)
  have hm := map_ht (W := W) 180 181 (.v 40) (.v 70) (.asg 181 (WFr (.v 180))) XK σ I.n (zArr I 10)
    (fun u => if inW u then 1 else 0) ((WFr (.v 180)).size + 1)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (fun a ha => by unfold XK at ha; omega) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ' hf => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 40 (by simp only [XK]; omega), h.regs.1],
      by simp [Ex.ok], by simp only [Ex.eval]; rw [hf 70 (by simp only [XK]; omega), h.regs.2 10 (by norm_num)]⟩)
    (by omega) (by omega) (by omega)
    (fun u hu σ1 hf h180 => by
      have h1 : CP I inW W σ1 := h.fr hf (fun a ha => by
        rcases ha with ha | ha
        · unfold XK at ha; exact reg_not_CPa I a (by omega) (by omega)
        · exact slot_not_CPa I 10 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 (by omega))
      obtain ⟨o1, e1⟩ := wf_eval h1 180 u (by norm_num) h180 hu
      refine (asgE (W := W) 181 (WFr (.v 180)) σ1 (by simp [WFr, Ex.depth]) (by norm_num) o1).mono
        (fun _ h => h) (fun σ' e => ?_) le_rfl
      rw [e]
      refine ⟨fun a ha => ?_, by rw [Function.update_self, e1]⟩
      rw [Function.update_of_ne (fun e' => ha ⟨by rw [e']; simp [XK], by rw [e']; norm_num⟩)])
  refine hm.mono (fun _ h => h) (fun σ' ⟨hf, hv⟩ => ⟨fun a ha => hf a (fun h' => ha (by
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h'.1, by omega⟩)), fun j hj => hv j hj⟩) (by unfold CEFP; rfl)

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def dgOf (k idx : ℕ) (Wl : List ℕ) (z : ℕ) : ℕ := digit k idx (Wl.idxOf z)

noncomputable def kpOf (I : ListInstance) (Wl : List ℕ) (k idx : ℕ) (e : ℕ) : Prop :=
  kpV I Wl (dgOf k idx Wl) e = 1

theorem kpV_01 (I : ListInstance) (Wl : List ℕ) (dg : ℕ → ℕ) (e : ℕ) :
    kpV I Wl dg e = if kpV I Wl dg e = 1 then 1 else 0 := by
  unfold kpV; split_ifs <;> simp_all

def EXS (k : ℕ) : St := .seq (DIGP k) (.seq CHCP (.seq KEP (.seq EFP (.seq GENC (.asg 20 (.v 43))))))

noncomputable def CEXS (I : ListInstance) (k : ℕ) : ℕ :=
  CDIGP I.n k + (CCHCP I.n + (CKEP I.n (NE I) + (CEFP I.n + (CGENC I.n (zL I) + 2))))

def XS' (I : ListInstance) (cur a : ℕ) : Prop := (161 ≤ a ∧ a ≤ 164) ∨ (180 ≤ a ∧ a ≤ 186) ∨
  (130 ≤ a ∧ a ≤ 139) ∨ a = 20 ∨ Slot I 10 a ∨ Slot I 11 a ∨ Slot I 13 a ∨ Slot I 14 a ∨ cur ≤ a

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ}

theorem exs_ht (h : CW I Wl W σ) (k idx cur : ℕ) (hk : 1 ≤ k) (h160 : σ 160 = idx) (h43 : σ 43 = cur)
    (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ a = 0) (hroom : cur + 2 * zL I + 100 < 2 ^ W)
    (hpw : k * k ^ Wl.length + idx < 2 ^ W) :
    SHT W (EXS k) (· = σ) (fun σ' => Fr (XS' I cur) σ σ' ∧
      BuildPost (yG I (· ∈ Wl) (kpOf I Wl k idx)) cur σ') (CEXS I k) := by
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have g10 := zArr_ge I 10
  have d10 := zArr_disj I 10 11 (by norm_num); have d11 := zArr_disj I 11 13 (by norm_num)
  have d13 := zArr_disj I 13 14 (by norm_num); have d14 := zArr_lt I 14 (by norm_num)
  have hNE := NE_le_zL I
  have hWl := h.len_le
  set dg := dgOf k idx Wl with hdg
  have hkW : k < 2 ^ W := by
    have : 1 ≤ k ^ Wl.length := Nat.one_le_pow _ _ hk
    nlinarith
  have s1 := digp_ht h k idx hk h160 hpw
  refine SHT.seq s1 ?_
  apply SHT.of_forall''
  rintro σ1 ⟨hf1, hdig⟩
  have c1 : CW I Wl W σ1 := h.fr hf1 (fun a ha => by
    rcases ha with ha | ha
    · unfold XG at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega)
    · exact slot_not_CWa I 13 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2)
  have hDG : ∀ z ∈ Wl, σ1 (zArr I 13 + z) = dg z := fun z hz => by
    have hi := List.idxOf_lt_length_of_mem hz
    have e := hdig _ hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi] at e
    exact e
  have hdgW : ∀ z ∈ Wl, dg z + 1 < 2 ^ W := fun z _ => by
    have : dg z < k := Nat.mod_lt _ (by omega)
    omega
  have s2 := chcp_ht c1.hC dg c1.hlt hDG hdgW c1.hEN
  refine SHT.seq s2 ?_
  apply SHT.of_forall''
  rintro σ2 ⟨hf2, hch⟩
  have kc : KC I Wl dg W σ2 := by
    have hc := c1.hC.fr hf2 (fun a ha => by
      rcases ha with rfl | ha
      · exact reg_not_CPa I 164 (by norm_num) (by norm_num)
      · exact slot_not_CPa I 14 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)
    refine ⟨hc, c1.hlt, fun z hz => ?_, hdgW, c1.hEN.fr I hf2 (fun a ha => ?_), hch⟩
    · have := c1.hlt z hz
      rw [hf2 _ (fun ha => by unfold XC Slot at ha; omega)]; exact hDG z hz
    · have := zArr_disj I 14 15 (by norm_num); unfold XC Slot at ha; omega
  have s3 := kep_ht kc
  refine SHT.seq s3 ?_
  apply SHT.of_forall''
  rintro σ3 ⟨hf3, hke⟩
  have c3 : CP I (· ∈ Wl) W σ3 := kc.hC.fr hf3 (fun a ha => by
    rcases ha with ha | ha
    · unfold XK at ha; exact reg_not_CPa I a (by omega) (by omega)
    · exact slot_not_CPa I 11 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)
  have s4 := efp_ht c3
  refine SHT.seq s4 ?_
  apply SHT.of_forall''
  rintro σ4 ⟨hf4, hef⟩
  have c4 : CP I (· ∈ Wl) W σ4 := c3.fr hf4 (fun a ha => by
    rcases ha with ha | ha
    · unfold XK at ha; exact reg_not_CPa I a (by omega) (by omega)
    · exact slot_not_CPa I 10 (Or.inr ⟨by norm_num, by norm_num⟩) a ha.1 ha.2)

  have F4 : Fr (fun a => (161 ≤ a ∧ a ≤ 164) ∨ (180 ≤ a ∧ a ≤ 186) ∨ Slot I 10 a ∨ Slot I 11 a ∨
      Slot I 13 a ∨ Slot I 14 a) σ σ4 :=
    (((hf1.trans hf2).trans hf3).trans hf4).mono (fun a ha => by
      simp only [XG, XC, XK, Slot] at ha ⊢; omega)
  have hz0 : zArr I 14 + zS I ≤ zN0 I := d14
  have h43' : σ4 43 = cur := by rw [F4 43 (by unfold Slot; omega), h43]
  have hGP : GPre I (· ∈ Wl) (kpOf I Wl k idx) cur W σ4 := by
    refine ⟨c4.hB, h43', hd, fun a ha => ?_, hroom, fun v hv => hef v hv, fun e he => ?_⟩
    · rw [F4 a (by unfold Slot; omega)]; exact hfresh a ha
    · rw [hf4 _ (fun ha => by
        rcases ha with ha | ha
        · unfold XK at ha; omega
        · unfold Slot at ha; omega), hke e he]
      by_cases hh : kpV I Wl dg e = 1
      · rw [if_pos (show kpOf I Wl k idx e from hh), hh]
      · rw [if_neg (show ¬ kpOf I Wl k idx e from hh), kpV_01, if_neg hh]
  have s5 := genc_ht hGP
  refine SHT.seq s5 ?_
  apply SHT.of_forall''
  rintro σ5 ⟨hf5, hlen, hval⟩
  have h43'' : σ5 43 = cur := by rw [hf5 43 (by omega), h43']
  apply SHT.asg (by simp [Ex.depth])
  intro σ6 e6
  rw [e6]
  refine ⟨by norm_num, by simp [Ex.ok], fun a ha => ?_, ?_⟩
  · have ha20 : a ≠ 20 := fun e' => ha (Or.inr (Or.inr (Or.inr (Or.inl e'))))
    rw [Function.update_of_ne ha20, hf5 a (fun h' => ha (by
      rcases h' with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))))]
    exact F4 a (fun h' => ha (by
      unfold XS'
      rcases h' with h' | h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))))
  · apply buildPost_of
    · rw [Function.update_self]; simp only [Ex.eval, h43'']
    · rw [Function.update_of_ne (by omega), hlen]
    · intro j
      rw [Function.update_of_ne (by omega)]; exact hval j

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def EXB (k : ℕ) (P : Program) : PS := .seq (.st (EXS k)) (.seq (.call P) (.st CPOST))

noncomputable def yI (I : ListInstance) (Wl : List ℕ) (k idx : ℕ) : List ℤ := yG I (· ∈ Wl) (kpOf I Wl k idx)

noncomputable def f44 : (ℕ → ℤ) → ℝ := fun σ => if σ 44 = 1 then 1 else 0

theorem f44_inv : Inv16 f44 := Inv16_of' (fun a => a = 44) (fun a h => by omega)
  (fun σ σ' h => by simp only [f44, h 44 rfl])

noncomputable def gEX (P : Program) (y : List ℤ) (By : ℕ) (b : ℤ) : ℝ :=
  ex By (fun d => if outputAfter P noOracle d y By = [1] ∨ b = 1 then 1 else 0)

theorem small_not_XS' (I : ListInstance) (cur a : ℕ) (ha : a < 130) (h20 : a ≠ 20) (hc : 130 ≤ cur) :
    ¬ XS' I cur a := by
  have := zArr_ge I 10; have := zArr_ge I 11; have := zArr_ge I 13; have := zArr_ge I 14
  unfold XS' Slot; omega

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ}

theorem exb_ht (k : ℕ) (P : Program) (q : Polynomial ℕ) (By E STEP cur idx : ℕ) (σ0 : ℕ → ℤ)
    (h : CW I Wl W σ0) (hk : 1 ≤ k) (h160 : σ0 160 = idx) (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP)
    (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0) (hpw : k * k ^ Wl.length + idx < 2 ^ W)
    (hR : AllRunsBounded P q (yI I Wl k idx) By) (hqE : q.eval (bitSize (yI I Wl k idx)) ≤ E)
    (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP) (hroom : 4 * (2 ^ E + cur + CPof P) + 4 < 2 ^ W)
    (hroom2 : cur + STEP + 2 * zL I + 100 < 2 ^ W) :
    PSHT W (EXB k P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → ¬ (XS' I cur a ∨ a = 43 ∨ a = 44) → σ a = σ0 a) ∧
        σ 43 = (cur + STEP : ℕ) ∧ (∀ a, cur + STEP ≤ a → σ a = 0) ∧
        ∃ d : Fin By → Bool,
          σ 44 = if outputAfter P noOracle (extendCoins d) (yI I Wl k idx) By = [1] then 1 else σ0 44)
      f44 (fun _ => gEX P (yI I Wl k idx) By (σ0 44)) (0 + By) (CEXS I k + CCALL P By) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hly : (yI I Wl k idx).length ≤ zL I := len_yG
  let hmid : (ℕ → ℤ) → ℝ := fun σ => gEX P (yI I Wl k idx) By (σ 44)
  have hmidI : Inv16 hmid := Inv16_of' (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [hmid, h 44 rfl])
  have s1 : PSHT W (.st (EXS k)) (· = σ0)
      (fun σ => Fr (XS' I cur) σ0 σ ∧ BuildPost (yI I Wl k idx) cur σ) hmid (fun _ => hmid σ0) 0 (CEXS I k) := by
    apply PSHT.st _ hmidI (Inv16.const _)
    rintro σ' rfl
    refine (exs_ht h k idx cur hk h160 h43 hd hfresh (by omega) hpw).mono (fun _ h => h)
      (fun σ ⟨hf, hb⟩ => ⟨⟨hf, hb⟩, le_of_eq ?_⟩) le_rfl
    simp only [hmid]; rw [hf 44 (small_not_XS' I cur _ (by norm_num) (by norm_num) (by omega))]
  refine PSHT.seq s1 (PSHT.of_forall3 (fun σ1 ⟨hf1, hb1⟩ => ?_))
  have c43 : σ1 43 = cur := by rw [hf1 43 (small_not_XS' I cur _ (by norm_num) (by norm_num) (by omega)), h43]
  have c45 : σ1 45 = STEP := by rw [hf1 45 (small_not_XS' I cur _ (by norm_num) (by norm_num) (by omega)), h45]
  have c44 : σ1 44 = σ0 44 := hf1 44 (small_not_XS' I cur _ (by norm_num) (by norm_num) (by omega))
  have hc := callw P (yI I Wl k idx) By q cur STEP E σ1 hb1 c43 c45 (by omega) hR hqE (by omega) hroom
    (by omega) f44 (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [f44, h 44 rfl])
    (fun o => if o = [1] ∨ σ1 44 = 1 then 1 else 0) (fun o => by
      have e44 : postS cur STEP σ1 (o = [1]) 44 = if o = [1] then 1 else σ1 44 := by
        simp only [postS]; rw [Function.update_of_ne (by norm_num), Function.update_self]; congr
      simp only [f44, e44]
      by_cases ho : o = [1]
      · simp [ho]
      · simp [ho])
  refine hc.mono (fun _ h => h) (fun σ ⟨hfr, h43', _, hz', d, hd'⟩ => ⟨fun a ha hX => ?_, h43', hz', d, ?_⟩)
    f44_inv f44_inv (Inv16.const _) hmidI (fun _ _ => le_rfl) (fun σ e => by
      subst e; simp only [hmid, gEX, c44]; exact le_rfl) le_rfl le_rfl
  · have hlt : a < cur := by
      by_contra hc'; exact hX (Or.inl (by unfold XS'; right; right; right; right; right; right; right; right; omega))
    rw [hfr a ha hlt (fun e => hX (Or.inr (Or.inl e))) (fun e => hX (Or.inr (Or.inr e)))]
    exact hf1 a (fun e => hX (Or.inl e))
  · rw [hd', c44]

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem rdb_no_one {α : Type*} {P : Program} {p q : Polynomial ℕ} {enc : α → List ℤ} {nv : α → ℕ}
    {Dom Yes : α → Prop} {T : α → ℝ} {ηY : ℕ → ℝ}
    (h : RandDecidesBy P p q enc nv Dom Yes T ηY zeroErr) (a : α) (hD : Dom a)
    (d : Fin (budget p (enc a) (T a)) → Bool)
    (ho : outputAfter P noOracle (extendCoins d) (enc a) (budget p (enc a) (T a)) = [1]) : Yes a := by
  by_contra hY
  have h1 := (h a hD).2.2 hY
  simp only [zeroErr, sub_zero] at h1
  unfold coinFrac at h1
  have hpos : (0 : ℝ) < 2 ^ (budget p (enc a) (T a)) := by positivity
  rw [le_div_iff₀ hpos, one_mul] at h1
  have hc : (Finset.univ.filter fun c : Fin (budget p (enc a) (T a)) → Bool =>
      outputAfter P noOracle (extendCoins c) (enc a) (budget p (enc a) (T a)) = [0]).card =
        (Finset.univ : Finset (Fin (budget p (enc a) (T a)) → Bool)).card := by
    apply le_antisymm (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast h1
  rw [Finset.card_filter_eq_iff] at hc
  have h2 := hc d (Finset.mem_univ _)
  rw [ho] at h2
  simp at h2

theorem gY_L (I : ListInstance) (ef kp : ℕ → Prop) (v : Fin I.n) :
    (gY I ef kp).L v = ((renI I).L v).filter (fun c => KE (renI I) kp v.val c) := rfl

theorem gY_G (I : ListInstance) (ef kp : ℕ → Prop) : (gY I ef kp).G = mG I.G ef := rfl

theorem colN_surj' (I : ListInstance) (v c : ℕ) (hc : c ∈ LN I v) : ∃ k, k < szN I v ∧ colN I v k = c := by
  have hm : c ∈ (LN I v).sort (· ≤ ·) := (Finset.mem_sort _).mpr hc
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hm
  refine ⟨k, by rw [Finset.length_sort] at hk; exact hk, ?_⟩
  unfold colN; rw [List.getD_eq_getElem _ _ hk, e]

theorem colorable_gY_iff (I : ListInstance) (ef kp : ℕ → Prop) : ListColorable (gY I ef kp) ↔
    ∃ c : Fin I.n → ℕ, (∀ v : Fin I.n, c v ∈ (renI I).L v ∧ KE (renI I) kp v.val (c v)) ∧
      ∀ u v, I.G.Adj u v → (ef u.val ↔ ef v.val) → c u ≠ c v := by
  constructor
  · rintro ⟨c, h1, h2⟩
    refine ⟨c, fun v => ?_, fun u v a b => h2 u v ⟨a, b⟩⟩
    have := h1 v
    simp only [gY, gI, Finset.mem_filter] at this
    exact this
  · rintro ⟨c, h1, h2⟩
    refine ⟨c, fun v => ?_, fun u v a => h2 u v a.1 a.2⟩
    simp only [gY, gI, Finset.mem_filter]
    exact h1 v

theorem kpOf_ent (I : ListInstance) (Wl : List ℕ) (k idx v t : ℕ) (hv : v < I.n) (ht : t < szN I v) :
    kpOf I Wl k idx (eN I v + t) ↔
      (v ∈ Wl → t = dgOf k idx Wl v) ∧ (v ∉ Wl → ∀ z, z < I.n → adjN I v z →
        chcV I Wl (dgOf k idx Wl) z ≠ (rk I (colN I v t) : ℤ)) := by
  obtain ⟨h1, h2⟩ := ents_at I v t hv ht
  unfold kpOf kpV
  rw [h2, h1, show eN I v + t - eN I v = t by omega]
  by_cases hW : v ∈ Wl
  · simp only [if_pos hW]
    constructor
    · intro h; refine ⟨fun _ => ?_, fun h' => absurd hW h'⟩
      by_contra hc; rw [if_neg hc] at h; exact absurd h (by norm_num)
    · rintro ⟨h, _⟩; rw [if_pos (h hW)]
  · simp only [if_neg hW]
    constructor
    · intro h
      refine ⟨fun h' => absurd h' hW, fun _ z hz ha he => ?_⟩
      by_cases hc : ((Finset.range I.n).filter (fun z => adjN I v z ∧
          chcV I Wl (dgOf k idx Wl) z = (rk I (colN I v t) : ℤ))).card = 0
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
        exact hc (Finset.mem_range.mpr hz) ⟨ha, he⟩
      · rw [if_neg hc] at h; exact absurd h (by norm_num)
    · rintro ⟨_, h⟩
      rw [if_pos]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z hz ⟨ha, he⟩
      exact h hW z (Finset.mem_range.mp hz) ha he

theorem resid_sound (I : ListInstance) (Wl : List ℕ) (k idx : ℕ)
    (h : ListColorable (gY I (· ∈ Wl) (kpOf I Wl k idx))) : ListColorable I := by
  rw [← colorable_renI]
  obtain ⟨c, hc1, hc2⟩ := (colorable_gY_iff I _ _).mp h
  refine ⟨c, fun v => (hc1 v).1, fun u v huv => ?_⟩
  by_cases hs : (u.val ∈ Wl ↔ v.val ∈ Wl)
  · exact hc2 u v huv hs
  · have key : ∀ a b : Fin I.n, I.G.Adj a b → a.val ∉ Wl → b.val ∈ Wl → c a ≠ c b := by
      intro a b hab ha hb
      obtain ⟨t, ht, e1, k1⟩ := (hc1 a).2
      obtain ⟨t', ht', e2, k2⟩ := (hc1 b).2
      rw [szN_renI] at ht ht'
      rw [eN_renI] at k1 k2
      rw [colN_renI I _ _ ht] at e1
      rw [colN_renI I _ _ ht'] at e2
      have k1' := (kpOf_ent I Wl k idx a.val t a.isLt ht).mp k1
      have k2' := (kpOf_ent I Wl k idx b.val t' b.isLt ht').mp k2
      have ht'd : t' = dgOf k idx Wl b.val := k2'.1 hb
      have hch : chcV I Wl (dgOf k idx Wl) b.val = (rk I (colN I b.val t') : ℤ) := by
        unfold chcV; rw [if_pos ⟨hb, by rw [← ht'd]; exact ht'⟩, ht'd]
      have := k1'.2 ha b.val b.isLt ⟨a.isLt, b.isLt, hab⟩
      intro he
      apply this
      rw [hch, e2, e1, he]
    by_cases hu : u.val ∈ Wl
    · have hv : v.val ∉ Wl := fun hv => hs ⟨fun _ => hv, fun _ => hu⟩
      exact fun he => key v u huv.symm hv hu he.symm
    · have hv : v.val ∈ Wl := by by_contra hv; exact hs ⟨fun h => absurd h hu, fun h => absurd h hv⟩
      exact key u v huv hu hv

def idxL (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + k * idxL k l

theorem idxL_lt (k : ℕ) (hk : 1 ≤ k) : ∀ l : List ℕ, (∀ a ∈ l, a < k) → idxL k l < k ^ l.length
  | [] => fun _ => by simp [idxL]
  | a :: l => fun h => by
    have h1 := idxL_lt k hk l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 := h a List.mem_cons_self
    simp only [idxL, List.length_cons, pow_succ]
    nlinarith

theorem digit_idxL (k : ℕ) (hk : 1 ≤ k) : ∀ l : List ℕ, (∀ a ∈ l, a < k) → ∀ j, j < l.length →
    digit k (idxL k l) j = l.getD j 0
  | [] => fun _ j hj => by simp at hj
  | a :: l => fun h j hj => by
    have h2 := h a List.mem_cons_self
    unfold digit idxL
    rcases j with _ | j
    · simp only [pow_zero, Nat.div_one, List.getD_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    · have ih := digit_idxL k hk l (fun b hb => h b (List.mem_cons_of_mem _ hb)) j (by simpa using hj)
      unfold digit at ih
      simp only [List.getD_cons_succ]
      rw [pow_succ, mul_comm (k ^ j) k, ← Nat.div_div_eq_div_mul,
        show (a + k * idxL k l) / k = idxL k l by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]]
      exact ih

theorem resid_complete (I : ListInstance) (Wl : List ℕ) (k : ℕ) (hk : 1 ≤ k) (hML : MaxListLE k I)
    (hnd : Wl.Nodup) (hlt : ∀ u ∈ Wl, u < I.n) (hc : ListColorable I) :
    ∃ idx, idx < k ^ Wl.length ∧ ListColorable (gY I (· ∈ Wl) (kpOf I Wl k idx)) := by
  obtain ⟨w, hw1, hw2⟩ := hc
  have hpos : ∀ v : Fin I.n, ∃ t, t < szN I v.val ∧ colN I v.val t = w v := by
    intro v
    apply colN_surj'
    have := hw1 v
    unfold LN; rw [dif_pos v.isLt]; exact this
  choose pf hpf1 hpf2 using hpos
  let P : ℕ → ℕ := fun z => if h : z < I.n then pf ⟨z, h⟩ else 0
  have hPk : ∀ z, P z < k ∨ ¬ z < I.n := by
    intro z
    by_cases h : z < I.n
    · left
      have h1 : pf ⟨z, h⟩ < szN I z := hpf1 ⟨z, h⟩
      have h2 := hML ⟨z, h⟩
      have : szN I z = (I.L ⟨z, h⟩).card := by unfold szN LN; rw [dif_pos h]
      simp only [P, dif_pos h]; omega
    · right; exact h
  let l := Wl.map P
  have hl : ∀ a ∈ l, a < k := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
    rcases hPk z with h | h
    · exact h
    · exact absurd (hlt z hz) h
  refine ⟨idxL k l, by simpa [l] using idxL_lt k hk l hl, ?_⟩
  have hdg : ∀ z ∈ Wl, dgOf k (idxL k l) Wl z = P z := by
    intro z hz
    have hi := List.idxOf_lt_length_of_mem hz
    unfold dgOf
    rw [digit_idxL k hk l hl _ (by simpa [l] using hi)]
    simp only [l]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
  have hwc : ∀ v : Fin I.n, w v ∈ colSet I := fun v => L_sub_colSet I v _ (hw1 v)
  refine (colorable_gY_iff I _ _).mpr ⟨fun v => rk I (w v), fun v => ?_, fun u v huv _ => ?_⟩
  · refine ⟨Finset.mem_image_of_mem _ (hw1 v), pf v, by rw [szN_renI]; exact hpf1 v, ?_, ?_⟩
    · rw [colN_renI I _ _ (hpf1 v), hpf2 v]
    · rw [eN_renI, kpOf_ent I Wl k _ v.val (pf v) v.isLt (hpf1 v)]
      refine ⟨fun hv => ?_, fun hv z hz ha he => ?_⟩
      · rw [hdg v.val hv]; simp only [P]; rw [dif_pos (show (v : ℕ) < I.n from v.isLt)]
      · unfold chcV at he
        split_ifs at he with hzz
        · rw [hdg z hzz.1] at he
          have hPz : P z = pf ⟨z, hz⟩ := by simp [P, hz]
          rw [hPz, hpf2 ⟨z, hz⟩, hpf2 v] at he
          have he' : rk I (w ⟨z, hz⟩) = rk I (w v) := by exact_mod_cast he
          have := rk_inj I _ _ (hwc _) (hwc _) he'
          obtain ⟨_, _, hadj⟩ := ha
          exact hw2 v ⟨z, hz⟩ hadj this.symm
  · intro he
    exact hw2 u v huv (rk_inj I _ _ (hwc u) (hwc v) he)

theorem maxList_gY (k : ℕ) (I : ListInstance) (ef kp : ℕ → Prop) (h : MaxListLE k I) :
    MaxListLE k (gY I ef kp) := by
  intro v
  have e : (gY I ef kp).L v = ((renI I).L v).filter (fun c => KE (renI I) kp v.val c) := rfl
  rw [e]
  calc _ ≤ ((renI I).L v).card := Finset.card_filter_le _ _
    _ ≤ k := (maxList_renI k I).mpr h v

theorem degree_mG (I : ListInstance) (inW : ℕ → Prop) (v : Fin I.n) :
    (mG I.G inW).degree v = degW I inW v.val := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold degW
  apply Finset.card_bij (fun (a : Fin I.n) _ => a.val)
  · intro a ha
    rw [SimpleGraph.mem_neighborFinset] at ha
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨a.isLt, ⟨v.isLt, a.isLt, ha.1⟩, ha.2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbn, ⟨_, _, hadj⟩, hiff⟩ := hb
    exact ⟨⟨b, hbn⟩, by rw [SimpleGraph.mem_neighborFinset]; exact ⟨hadj, hiff⟩, rfl⟩

theorem bounded_gY (I : ListInstance) (inW kp : ℕ → Prop) (α : ℝ) (Dl : ℕ)
    (h : α * I.n ≤ lowW I inW Dl) : IsBoundedGraph α (Dl : ℝ) (gY I inW kp).G := by
  unfold IsBoundedGraph
  rw [gY_G]
  refine le_trans h (le_of_eq ?_)
  congr 1
  unfold lowW
  symm
  apply Finset.card_bij (fun (a : Fin I.n) _ => a.val)
  · intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    simp only [Finset.mem_filter, Finset.mem_range]
    have e := degree_mG I inW a
    have : (degW I inW a.val : ℝ) ≤ Dl := by rw [← e]; exact ha'
    exact ⟨a.isLt, by exact_mod_cast this⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    refine ⟨⟨b, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have e := degree_mG I inW ⟨b, hb.1⟩
    have : ((mG I.G inW).degree ⟨b, hb.1⟩ : ℝ) ≤ Dl := by rw [e]; exact_mod_cast hb.2
    exact this

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def KWP (k : ℕ) : St := .seq (.asg 169 (.c 1)) (St.forL 168 (.v 52) (.asg 169 (.mul (.v 169) (.c k))))
def EXIT (k : ℕ) (P : Program) : PS := .seq (.st (KWP k)) (PS.forL 160 (.v 169) (EXB k P))

def CKWP (n k : ℕ) : ℕ := 2 + forCost n 1 ((Ex.mul (.v 169) (.c k)).size + 1)

theorem gEX_one (P : Program) (y : List ℤ) (B : ℕ) : gEX P y B 1 = 1 := by
  unfold gEX; simp [ex_const]

theorem gEX_eq (P : Program) (y : List ℤ) (B : ℕ) (b : ℤ) (hb : b ≠ 1) :
    gEX P y B b = coinFrac P y B (· = [1]) := by
  rw [coinFrac_eq_pr]; unfold gEX pr; apply ex_congr; intro c; simp [hb]

theorem gEX_nonneg (P : Program) (y : List ℤ) (B : ℕ) (b : ℤ) : 0 ≤ gEX P y B b := by
  unfold gEX ex; apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg; intro c _; dsimp only; split_ifs <;> norm_num

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ}

theorem kwp_ht (σ : ℕ → ℤ) (k L : ℕ) (hk : 1 ≤ k) (h52 : σ 52 = L) (hW : k * k ^ L + L + 2 < 2 ^ W) :
    SHT W (KWP k) (· = σ) (fun σ' => (∀ a, a ≠ 168 → a ≠ 169 → σ' a = σ a) ∧ σ' 169 = (k ^ L : ℕ))
      (CKWP L k) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hkp : ∀ j, j ≤ L → k ^ j ≤ k ^ L := fun j hj => Nat.pow_le_pow_right hk hj
  have s0 : SHT W (.asg 169 (.c 1)) (· = σ) (fun σ' => (∀ a, a ≠ 168 → a ≠ 169 → σ' a = σ a) ∧ σ' 169 = 1) 2 := by
    apply SHT.asg (by simp [Ex.depth]); intro σ' e; rw [e]
    refine ⟨by norm_num, by simp [Ex.ok]; omega, fun a h1 h2 => by rw [Function.update_of_ne h2], by simp [Ex.eval]⟩
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ' => (∀ a, a ≠ 168 → a ≠ 169 → σ' a = σ a) ∧ σ' 169 = (k ^ j : ℕ)
  have sl := SHT.forL (W := W) (i := 168) (hi := .v 52) (body := .asg 169 (.mul (.v 169) (.c k)))
    (P := fun σ' => (∀ a, a ≠ 168 → a ≠ 169 → σ' a = σ a) ∧ σ' 169 = 1) L Inv
    (Tb := (Ex.mul (.v 169) (.c k)).size + 1) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ' ⟨h1, h2⟩ => ⟨fun a ha hb => by rw [Function.update_of_ne ha]; exact h1 a ha hb,
      by rw [Function.update_of_ne (by norm_num), h2]; simp⟩)
    (fun j σ' _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.1 52 (by norm_num) (by norm_num), h52]⟩)
    (fun j σ' z ⟨h1, h2⟩ => ⟨fun a ha hb => by rw [Function.update_of_ne ha]; exact h1 a ha hb,
      by rw [Function.update_of_ne (by norm_num), h2]⟩)
    (fun j hj => by
      apply SHT.asg (by simp [Ex.depth])
      rintro σ' ⟨⟨h1, h2⟩, h3⟩
      have := hkp (j + 1) hj
      refine ⟨by norm_num, ?_, ⟨fun a ha hb => by rw [Function.update_of_ne hb]; exact h1 a ha hb, ?_⟩, ?_⟩
      · simp only [Ex.ok, Ex.eval, h2]
        have hkk : k ≤ k * k ^ L := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hk)
        refine ⟨by norm_num, by simp; omega, ?_⟩
        rw [show ((k ^ j : ℕ) : ℤ) * (k : ℤ) = ((k ^ (j + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
        have : k ^ L ≤ k * k ^ L := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Function.update_self]; simp only [Ex.eval, h2]; push_cast; ring
      · rw [Function.update_of_ne (by norm_num), h3])
  exact (SHT.seq s0 sl).mono (fun _ h => h) (fun σ' ⟨h, _⟩ => h) (by unfold CKWP; simp [Ex.size])

theorem small_not_CWa (I : ListInstance) (a : ℕ) (h1 : a < 60) (h2 : a ≠ 16) (h3 : a ≠ 40) (h4 : a ≠ 41)
    (h5 : a ≠ 42) (h6 : a ≠ 52) : ¬ CWa I a := by
  have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2; have := zArr_ge I 3; have := zArr_ge I 4
  have := zArr_ge I 5; have := zArr_ge I 7; have := zArr_ge I 9; have := zArr_ge I 15
  unfold CWa CPa BaseA GBa Slot; omega

theorem reg_not_XS' (I : ListInstance) (cur a : ℕ) (h1 : a < 400) (h2 : ¬ (161 ≤ a ∧ a ≤ 164))
    (h3 : ¬ (180 ≤ a ∧ a ≤ 186)) (h4 : ¬ (130 ≤ a ∧ a ≤ 139)) (h5 : a ≠ 20) (hc : 400 ≤ cur) :
    ¬ XS' I cur a := by
  have := zArr_ge I 10; have := zArr_ge I 11; have := zArr_ge I 13; have := zArr_ge I 14
  unfold XS' Slot; omega

theorem room_aux (cur A S B E2 zl cp W2 : ℕ) (hjK : A + S ≤ B) (hroom : 4 * (E2 + cur + B + cp) + 2 * zl + 200 < W2) :
    cur + A + S + 2 * zl + 100 < W2 ∧ 4 * (E2 + (cur + A) + cp) + 4 < W2 := by omega

def XEX (I : ListInstance) (cur a : ℕ) : Prop :=
  XS' I cur a ∨ a = 43 ∨ a = 44 ∨ a = 160 ∨ a = 168 ∨ a = 169

theorem CW.fr16 {σ0 σ : ℕ → ℤ} (h : CW I Wl W σ0) {X : ℕ → Prop}
    (hf : ∀ a, 16 ≤ a → ¬ X a → σ a = σ0 a) (hX : ∀ a, X a → ¬ CWa I a) : CW I Wl W σ := by
  refine h.fr (X := fun a => X a ∨ a < 16) (fun a ha => hf a (by omega) (fun h' => ha (Or.inl h')))
    (fun a ha => ?_)
  rcases ha with ha | ha
  · exact hX a ha
  · exact small_not_CWa I a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem XEX_not_CWa (cur a : ℕ) (hc : zN0 I ≤ cur) (ha : XEX I cur a) : ¬ CWa I a := by
  have hzs : zS I = zL I + 2 := rfl
  rcases ha with ha | ha | ha | ha | ha | ha
  · unfold XS' at ha
    rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha
    · exact reg_not_CWa I a (by omega) (by omega) (by omega)
    · exact reg_not_CWa I a (by omega) (by omega) (by omega)
    · exact reg_not_CWa I a (by omega) (by omega) (by omega)
    · subst ha; exact small_not_CWa I 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact slot_not_CWa I 10 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2
    · exact slot_not_CWa I 11 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2
    · exact slot_not_CWa I 13 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2
    · exact slot_not_CWa I 14 (Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)) a ha.1 ha.2
    · have := zArr_lt I 15 (by norm_num)
      have hl : ∀ t, t < 16 → zArr I t + zS I ≤ zN0 I := fun t ht => zArr_lt I t ht
      have := hl 0 (by norm_num); have := hl 1 (by norm_num); have := hl 2 (by norm_num)
      have := hl 3 (by norm_num); have := hl 4 (by norm_num); have := hl 5 (by norm_num)
      have := hl 7 (by norm_num); have := hl 9 (by norm_num); have := zArr_ge I 0
      unfold CWa CPa BaseA GBa Slot; omega
  · subst ha; exact small_not_CWa I _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · subst ha; exact small_not_CWa I _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  all_goals (subst ha; exact reg_not_CWa I _ (by norm_num) (by norm_num) (by norm_num))

theorem rdb_no_one' {α : Type*} {P : Program} {p q : Polynomial ℕ} {enc : α → List ℤ} {nv : α → ℕ}
    {Dom Yes : α → Prop} {T : α → ℝ} {ηY : ℕ → ℝ}
    (h : RandDecidesBy P p q enc nv Dom Yes T ηY zeroErr) (a : α) (hD : Dom a) (B' : ℕ)
    (hB : budget p (enc a) (T a) ≤ B') (d : Fin B' → Bool)
    (ho : outputAfter P noOracle (extendCoins d) (enc a) B' = [1]) : Yes a := by
  by_contra hY
  have h1 := (h a hD).2.2 hY
  simp only [zeroErr, sub_zero] at h1
  rw [← (allRuns_extend P q (enc a) _ B' hB (h a hD).1 (· = [0])).2] at h1
  unfold coinFrac at h1
  have hpos : (0 : ℝ) < 2 ^ B' := by positivity
  rw [le_div_iff₀ hpos, one_mul] at h1
  have hc : (Finset.univ.filter fun c : Fin B' → Bool =>
      outputAfter P noOracle (extendCoins c) (enc a) B' = [0]).card =
        (Finset.univ : Finset (Fin B' → Bool)).card := by
    apply le_antisymm (Finset.card_le_card (Finset.filter_subset _ _))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast h1
  rw [Finset.card_filter_eq_iff] at hc
  have h2 := hc d (Finset.mem_univ _)
  rw [ho] at h2
  simp at h2

noncomputable def gL (cc : ℕ → ℝ) (j : ℕ) : (ℕ → ℤ) → ℝ := fun σ => if σ 44 = 1 then 1 else cc j

theorem exit_core (k : ℕ) (hk : 1 ≤ k) (P : Program) (p q : Polynomial ℕ) (C α : ℝ) (Dl : ℕ)
    (hdec : RandDecidesBy P p q encList ListInstance.n (fun J => MaxListLE k J ∧ IsBoundedGraph α (Dl : ℝ) J.G)
      ListColorable (fun J => C ^ J.n) (expErr 1) zeroErr)
    (Bx E STEP cur : ℕ) (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (hML : MaxListLE k I)
    (hlow : α * I.n ≤ lowW I (· ∈ Wl) Dl)
    (hBx : ∀ idx, budget p (yI I Wl k idx) (C ^ I.n) ≤ Bx)
    (hqE : ∀ idx, q.eval (bitSize (yI I Wl k idx)) ≤ E)
    (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP) (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0)
    (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + cur + k ^ Wl.length * STEP + CPof P) + 2 * zL I + 200 < 2 ^ W)
    (hpw : 2 * (k * k ^ Wl.length) + Wl.length + 2 < 2 ^ W)
    (cc : ℕ → ℝ) (hc1 : ∀ j, cc j ≤ 1)
    (hstep : ∀ j, j < k ^ Wl.length →
      cc j ≤ cc (j + 1) + (1 - cc (j + 1)) * coinFrac P (yI I Wl k j) Bx (· = [1])) :
    PSHT W (EXIT k P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → ¬ XEX I cur a → σ a = σ0 a) ∧ σ 43 = (cur + k ^ Wl.length * STEP : ℕ) ∧
        (∀ a, cur + k ^ Wl.length * STEP ≤ a → σ a = 0) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)))
      (gL cc (k ^ Wl.length)) (fun _ => gL cc 0 σ0)
      (0 + k ^ Wl.length * (0 + Bx)) (CKWP Wl.length k + forCost (k ^ Wl.length) (Ex.v 169).size (CEXS I k + CCALL P Bx)) := by
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hWl := h.len_le
  have hKW1 : 1 ≤ k ^ Wl.length := Nat.one_le_pow _ _ hk
  have hkKW : k ^ Wl.length ≤ k * k ^ Wl.length := Nat.le_mul_of_pos_left _ (by omega)
  have hgI : ∀ j, Inv16 (gL cc j) := fun j => Inv16_of' (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [gL, h 44 rfl])
  have hDom : ∀ idx, MaxListLE k (gY I (· ∈ Wl) (kpOf I Wl k idx)) ∧
      IsBoundedGraph α (Dl : ℝ) (gY I (· ∈ Wl) (kpOf I Wl k idx)).G :=
    fun idx => ⟨maxList_gY k I _ _ hML, bounded_gY I _ _ α Dl hlow⟩

  have s1 : PSHT W (.st (KWP k)) (· = σ0)
      (fun σ => (∀ a, a ≠ 168 → a ≠ 169 → σ a = σ0 a) ∧ σ 169 = ((k ^ Wl.length) : ℕ)) (gL cc 0) (fun _ => gL cc 0 σ0)
      0 (CKWP Wl.length k) := by
    apply PSHT.st _ (hgI 0) (Inv16.const _)
    rintro σ' rfl
    refine (kwp_ht σ' k Wl.length hk h.h52 (by omega)).mono (fun _ h => h) (fun σ ⟨hf, hv⟩ =>
      ⟨⟨hf, hv⟩, le_of_eq ?_⟩) le_rfl
    simp only [gL, hf 44 (by norm_num) (by norm_num)]
  refine PSHT.seq s1 (PSHT.of_forall3 (fun σK ⟨hfK, hK169⟩ => ?_))
  have hK : ∀ a, 16 ≤ a → ¬ XEX I cur a → σK a = σ0 a := fun a _ ha =>
    hfK a (fun e => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))
      (fun e => ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))))
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => CW I Wl W σ ∧ σ 169 = ((k ^ Wl.length) : ℕ) ∧
    σ 43 = (cur + j * STEP : ℕ) ∧ σ 45 = STEP ∧ (∀ a, cur + j * STEP ≤ a → σ a = 0) ∧
    (∀ a, 16 ≤ a → ¬ XEX I cur a → σ a = σ0 a) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I))
  have hXE : ∀ c' a, zN0 I ≤ c' → XS' I c' a ∨ a = 43 ∨ a = 44 → ¬ CWa I a := fun c' a hc ha =>
    XEX_not_CWa c' a hc (ha.elim Or.inl (fun h => Or.inr (h.elim (fun e => Or.inl e) (fun e => Or.inr (Or.inl e)))))
  have hl := PSHT.forL (W := W) (i := 160) (hi := .v 169) (body := EXB k P)
    (P := fun σ => (∀ a, a ≠ 168 → a ≠ 169 → σ a = σ0 a) ∧ σ 169 = ((k ^ Wl.length) : ℕ) ∧ σ = σK) (k ^ Wl.length) Inv (gL cc)
    (Kb := 0 + Bx) (Tb := CEXS I k + CCALL P Bx) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ ⟨hf, h169, e⟩ => by
      subst e
      have hfr : ∀ a, a ≠ 160 → a ≠ 168 → a ≠ 169 → Function.update σ 160 0 a = σ0 a := fun a h1 h2 h3 => by
        rw [Function.update_of_ne h1]; exact hf a h2 h3
      refine ⟨h.fr (X := fun a => a = 160 ∨ a = 168 ∨ a = 169) (fun a ha => hfr a (fun e => ha (Or.inl e))
          (fun e => ha (Or.inr (Or.inl e))) (fun e => ha (Or.inr (Or.inr e))))
          (fun a ha => by rcases ha with rfl | rfl | rfl <;> exact reg_not_CWa I _ (by norm_num) (by norm_num) (by norm_num)),
        by rw [Function.update_of_ne (by norm_num), h169],
        by rw [hfr 43 (by norm_num) (by norm_num) (by norm_num), h43]; simp,
        by rw [hfr 45 (by norm_num) (by norm_num) (by norm_num), h45],
        fun a ha => by rw [hfr a (by omega) (by omega) (by omega)]; exact hfresh a (by omega),
        fun a h16 ha => by
          rw [Function.update_of_ne (fun e => ha (Or.inr (Or.inr (Or.inr (Or.inl e)))))]
          exact hK a h16 ha,
        Or.inl (by rw [hfr 44 (by norm_num) (by norm_num) (by norm_num)])⟩)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp only [Ex.eval]; rw [hI.2.1]⟩)
    (fun j σ z hI => by
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hI
      refine ⟨c1.fr (X := fun a => a = 160) (fun a ha => Function.update_of_ne ha _ _)
          (fun a ha => by subst ha; exact reg_not_CWa I _ (by norm_num) (by norm_num) (by norm_num)),
        by rw [Function.update_of_ne (by norm_num), c2], by rw [Function.update_of_ne (by norm_num), c3],
        by rw [Function.update_of_ne (by norm_num), c4],
        fun a ha => by rw [Function.update_of_ne (by omega)]; exact c5 a ha,
        fun a h16 ha => by
          rw [Function.update_of_ne (fun e => ha (Or.inr (Or.inr (Or.inr (Or.inl e)))))]
          exact c6 a h16 ha,
        by rw [Function.update_of_ne (by norm_num)]; exact c7⟩)
    hgI (fun j σ z => by simp only [gL]; rw [Function.update_of_ne (by norm_num)])
    (fun j hj => by
      apply PSHT.of_forall3
      rintro σ1 ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, c160⟩
      have hjK : j * STEP + STEP ≤ (k ^ Wl.length) * STEP := by
        have := Nat.mul_le_mul_right STEP (show j + 1 ≤ (k ^ Wl.length) by omega); rw [add_mul, one_mul] at this; exact this
      have hR : AllRunsBounded P q (yI I Wl k j) Bx :=
        (allRuns_extend P q _ _ Bx (hBx j) (hdec _ (hDom j)).1 (· = [1])).1
      obtain ⟨hr2, hr1⟩ := room_aux cur (j * STEP) STEP (k ^ Wl.length * STEP) (2 ^ E) (zL I) (CPof P) (2 ^ W)
        hjK hroom
      have hr3 : k * k ^ Wl.length + j < 2 ^ W := by
        have : j < k * k ^ Wl.length := by omega
        omega
      have e := exb_ht (W := W) k P q Bx E STEP (cur + j * STEP) j σ1 c1 hk c160 c3 c4 (by omega) c5
        hr3 hR (hqE j) hST hr1 hr2
      have e' := PSHT.affine e (cc (j + 1)) (1 - cc (j + 1)) (by linarith [hc1 (j + 1)])
      refine e'.mono (fun _ h => h) (fun σ ⟨hfr, h43', hz', d, hd'⟩ => ?_) ?_ (hgI _) (Inv16.const _) (hgI _)
        (fun σ _ => le_of_eq ?_) (fun σ e2 => ?_) le_rfl le_rfl
      · have hf16 : ∀ a, 16 ≤ a → ¬ (XS' I (cur + j * STEP) a ∨ a = 43 ∨ a = 44) → σ a = σ1 a := hfr
        have cwσ : CW I Wl W σ := c1.fr16 hf16 (fun a ha => hXE _ a (by omega) ha)
        have nx : ∀ a, ¬ XS' I (cur + j * STEP) a → a ≠ 43 → a ≠ 44 → 16 ≤ a → σ a = σ1 a :=
          fun a h1 h2 h3 h4 => hf16 a h4 (fun h' => h'.elim h1 (fun h'' => h''.elim h2 h3))
        have small : ∀ a, 16 ≤ a → a < 130 → a ≠ 20 → a ≠ 43 → a ≠ 44 → σ a = σ1 a := fun a h1 h2 h3 h4 h5 =>
          nx a (small_not_XS' I _ a h2 h3 (by omega)) h4 h5 h1
        refine ⟨⟨cwσ, by rw [nx 169 (reg_not_XS' I _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)) (by norm_num) (by norm_num)
            (by norm_num), c2], by rw [h43']; push_cast; ring,
          by rw [small 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c4],
          fun a ha => hz' a (by rw [add_mul, one_mul] at ha; omega),
          fun a h16 ha => ?_, ?_⟩, ?_⟩
        · have hsub : ∀ a, XS' I (cur + j * STEP) a → XS' I cur a := by
            intro a h'; simp only [XS', Slot] at h' ⊢; omega
          rw [nx a (fun h' => ha (Or.inl (hsub a h')))
            (fun e => ha (Or.inr (Or.inl e))) (fun e => ha (Or.inr (Or.inr (Or.inl e)))) h16]
          exact c6 a h16 ha
        · rw [hd']
          split_ifs with ho
          · right
            refine ⟨rfl, resid_sound I Wl k j ?_⟩
            exact rdb_no_one' hdec _ (hDom j) Bx (hBx j) d ho
          · exact c7
        · rw [nx 160 (reg_not_XS' I _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)) (by norm_num) (by norm_num) (by norm_num),
            c160]
      · exact Inv16_of' (fun a => a = 44) (fun a h => by omega) (fun σ σ' h => by simp only [f44, h 44 rfl])
      · simp only [gL, f44]; split_ifs <;> ring
      · rw [e2]
        simp only [gL]
        by_cases h44 : σ1 44 = 1
        · rw [if_pos h44, h44, gEX_one]; ring_nf; exact le_rfl
        · rw [if_neg h44, gEX_eq P _ _ _ h44]
          exact hstep j hj)
  refine (hl.mono (fun σ e => ⟨fun a h1 h2 => by rw [e]; exact hfK a h1 h2, by rw [e]; exact hK169, e⟩)
    (fun σ ⟨⟨c1, c2, c3, c4, c5, c6, c7⟩, _⟩ => ⟨c6, by rw [c3], c5, c7⟩) (hgI _) (hgI _) (hgI _)
    (hgI _) (fun _ _ => le_rfl) (fun σ _ => le_rfl) le_rfl le_rfl)

theorem exit_ht (k : ℕ) (hk : 1 ≤ k) (P : Program) (p q : Polynomial ℕ) (C α : ℝ) (Dl : ℕ)
    (hdec : RandDecidesBy P p q encList ListInstance.n (fun J => MaxListLE k J ∧ IsBoundedGraph α (Dl : ℝ) J.G)
      ListColorable (fun J => C ^ J.n) (expErr 1) zeroErr)
    (Bx E STEP cur : ℕ) (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (hML : MaxListLE k I)
    (hlow : α * I.n ≤ lowW I (· ∈ Wl) Dl)
    (hBx : ∀ idx, budget p (yI I Wl k idx) (C ^ I.n) ≤ Bx)
    (hqE : ∀ idx, q.eval (bitSize (yI I Wl k idx)) ≤ E)
    (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP) (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0)
    (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + cur + k ^ Wl.length * STEP + CPof P) + 2 * zL I + 200 < 2 ^ W)
    (hpw : 2 * (k * k ^ Wl.length) + Wl.length + 2 < 2 ^ W) :
    PSHT W (EXIT k P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → ¬ XEX I cur a → σ a = σ0 a) ∧ σ 43 = (cur + k ^ Wl.length * STEP : ℕ) ∧
        (∀ a, cur + k ^ Wl.length * STEP ≤ a → σ a = 0) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)))
      f44 (fun _ => if σ0 44 = 1 then 1 else if ListColorable I then 1 - expErr 1 I.n else 0)
      (0 + k ^ Wl.length * (0 + Bx)) (CKWP Wl.length k + forCost (k ^ Wl.length) (Ex.v 169).size (CEXS I k + CCALL P Bx)) := by
  have hcf : ∀ y B, 0 ≤ coinFrac P y B (· = [1]) := fun y B => by rw [coinFrac_eq_pr]; exact pr_nonneg _ _
  have hp0 : 0 ≤ expErr 1 I.n := by unfold expErr; positivity
  have hgI : ∀ j cc, Inv16 (gL cc j) := fun j cc => Inv16_of' (fun a => a = 44) (fun a h => by omega)
    (fun σ σ' h => by simp only [gL, h 44 rfl])
  have hf44 : Inv16 f44 := Inv16_of' (fun a => a = 44) (fun a h => by omega) (fun σ σ' h => by simp only [f44, h 44 rfl])
  by_cases hcol : ListColorable I
  · obtain ⟨i0, hi0, hres⟩ := resid_complete I Wl k hk hML h.hnd h.hlt hcol
    let cc : ℕ → ℝ := fun j => if j ≤ i0 then 1 - expErr 1 I.n else 0
    have hc := exit_core k hk P p q C α Dl hdec Bx E STEP cur σ0 h hML hlow hBx hqE h43 h45 hd hfresh hST hroom
      hpw cc (fun j => by simp only [cc]; split_ifs <;> linarith) (fun j hj => by
        simp only [cc]
        by_cases h1 : j + 1 ≤ i0
        · rw [if_pos h1, if_pos (by omega)]
          have := hcf (yI I Wl k j) Bx
          nlinarith
        · rw [if_neg h1]
          by_cases h2 : j ≤ i0
          · rw [if_pos h2]
            have hj : j = i0 := by omega
            subst hj
            have hD : MaxListLE k (gY I (· ∈ Wl) (kpOf I Wl k j)) ∧
                IsBoundedGraph α (Dl : ℝ) (gY I (· ∈ Wl) (kpOf I Wl k j)).G :=
              ⟨maxList_gY k I _ _ hML, bounded_gY I _ _ α Dl hlow⟩
            have hy : 1 - expErr 1 I.n ≤ coinFrac P (yI I Wl k j) (budget p (yI I Wl k j) (C ^ I.n)) (· = [1]) :=
              (hdec _ hD).2.1 hres
            rw [← (allRuns_extend P q (yI I Wl k j) _ Bx (hBx j)
              (show AllRunsBounded P q (yI I Wl k j) (budget p (yI I Wl k j) (C ^ I.n)) from (hdec _ hD).1)
              (· = [1])).2] at hy
            linarith
          · rw [if_neg h2]; have := hcf (yI I Wl k j) Bx; linarith)
    refine hc.mono (fun _ h => h) (fun _ h => h) (hgI _ _) hf44 (Inv16.const _) (Inv16.const _)
      (fun σ _ => ?_) (fun σ _ => ?_) le_rfl le_rfl
    · simp only [gL, f44, cc]; rw [if_neg (show ¬ k ^ Wl.length ≤ i0 by omega)]
    · simp only [gL, cc, if_pos (Nat.zero_le i0), if_pos hcol]; exact le_rfl
  · have hc := exit_core k hk P p q C α Dl hdec Bx E STEP cur σ0 h hML hlow hBx hqE h43 h45 hd hfresh hST hroom
      hpw (fun _ => 0) (fun j => by norm_num) (fun j hj => by have := hcf (yI I Wl k j) Bx; simpa using this)
    refine hc.mono (fun _ h => h) (fun _ h => h) (hgI _ _) hf44 (Inv16.const _) (Inv16.const _)
      (fun σ _ => ?_) (fun σ _ => ?_) le_rfl le_rfl
    · simp only [gL, f44]; split_ifs <;> norm_num
    · simp only [gL, if_neg hcol]; exact le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem sel_avg_ge2 (fl bad : ℕ → Prop) (n B : ℕ) (F : ℕ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : 1 ≤ rkF fl n)
    (hB : rkF fl n ≤ 2 ^ B) (hF : ∀ v, v < n → fl v → a ≤ F v) (hG : ∀ v, v < n → fl v → ¬ bad v → b ≤ F v) :
    b - (b - a) * (2 * ((Finset.range n).filter (fun v => fl v ∧ bad v)).card / rkF fl n) ≤
      (∑ y ∈ Finset.range (2 ^ B), F (selF fl (y % rkF fl n) n)) / 2 ^ B := by
  set N := rkF fl n with hN
  let G : ℕ → ℝ := fun j => if j < N ∧ bad (selF fl j n) then 1 else 0
  have hG0 : ∀ j, 0 ≤ G j := fun j => by simp only [G]; split_ifs <;> norm_num
  have h2 := (avg_mod_bounds G hG0 N (2 ^ B) hc hB).2
  have e1 : ∑ j ∈ Finset.range N, G j = ((Finset.range n).filter (fun v => fl v ∧ bad v)).card := by
    have := sum_selF fl n (fun v => if bad v then (1 : ℝ) else 0)
    rw [Finset.sum_congr rfl (fun j hj => show G j = (fun v => if bad v then (1 : ℝ) else 0) (selF fl j n) by
      simp [G, Finset.mem_range.mp hj])]
    rw [this, Finset.sum_boole, Finset.filter_filter]
  rw [e1] at h2
  have hpt : ∀ y, b - (b - a) * G (y % N) ≤ F (selF fl (y % N) n) := by
    intro y
    have hy := Nat.mod_lt y (show 0 < N by omega)
    obtain ⟨s1, s2⟩ := selF_spec fl n _ hy
    simp only [G]
    by_cases hb : bad (selF fl (y % N) n)
    · rw [if_pos ⟨hy, hb⟩]; linarith [hF _ s1 s2]
    · rw [if_neg (fun h => hb h.2)]; linarith [hG _ s1 s2 hb]
  have hp : (0 : ℝ) < 2 ^ B := by positivity
  have hsum : ∑ y ∈ Finset.range (2 ^ B), (b - (b - a) * G (y % N)) ≤
      ∑ y ∈ Finset.range (2 ^ B), F (selF fl (y % N) n) := Finset.sum_le_sum (fun y _ => hpt y)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have hba : 0 ≤ b - a := by linarith
  have h3 : (b - a) * ((∑ y ∈ Finset.range (2 ^ B), G (y % N)) / ((2 ^ B : ℕ) : ℝ)) ≤
      (b - a) * (2 * (((Finset.range n).filter (fun v => fl v ∧ bad v)).card : ℝ) / N) :=
    mul_le_mul_of_nonneg_left h2 hba
  rw [le_div_iff₀ hp]
  push_cast at h3 hsum
  rw [mul_div_assoc', div_le_iff₀ hp] at h3
  nlinarith [h3, hsum]

def ADDV : St := .seq (.wr (.add (.v 69) (.v 52)) (.v 148))
  (.seq (.wr (.add (.v 67) (.v 148)) (.c 1)) (.asg 52 (.add (.v 52) (.c 1))))
def ADDC : St := .seq (.asg 158 (.v 148)) ADDV
def CADDV : ℕ := 5 + (5 + 4)
def CADDC : ℕ := 2 + CADDV

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ}

theorem addv_ht (h : CW I Wl W σ) (v : ℕ) (hv : v < I.n) (hvW : v ∉ Wl) (h148 : σ 148 = v) :
    SHT W ADDV (· = σ) (fun σ' => Fr (fun a => a = 52 ∨ a = zArr I 9 + Wl.length ∨ a = zArr I 7 + v) σ σ' ∧
      CW I (Wl ++ [v]) W σ') CADDV := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hn := n_lt_zL I
  have hzs : zS I = zL I + 2 := rfl
  have hl := h.len_le
  have g9 := zArr_ge I 9
  have g7 := zArr_ge I 7
  have d79 := zArr_disj I 7 9 (by norm_num)
  have l9 := zArr_lt I 9 (by norm_num)
  have r69 := h.hC.regs.2 9 (by norm_num)
  have r67 := h.hC.regs.2 7 (by norm_num)
  have h52 := h.h52
  have a1 : (((zArr I 9 : ℕ) : ℤ) + ((Wl.length : ℕ) : ℤ)).toNat = zArr I 9 + Wl.length := by omega
  have a2 : (((zArr I 7 : ℕ) : ℤ) + ((v : ℕ) : ℤ)).toNat = zArr I 7 + v := by omega
  set σ1 := Function.update σ (zArr I 9 + Wl.length) (v : ℤ) with hσ1
  have c67 : σ1 67 = zArr I 7 := by rw [hσ1, Function.update_of_ne (by omega), r67]
  have c52 : σ1 52 = Wl.length := by rw [hσ1, Function.update_of_ne (by omega), h52]
  have c148 : σ1 148 = v := by rw [hσ1, Function.update_of_ne (by omega), h148]
  set σ2 := Function.update σ1 (zArr I 7 + v) 1 with hσ2
  have c52' : σ2 52 = Wl.length := by rw [hσ2, Function.update_of_ne (by omega), c52]
  have w1 := wrE (W := W) (.add (.v 69) (.v 52)) (.v 148) σ (by simp [Ex.depth]) (by simp [Ex.depth])
    (by simp only [Ex.ok, Ex.eval, r69, h52]; exact ⟨by norm_num, by norm_num <;> omega, by push_cast; omega⟩)
    (by simp only [Ex.ok]; norm_num <;> omega) (by simp only [Ex.eval, r69, h52]; push_cast; omega)
  have e1 : Function.update σ (((Ex.add (.v 69) (.v 52)).eval σ).toNat) ((Ex.v 148).eval σ) = σ1 := by
    simp only [Ex.eval, r69, h52, h148]; rw [a1]
  rw [e1] at w1
  have w2 := wrE (W := W) (.add (.v 67) (.v 148)) (.c 1) σ1 (by simp [Ex.depth]) (by simp [Ex.depth])
    (by simp only [Ex.ok, Ex.eval, c67, c148]; exact ⟨by norm_num, by norm_num <;> omega, by push_cast; omega⟩)
    (by simp only [Ex.ok]; norm_num <;> omega) (by simp only [Ex.eval, c67, c148]; push_cast; omega)
  have e2 : Function.update σ1 (((Ex.add (.v 67) (.v 148)).eval σ1).toNat) ((Ex.c 1).eval σ1) = σ2 := by
    simp only [Ex.eval, c67, c148]; rw [a2]
  rw [e2] at w2
  have w3 := asgE (W := W) 52 (.add (.v 52) (.c 1)) σ2 (by simp [Ex.depth]) (by norm_num)
    (by simp only [Ex.ok, Ex.eval, c52']; exact ⟨by norm_num, by norm_num <;> omega, by push_cast; omega⟩)
  refine (seqE w1 (seqE w2 w3)).mono (fun _ h => h) (fun σ' e => ?_) (by simp [Ex.size, CADDV])
  subst e
  simp only [Ex.eval, c52']
  constructor
  · intro a ha
    rw [Function.update_of_ne (fun e => ha (Or.inl e)), hσ2, Function.update_of_ne (fun e => ha (Or.inr (Or.inr e))),
      hσ1, Function.update_of_ne (fun e => ha (Or.inr (Or.inl e)))]
  ·
    have hfr : Fr (fun a => a = 52 ∨ a = zArr I 9 + Wl.length ∨ a = zArr I 7 + v) σ
        (Function.update σ2 52 ((Wl.length : ℤ) + 1)) := fun a ha => by
      rw [Function.update_of_ne (fun e => ha (Or.inl e)), hσ2, Function.update_of_ne (fun e => ha (Or.inr (Or.inr e))),
        hσ1, Function.update_of_ne (fun e => ha (Or.inr (Or.inl e)))]
    set σ3 := Function.update σ2 52 ((Wl.length : ℤ) + 1) with hσ3
    have d715 := zArr_disj I 7 15 (by norm_num); have d915 := zArr_disj I 9 15 (by norm_num)
    have g7 := zArr_ge I 7
    have hB : Base I σ3 := h.hC.hB.fr I hfr (fun a ha => by
      have := zArr_ge I 0; have := zArr_ge I 1; have := zArr_ge I 2; have := zArr_ge I 3
      have := zArr_ge I 4; have := zArr_ge I 5
      have e1 := zArr_disj I 0 7 (by norm_num); have e2 := zArr_disj I 1 7 (by norm_num)
      have e3 := zArr_disj I 2 7 (by norm_num); have e4 := zArr_disj I 3 7 (by norm_num)
      have e5 := zArr_disj I 4 7 (by norm_num); have e6 := zArr_disj I 5 7 (by norm_num)
      unfold BaseA GBa Slot; omega)
    have v7 : σ3 (zArr I 7 + v) = 1 := by
      rw [hσ3, Function.update_of_ne (by omega), hσ2, Function.update_self]
    have hWF : AH I σ3 7 I.n (fun u => @ite ℤ (u ∈ Wl ++ [v]) (propDecidable _) 1 0) := by
      intro u hu
      by_cases huv : u = v
      · subst huv; rw [v7]; simp
      · rw [hfr _ (by omega), h.hC.hWF u hu]
        simp [huv]
    refine ⟨⟨hB, h.hC.hW, hWF⟩, by rw [hσ3, Function.update_self]; simp, fun j hj => ?_, ?_, ?_,
      h.hEN.fr I hfr (fun a ha => by omega)⟩
    · simp only [List.length_append, List.length_singleton] at hj
      by_cases hjl : j = Wl.length
      · subst hjl
        rw [hσ3, Function.update_of_ne (by omega), hσ2, Function.update_of_ne (by omega), hσ1, Function.update_self]
        simp
      · rw [hfr _ (by omega), h.hST j (by omega)]
        have hj' : j < Wl.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']
    · exact List.nodup_append.mpr ⟨h.hnd, List.nodup_singleton v, fun a ha b hb e => hvW (by simp at hb; subst hb; exact e ▸ ha)⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact h.hlt u hu
      · simp at hu; omega

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

noncomputable def WlOf (I : ListInstance) (σ : ℕ → ℤ) : List ℕ :=
  (List.range (σ 52).toNat).map (fun j => (σ (zArr I 9 + j)).toNat)

theorem wlOf_congr (I : ListInstance) (σ σ' : ℕ → ℤ) (h : ∀ a, (a = 52 ∨ zArr I 9 ≤ a) → σ a = σ' a) :
    WlOf I σ = WlOf I σ' := by
  unfold WlOf
  rw [h 52 (Or.inl rfl)]
  apply List.map_congr_left
  intro j _
  rw [h _ (Or.inr (by omega))]

theorem wlOf_inv (I : ListInstance) (F : List ℕ → ℝ) : Inv16 (fun σ => F (WlOf I σ)) := fun σ σ' hA => by
  have := zArr_ge I 9
  simp only []
  rw [wlOf_congr I σ σ' (fun a ha => hA a (by omega))]

theorem wlOf_eq {I : ListInstance} {Wl : List ℕ} {W : ℕ} {σ : ℕ → ℤ} (h : CW I Wl W σ) : WlOf I σ = Wl := by
  unfold WlOf; rw [h.h52]; simp only [Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hj : j < Wl.length := by simpa using h1
  rw [h.hST j hj]
  simp [List.getD_eq_getElem?_getD, hj]

def PICKV : PS := .seq SEL (.st ADDV)

section
variable {I : ListInstance} {Wl : List ℕ} {W : ℕ}

theorem spre_of (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (fl : ℕ → Prop)
    (hfl : AH I σ0 8 I.n (fun u => if fl u then 1 else 0)) (hBW : I.n + 2 < W) :
    SPre (W := W) I.n (zArr I 8) fl σ0 := by
  have hW := h.hC.hW; unfold WOK at hW
  have hn := n_lt_zL I
  have hnn := nn_le_zL I
  have hzs : zS I = zL I + 2 := rfl
  have l8 := zArr_lt I 8 (by norm_num)
  refine ⟨h.hC.regs.1, h.hC.regs.2 8 (by norm_num), zArr_ge I 8, fun u hu => hfl u hu, by omega, hBW⟩

theorem pick_ht (σ0 : ℕ → ℤ) (h : CW I Wl W σ0) (fl : ℕ → Prop)
    (hfl : AH I σ0 8 I.n (fun u => if fl u then 1 else 0)) (hBW : I.n + 2 < W) (hc : 1 ≤ rkF fl I.n)
    (hflW : ∀ v, v < I.n → fl v → v ∉ Wl) (F : List ℕ → ℝ) :
    PSHT W PICKV (· = σ0)
      (fun σ => ∃ v, v < I.n ∧ fl v ∧ σ 148 = v ∧ CW I (Wl ++ [v]) W σ ∧
        Fr (fun a => XS a ∨ a = 52 ∨ a = zArr I 9 + Wl.length ∨ a = zArr I 7 + v) σ0 σ)
      (fun σ => F (WlOf I σ))
      (fun _ => (∑ y ∈ Finset.range (2 ^ I.n), F (Wl ++ [selF fl (y % rkF fl I.n) I.n])) / 2 ^ I.n)
      ((0 + (I.n + 0)) + 0) (CSEL I.n + CADDV) := by
  let hmid : (ℕ → ℤ) → ℝ := fun σ => F (Wl ++ [(σ 148).toNat])
  have hmidI : Inv16 hmid := fun σ σ' hA => by simp only [hmid]; rw [hA 148 (by norm_num)]
  have s1 := sel_ht I.n (zArr I 8) fl σ0 (spre_of σ0 h fl hfl hBW) hc hmid hmidI
    (fun σ σ' hh => by simp only [hmid]; rw [hh 148 (Or.inr (Or.inr rfl))])
  have e1 : ∀ y, hmid (Function.update σ0 148 (selF fl (y % rkF fl I.n) I.n)) =
      F (Wl ++ [selF fl (y % rkF fl I.n) I.n]) := fun y => by
    simp only [hmid, Function.update_self, Int.toNat_natCast]
  simp only [e1] at s1
  refine PSHT.seq s1 (PSHT.st ?_ (wlOf_inv I F) hmidI)
  rintro σ1 ⟨hf1, v, hv, hfv, h148⟩
  have c1 : CW I Wl W σ1 := h.fr hf1 (fun a ha => reg_not_CWa I a (by unfold XS at ha; omega)
    (by unfold XS at ha; omega) (by unfold XS at ha; omega))
  have hfl1 : AH I σ1 8 I.n (fun u => if fl u then 1 else 0) := hfl.fr I hf1 (fun a ha => by
    have := zArr_ge I 8; unfold XS at ha; omega)
  have g9 := zArr_ge I 9; have g7 := zArr_ge I 7
  refine (addv_ht c1 v hv (hflW v hv hfv) h148).mono (fun _ h => h) (fun σ ⟨hf2, hc2⟩ => ⟨⟨v, hv, hfv,
    by rw [hf2 148 (by omega), h148], hc2,
    (hf1.trans hf2).mono (fun a ha => by tauto)⟩, ?_⟩) le_rfl
  simp only [hmid, h148, Int.toNat_natCast, wlOf_eq hc2]
  exact le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def LEAF : PS := .seq (.st AVP) PICKV
def LEAVES (r : ℕ) : PS := PS.forL 159 (.c r) LEAF

def XLF (I : ListInstance) (a : ℕ) : Prop := XS a ∨ XL a ∨ a = 52 ∨ a = 158 ∨ a = 159 ∨
  Slot I 7 a ∨ Slot I 8 a ∨ Slot I 9 a

def CLEAF (n : ℕ) : ℕ := CAVP n + (CSEL n + CADDV)

section
variable {I : ListInstance} {W : ℕ}

theorem XL_not_CWa (a : ℕ) (ha : XL a ∨ Slot I 8 a) : ¬ CWa I a := by
  rcases ha with ha | ha
  · unfold XL at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega)
  · exact slot_not_CWa I 8 (Or.inr (Or.inl rfl)) a ha.1 ha.2

theorem leaves_ht (r : ℕ) (σ0 : ℕ → ℤ) (B : List ℕ) (c : ℕ) (h : CW I B W σ0) (h158 : σ0 158 = c)
    (hBW : I.n + 2 < W) (hrW : r + 2 < 2 ^ W)
    (hcnt : ∀ T : List ℕ, T.length < r → T.Nodup → (∀ u ∈ T, avW I (· ∈ B) c u) →
      1 ≤ rkF (avW I (· ∈ B ++ T) c) I.n)
    (G : List ℕ → ℝ)
    (hG : ∀ T : List ℕ, T.length < r → T.Nodup → (∀ u ∈ T, avW I (· ∈ B) c u) →
      G T ≤ (∑ y ∈ Finset.range (2 ^ I.n),
        G (T ++ [selF (avW I (· ∈ B ++ T) c) (y % rkF (avW I (· ∈ B ++ T) c) I.n) I.n])) / 2 ^ I.n) :
    PSHT W (LEAVES r) (· = σ0)
      (fun σ => (∃ T : List ℕ, T.length = r ∧ T.Nodup ∧ (∀ u ∈ T, avW I (· ∈ B) c u) ∧
        CW I (B ++ T) W σ ∧ Fr (XLF I) σ0 σ ∧ σ 158 = c) ∧ σ 159 = r)
      (fun σ => G ((WlOf I σ).drop B.length)) (fun _ => G [])
      (r * ((0 + 0) + (((0 + (I.n + 0)) + 0))))
      (forCost r (Ex.c r).size (0 + CAVP I.n + (CSEL I.n + CADDV))) := by
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j σ => ∃ T : List ℕ, T.length = j ∧ T.Nodup ∧
    (∀ u ∈ T, avW I (· ∈ B) c u) ∧ CW I (B ++ T) W σ ∧ Fr (XLF I) σ0 σ ∧ σ 158 = c
  let g : ℕ → (ℕ → ℤ) → ℝ := fun _ σ => G ((WlOf I σ).drop B.length)
  have hgI : ∀ j, Inv16 (g j) := fun j => wlOf_inv I (fun l => G (l.drop B.length))
  have g9 := zArr_ge I 9
  have hW0 : W ≠ 0 := by rintro rfl; simp at hrW
  have hl := PSHT.forL (W := W) (i := 159) (hi := .c r) (body := LEAF) (P := (· = σ0)) r Inv g
    (Kb := (0 + 0) + (((0 + (I.n + 0)) + 0))) (Tb := 0 + CAVP I.n + (CSEL I.n + CADDV))
    (by norm_num) (by simp [Ex.depth]) hrW
    (fun σ e => by
      subst e
      have hc0 : CW I B W (Function.update σ 159 0) := h.fr (X := (· = 159))
        (fun a ha => Function.update_of_ne ha _ _) (fun a ha => reg_not_CWa I a (by omega) (by omega) (by omega))
      refine ⟨[], rfl, List.nodup_nil, fun u hu => by simp at hu, by simpa using hc0,
        fun a ha => Function.update_of_ne (fun e => ha (by unfold XLF; tauto)) _ _,
        by rw [Function.update_of_ne (by norm_num)]; exact h158⟩)
    (fun j σ _ _ => ⟨by simp [Ex.ok]; omega, by simp [Ex.eval]⟩)
    (fun j σ z ⟨T, h1, h2, h3, h4, h5, h6⟩ => ⟨T, h1, h2, h3,
      h4.fr (X := (· = 159)) (fun a ha => Function.update_of_ne ha _ _)
        (fun a ha => reg_not_CWa I a (by omega) (by omega) (by omega)),
      fun a ha => by rw [Function.update_of_ne (fun e => ha (by unfold XLF; tauto))]; exact h5 a ha,
      by rw [Function.update_of_ne (by norm_num)]; exact h6⟩)
    hgI
    (fun j σ z => by
      simp only [g]
      rw [wlOf_congr I (Function.update σ 159 z) σ (fun a ha => Function.update_of_ne (by omega) _ _)])
    (fun j hj => by
      apply PSHT.of_forall3
      rintro σ ⟨⟨T, hT1, hT2, hT3, hT4, hT5, hT6⟩, h159⟩
      have hav := avp_ht hT4.hC c ?_ hT6
      swap
      · have := hcnt T (by omega) hT2 hT3
        by_contra hc'
        have : rkF (avW I (· ∈ B ++ T) c) I.n = 0 := by
          unfold rkF; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u _ hu; exact hc' (by have := hu.2.1; omega)
        omega
      let avg : ℝ := (∑ y ∈ Finset.range (2 ^ I.n),
        G (T ++ [selF (avW I (· ∈ B ++ T) c) (y % rkF (avW I (· ∈ B ++ T) c) I.n) I.n])) / 2 ^ I.n
      have s1 : PSHT W (.st AVP) (· = σ)
          (fun σ' => Fr (fun a => XL a ∨ Slot I 8 a) σ σ' ∧
            AH I σ' 8 I.n (fun u => if avW I (· ∈ B ++ T) c u then 1 else 0))
          (fun _ => avg) (fun _ => avg) 0 (CAVP I.n) := by
        apply PSHT.st _ (Inv16.const _) (Inv16.const _)
        rintro σ' rfl
        exact hav.mono (fun _ h => h) (fun σ'' h => ⟨h, le_rfl⟩) le_rfl
      refine (PSHT.seq s1 (PSHT.of_forall3 (f := g (j + 1)) (K := (0 + (I.n + 0)) + 0) (T := CSEL I.n + CADDV)
        (fun σ1 ⟨hf1, hfl1⟩ => ?_))).mono (fun _ h => h) (fun _ h => h)
        (hgI (j+1)) (hgI (j+1)) (Inv16.const _) (hgI j) (fun _ _ => le_rfl) (fun σ' e => ?_) (by simp) (by simp)
      · have c1 : CW I (B ++ T) W σ1 := hT4.fr hf1 (fun a ha => XL_not_CWa a ha)
        have hp := pick_ht σ1 c1 (avW I (· ∈ B ++ T) c) hfl1 hBW (hcnt T (by omega) hT2 hT3)
          (fun v _ hv => hv.1) (fun l => G (l.drop B.length))
        refine hp.mono (fun _ h => h) (fun σ2 ⟨v, hv, hav2, h148, hc2, hf2⟩ => ⟨⟨T ++ [v], by simp [hT1],
          ?_, ?_, by simpa [List.append_assoc] using hc2, ?_, ?_⟩, ?_⟩)
          (wlOf_inv I (fun l => G (l.drop B.length))) (hgI (j+1)) (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => ?_)
          (by simp) le_rfl
        · exact List.nodup_append.mpr ⟨hT2, List.nodup_singleton v, fun a ha b hb e => by
            simp at hb; subst hb; exact hav2.1 (List.mem_append_right _ (e ▸ ha))⟩
        · intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact hT3 u hu
          · simp at hu; subst hu
            exact ⟨fun h' => hav2.1 (List.mem_append_left _ h'), hav2.2⟩
        · have g7 := zArr_ge I 7; have g8 := zArr_ge I 8
          have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
          have hlB := hT4.len_le
          have hv' : v < I.n := hv
          refine (hT5.trans (hf1.trans hf2)).mono (fun a ha => ?_)
          rcases ha with ha | ha | ha
          · exact ha
          · unfold XLF; rcases ha with ha | ha
            · exact Or.inr (Or.inl ha)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
          · unfold XLF; rcases ha with ha | ha | ha | ha
            · exact Or.inl ha
            · exact Or.inr (Or.inr (Or.inl ha))
            · right; right; right; right; right; right; right
              unfold Slot; omega
            · right; right; right; right; right; left
              unfold Slot; omega
        · have g7 := zArr_ge I 7; have g8 := zArr_ge I 8
          rw [hf2 158 (fun h' => by unfold XS at h'; omega), hf1 158 (fun h' => by unfold XL Slot at h'; omega)]
          exact hT6
        · have g7 := zArr_ge I 7; have g8 := zArr_ge I 8
          rw [hf2 159 (fun h' => by unfold XS at h'; omega), hf1 159 (fun h' => by unfold XL Slot at h'; omega)]
          exact h159
        · simp only [avg]
          apply le_of_eq; apply congrArg (· / (2 : ℝ) ^ I.n); apply Finset.sum_congr rfl
          intro y _; congr 1
          rw [List.append_assoc, List.drop_left]
      · subst e
        simp only [g]
        rw [wlOf_eq hT4, List.drop_left]
        exact hG T (by omega) hT2 hT3)
  refine hl.mono (fun _ h => h) (fun σ ⟨⟨T, h1, h2, h3, h4, h5, h6⟩, h7⟩ => ⟨⟨T, h1, h2, h3, h4, h5, h6⟩, h7⟩)
    (hgI r) (hgI r) (hgI 0) (Inv16.const _) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
  subst e
  simp only [g]
  rw [wlOf_eq h, List.drop_length]

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem PSHT.pre' {W : ℕ} {s : PS} {P P' Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : PSHT W s P Q f g K T) (hP : ∀ σ, P' σ → P σ) : PSHT W s P' Q f g K T := fun m hm => by
  obtain ⟨σ, hp, ha⟩ := hm
  exact h m ⟨σ, hP σ hp, ha⟩

theorem PSHT.of_false {W : ℕ} {s : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T : ℕ}
    (h : ∀ σ, P σ → False) : PSHT W s P Q f g K T := fun m hm => by
  obtain ⟨σ, hp, _⟩ := hm
  exact (h σ hp).elim

theorem PSHT.ifEq {W : ℕ} {a b : Ex} {s1 s2 : PS} {P Q : (ℕ → ℤ) → Prop} {f g : (ℕ → ℤ) → ℝ} {K T1 T2 : ℕ}
    (hg : Inv16 g) (hda : a.depth ≤ 15) (hdb : b.depth ≤ 15) (hok : ∀ σ, P σ → a.ok W σ ∧ b.ok W σ)
    (h1 : PSHT W s1 (fun σ => P σ ∧ a.eval σ = b.eval σ) Q f g K T1)
    (h2 : PSHT W s2 (fun σ => P σ ∧ a.eval σ ≠ b.eval σ) Q f g K T2) :
    PSHT W (PS.ifEq a b s1 s2) P Q f g K (a.size + b.size + ((b.size + a.size + (T1 + T2 + 2)) + T2 + 2)) := by
  unfold PS.ifEq
  apply PSHT.ite hg (by omega) hdb hok
  · apply PSHT.ite hg (by omega) hda (fun σ h => ⟨(hok σ h.1).2, (hok σ h.1).1⟩)
    · exact PSHT.pre' h1 (fun σ ⟨⟨hP, e1⟩, e2⟩ => ⟨hP, le_antisymm e1 e2⟩)
    · exact PSHT.pre' h2 (fun σ ⟨⟨hP, _⟩, e2⟩ => ⟨hP, fun e => e2 (le_of_eq e.symm)⟩)
  · exact PSHT.pre' h2 (fun σ ⟨hP, e1⟩ => ⟨hP, fun e => e1 (le_of_eq e)⟩)

noncomputable def phiV (I : ListInstance) (Φ : ℤ → ℤ → List ℕ → ℝ) : (ℕ → ℤ) → ℝ :=
  fun σ => Φ (σ 44) (σ 46) (WlOf I σ)

theorem phiV_inv (I : ListInstance) (Φ : ℤ → ℤ → List ℕ → ℝ) : Inv16 (phiV I Φ) := fun σ σ' hA => by
  have := zArr_ge I 9
  simp only [phiV]
  rw [hA 44 (by norm_num), hA 46 (by norm_num), wlOf_congr I σ σ' (fun a ha => hA a (by omega))]

theorem phiV_congr (I : ListInstance) (Φ : ℤ → ℤ → List ℕ → ℝ) (σ σ' : ℕ → ℤ)
    (h : ∀ a, (a = 44 ∨ a = 46 ∨ a = 52 ∨ zArr I 9 ≤ a) → σ a = σ' a) : phiV I Φ σ = phiV I Φ σ' := by
  simp only [phiV]
  rw [h 44 (by simp), h 46 (by simp), wlOf_congr I σ σ' (fun a ha => h a (by tauto))]

theorem av_count (I : ListInstance) (Wl T : List ℕ) (c Dl : ℕ) (hcW : c ∉ Wl)
    (hdeg : Dl < degW I (· ∈ Wl) c) (hT : T.length ≤ Dl) :
    1 ≤ rkF (avW I (· ∈ (Wl ++ [c]) ++ T) c) I.n := by
  unfold rkF degW at *
  have hsub : (Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ Wl ↔ w ∈ Wl)) \ T.toFinset ⊆
      (Finset.range I.n).filter (avW I (· ∈ (Wl ++ [c]) ++ T) c) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hu ⊢
    obtain ⟨⟨hu1, hadj, hiff⟩, huT⟩ := hu
    refine ⟨hu1, fun hm => ?_, hadj⟩
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact hcW (hiff.mpr hm)
    · subst hm; obtain ⟨_, _, ha⟩ := hadj; exact absurd ha (I.G.irrefl)
    · exact huT hm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.le_card_sdiff T.toFinset ((Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ Wl ↔ w ∈ Wl)))
  have h3 := List.toFinset_card_le T
  have hdeg' : Dl < ((Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ Wl ↔ w ∈ Wl))).card := by
    convert hdeg using 3
  omega

def NEXB (k Dl r : ℕ) : PS := .seq (.st (ELIGP k Dl)) (.seq (.st CNTS)
  (PS.ifEq (.v 141) (.c 0) (.st (.asg 46 (.c 2)))
    (.seq PICKV (.seq (.st (.asg 158 (.v 148))) (LEAVES r)))))

def TPK (n r : ℕ) : ℕ := (CSEL n + CADDV) + (2 + forCost r 1 (0 + CAVP n + (CSEL n + CADDV)))
def KPK (n r : ℕ) : ℕ := ((0 + (n + 0)) + 0) + (0 + r * ((0 + 0) + ((0 + (n + 0)) + 0)))
def CNEXB (n k Dl r : ℕ) : ℕ := CELIGP n k Dl + ((2 + forCost n 1 (5 + 4)) +
  (1 + 1 + ((1 + 1 + (2 + TPK n r + 2)) + TPK n r + 2)))

section
variable {I : ListInstance} {W : ℕ}

theorem small_not_XLF (a : ℕ) (h1 : a < 140) (h2 : a ≠ 52) : ¬ XLF I a := by
  have := zArr_ge I 7; have := zArr_ge I 8; have := zArr_ge I 9
  unfold XLF XS XL Slot; omega

theorem XS_not_CWa (a : ℕ) (ha : XS a) : ¬ CWa I a := by
  unfold XS at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega)

theorem nexb_ht (k Dl r : ℕ) (σ1 : ℕ → ℤ) (Wl : List ℕ) (h : CW I Wl W σ1)
    (hD : AH I σ1 6 I.n (fun u => (degW I (· ∈ Wl) u : ℤ)))
    (hBW : I.n + 2 < W) (hrW : r + 2 < 2 ^ W) (hkW : k < 2 ^ W) (hDl : Dl < 2 ^ W) (hrD : r ≤ Dl)
    (h46 : σ1 46 = 0) (Φ : ℤ → ℤ → List ℕ → ℝ) (G : ℕ → List ℕ → ℝ)
    (H2 : rkF (eligW I (· ∈ Wl) k Dl) I.n = 0 → Φ (σ1 44) 0 Wl ≤ Φ (σ1 44) 2 Wl)
    (H3a : 1 ≤ rkF (eligW I (· ∈ Wl) k Dl) I.n → Φ (σ1 44) 0 Wl ≤
      (∑ y ∈ Finset.range (2 ^ I.n),
        G (selF (eligW I (· ∈ Wl) k Dl) (y % rkF (eligW I (· ∈ Wl) k Dl) I.n) I.n) []) / 2 ^ I.n)
    (H3b : ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c → ∀ T : List ℕ, T.length < r → T.Nodup →
      (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) →
      G c T ≤ (∑ y ∈ Finset.range (2 ^ I.n), G c (T ++ [selF (avW I (· ∈ (Wl ++ [c]) ++ T) c)
        (y % rkF (avW I (· ∈ (Wl ++ [c]) ++ T) c) I.n) I.n])) / 2 ^ I.n)
    (H3c : ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c → ∀ T : List ℕ, T.length = r → T.Nodup →
      (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) → G c T ≤ Φ (σ1 44) 0 ((Wl ++ [c]) ++ T)) :
    PSHT W (NEXB k Dl r) (· = σ1)
      (fun σ => (∃ Wl', CW I Wl' W σ ∧ ((σ 46 = 2 ∧ Wl' = Wl) ∨
          (σ 46 = 0 ∧ ∃ blk : List ℕ, blk.length = r + 1 ∧ Wl' = Wl ++ blk))) ∧
        Fr (fun a => XLF I a ∨ a = 46) σ1 σ)
      (phiV I Φ) (fun _ => Φ (σ1 44) 0 Wl) (0 + (0 + KPK I.n r)) (CELIGP I.n k Dl + ((2 + forCost I.n 1 (5 + 4)) +
        ((Ex.v 141).size + (Ex.c 0).size + (((Ex.c 0).size + (Ex.v 141).size + (2 + TPK I.n r + 2)) + TPK I.n r + 2)))) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have g7 := zArr_ge I 7; have g8 := zArr_ge I 8; have g9 := zArr_ge I 9
  have hn := n_lt_zL I; have hzs : zS I = zL I + 2 := rfl
  set fl := eligW I (· ∈ Wl) k Dl with hfl
  have s1 : PSHT W (.st (ELIGP k Dl)) (· = σ1) (fun σ => Fr (fun a => XL a ∨ Slot I 8 a) σ1 σ ∧
      AH I σ 8 I.n (fun u => if fl u then 1 else 0)) (fun _ => Φ (σ1 44) 0 Wl) (fun _ => Φ (σ1 44) 0 Wl)
      0 (CELIGP I.n k Dl) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _); rintro _ rfl
    exact (eligp_ht h.hC hD k Dl hkW hDl).mono (fun _ h => h) (fun σ h => ⟨h, le_rfl⟩) le_rfl
  refine PSHT.seq s1 (PSHT.of_forall3 (fun σ2 ⟨hf2, hfl2⟩ => ?_))
  have c2 : CW I Wl W σ2 := h.fr hf2 (fun a ha => XL_not_CWa a ha)
  have s2 : PSHT W (.st CNTS) (· = σ2) (fun σ => Fr XS σ2 σ ∧ σ 141 = rkF fl I.n)
      (fun _ => Φ (σ1 44) 0 Wl) (fun _ => Φ (σ1 44) 0 Wl) 0 (2 + forCost I.n 1 (5 + 4)) := by
    apply PSHT.st _ (Inv16.const _) (Inv16.const _); intro σ' e; rw [e]
    exact (cnts_ht I.n (zArr I 8) fl σ2 (spre_of σ2 c2 fl hfl2 hBW)).mono (fun _ h => h)
      (fun σ h => ⟨h, le_rfl⟩) le_rfl
  refine PSHT.seq s2 (PSHT.of_forall3 (fun σ3 ⟨hf3, h141⟩ => ?_))
  have c3 : CW I Wl W σ3 := c2.fr hf3 (fun a ha => XS_not_CWa a ha)
  have hfl3 : AH I σ3 8 I.n (fun u => if fl u then 1 else 0) := hfl2.fr I hf3 (fun a ha => by
    unfold XS at ha; omega)
  have F13 : Fr (fun a => XLF I a ∨ a = 46) σ1 σ3 := (hf2.trans hf3).mono (fun a ha => by
    rcases ha with (ha | ha) | ha
    · exact Or.inl (Or.inr (Or.inl ha))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))
    · exact Or.inl (Or.inl ha))
  have e44 : σ3 44 = σ1 44 := F13 44 (fun h' => h'.elim (small_not_XLF 44 (by norm_num) (by norm_num))
    (by norm_num))
  have e46 : σ3 46 = σ1 46 := by
    rw [hf3 46 (by unfold XS; omega), hf2 46 (by unfold XL Slot; omega)]
  apply PSHT.ifEq (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ e => by subst e; simp [Ex.ok])
  ·
    refine PSHT.of_forall3 (fun σ ⟨e, hz⟩ => ?_)
    rw [e] at hz ⊢
    have hz' : rkF fl I.n = 0 := by simp only [Ex.eval] at hz; rw [h141] at hz; exact_mod_cast hz
    have c46 := small_not_CWa I 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine (PSHT.st (P := (· = σ3)) (g := fun _ => Φ (σ1 44) 0 Wl) (fun σ0 e0 => ?_) (phiV_inv I Φ)
      (Inv16.const _)).mono (fun _ h => h) (fun _ h => h) (phiV_inv I Φ) (phiV_inv I Φ) (Inv16.const _)
      (Inv16.const _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
    rw [e0]
    refine (asgE 46 (.c 2) σ3 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok]; omega)).mono (fun _ h => h)
      (fun σ e' => ?_) le_rfl
    rw [e']
    have hfr : Fr (· = 46) σ3 (Function.update σ3 46 (Ex.eval σ3 (.c 2))) := fun a ha => Function.update_of_ne ha _ _
    have c4 : CW I Wl W (Function.update σ3 46 (Ex.eval σ3 (.c 2))) := c3.fr hfr (fun a ha => by rw [ha]; exact c46)
    refine ⟨⟨⟨Wl, c4, Or.inl ⟨by simp [Ex.eval], rfl⟩⟩, (F13.trans hfr).mono (fun a ha => ha.elim id Or.inr)⟩, ?_⟩
    simp only [phiV]; rw [wlOf_eq c4]; simp only [Function.update_self, Ex.eval]
    rw [Function.update_of_ne (by norm_num), e44]
    exact H2 hz'
  ·
    refine PSHT.of_forall3 (fun σ ⟨e, hz⟩ => ?_)
    rw [e] at hz ⊢
    have hc1 : 1 ≤ rkF fl I.n := by
      simp only [Ex.eval] at hz; rw [h141] at hz
      have : rkF fl I.n ≠ 0 := fun h0 => hz (by rw [h0]; simp)
      omega
    let F : List ℕ → ℝ := fun l => G (l.getD Wl.length 0) []
    have hp := pick_ht σ3 c3 fl hfl3 hBW hc1 (fun v _ hv => hv.1) F
    have eF : ∀ x, F (Wl ++ [x]) = G x [] := fun x => by simp [F]
    simp only [eF] at hp
    refine (PSHT.seq hp (PSHT.of_forall3 (f := phiV I Φ) (K := 0 + r * ((0 + 0) + ((0 + (I.n + 0)) + 0)))
      (T := 2 + forCost r (Ex.c r).size (0 + CAVP I.n + (CSEL I.n + CADDV)))
      (fun σ4 ⟨c, hc, hfc, h148, hc4, hf4⟩ => ?_))).mono (fun _ h => h)
      (fun _ h => h) (phiV_inv I Φ) (phiV_inv I Φ) (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl)
      (fun _ _ => H3a hc1) (by simp [KPK]) (by simp [TPK, Ex.size])

    let hm : (ℕ → ℤ) → ℝ := fun σ => G c ((WlOf I σ).drop (Wl ++ [c]).length)
    have hmI : Inv16 hm := wlOf_inv I (fun l => G c (l.drop (Wl ++ [c]).length))
    have s5 : PSHT W (.st (.asg 158 (.v 148))) (· = σ4) (· = Function.update σ4 158 c) hm
        (fun σ => F (WlOf I σ)) 0 2 := by
      apply PSHT.st _ hmI (wlOf_inv I F)
      intro σ0 e0; rw [e0]
      refine (asgE 158 (.v 148) σ4 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok])).mono (fun _ h => h)
        (fun σ e' => ⟨by rw [e']; simp [Ex.eval, h148], ?_⟩) le_rfl
      rw [e']
      simp only [hm, F]
      rw [wlOf_congr I (Function.update σ4 158 (Ex.eval σ4 (.v 148))) σ4
        (fun a ha => Function.update_of_ne (show a ≠ 158 by rcases ha with ha | ha <;> omega) _ _), wlOf_eq hc4]
      simp
    refine PSHT.seq s5 (PSHT.of_forall3 (fun σ5 e5 => ?_))
    rw [e5]
    have hfr5 : Fr (· = 158) σ4 (Function.update σ4 158 c) := fun a ha => Function.update_of_ne ha _ _
    have c5 : CW I (Wl ++ [c]) W (Function.update σ4 158 c) := hc4.fr hfr5 (fun a ha => by
      rw [ha]; exact reg_not_CWa I 158 (by norm_num) (by norm_num) (by norm_num))
    have hlW := c3.len_le
    have F35 : ∀ σ, Fr (XLF I) (Function.update σ4 158 c) σ → Fr (XLF I) σ3 σ := fun σ hh =>
      (hf4.trans (hfr5.trans hh)).mono (fun a ha => by
        rcases ha with ha | ha | ha
        · rcases ha with ha | ha | ha | ha
          · exact Or.inl ha
          · exact Or.inr (Or.inr (Or.inl ha))
          · right; right; right; right; right; right; right; unfold Slot; omega
          · right; right; right; right; right; left; unfold Slot; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
        · exact ha)
    have hl := leaves_ht r (Function.update σ4 158 c) (Wl ++ [c]) c c5 (by simp) hBW hrW
      (fun T hT _ _ => av_count I Wl T c Dl hfc.1 hfc.2.2 (by omega)) (G c)
      (fun T hT hTn hTa => H3b c hc hfc T hT hTn hTa)
    refine hl.mono (fun _ h => h) (fun σ ⟨⟨T, hT1, hT2, hT3, hT4, hT5, _⟩, _⟩ => ⟨⟨(Wl ++ [c]) ++ T, hT4,
      Or.inr ⟨?_, c :: T, by simp [hT1], by simp⟩⟩, ?_⟩)
      (wlOf_inv I (fun l => G c (l.drop (Wl ++ [c]).length))) (phiV_inv I Φ) (Inv16.const _) hmI
      (fun σ ⟨⟨T, hT1, hT2, hT3, hT4, hT5, _⟩, _⟩ => ?_) (fun σ e => ?_) le_rfl le_rfl
    · rw [F35 σ hT5 46 (small_not_XLF 46 (by norm_num) (by norm_num)), e46, h46]
    · exact (F13.trans (F35 σ hT5)).mono (fun a ha => ha.elim id (fun h' => Or.inl h'))
    · simp only [phiV]
      rw [wlOf_eq hT4, List.drop_left, F35 σ hT5 46 (small_not_XLF 46 (by norm_num) (by norm_num)), e46, h46,
        F35 σ hT5 44 (small_not_XLF 44 (by norm_num) (by norm_num)), e44]
      exact H3c c hc hfc T hT1 hT2 hT3
    · rw [e]; simp only [hm]; rw [wlOf_eq c5]; simp

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def EXB1 (k : ℕ) (P : Program) : PS := .seq (EXIT k P) (.st (.asg 46 (.c 1)))

section
variable {I : ListInstance} {W : ℕ}

theorem exb1_ht (k : ℕ) (hk : 1 ≤ k) (P : Program) (p q : Polynomial ℕ) (C α : ℝ) (Dl : ℕ)
    (hdec : RandDecidesBy P p q encList ListInstance.n (fun J => MaxListLE k J ∧ IsBoundedGraph α (Dl : ℝ) J.G)
      ListColorable (fun J => C ^ J.n) (expErr 1) zeroErr)
    (Bx E STEP cur : ℕ) (σ0 : ℕ → ℤ) (Wl : List ℕ) (h : CW I Wl W σ0) (hML : MaxListLE k I)
    (hlow : α * I.n ≤ lowW I (· ∈ Wl) Dl)
    (hBx : ∀ idx, budget p (yI I Wl k idx) (C ^ I.n) ≤ Bx)
    (hqE : ∀ idx, q.eval (bitSize (yI I Wl k idx)) ≤ E)
    (h43 : σ0 43 = cur) (h45 : σ0 45 = STEP) (hd : zN0 I ≤ cur) (hfresh : ∀ a, cur ≤ a → σ0 a = 0)
    (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + cur + k ^ Wl.length * STEP + CPof P) + 2 * zL I + 200 < 2 ^ W)
    (hpw : 2 * (k * k ^ Wl.length) + Wl.length + 2 < 2 ^ W)
    (Φ : ℤ → ℤ → List ℕ → ℝ) (H0 : ∀ s l, Φ 1 s l = 1) (H0' : ∀ b l, 0 ≤ Φ b 1 l)
    (H1 : σ0 44 ≠ 1 → Φ (σ0 44) 0 Wl ≤ if ListColorable I then 1 - expErr 1 I.n else 0) :
    PSHT W (EXB1 k P) (· = σ0)
      (fun σ => (∀ a, 16 ≤ a → ¬ (XEX I cur a ∨ a = 46) → σ a = σ0 a) ∧
        σ 43 = (cur + k ^ Wl.length * STEP : ℕ) ∧ (∀ a, cur + k ^ Wl.length * STEP ≤ a → σ a = 0) ∧
        (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)) ∧ σ 46 = 1 ∧ CW I Wl W σ)
      (phiV I Φ) (fun _ => Φ (σ0 44) 0 Wl)
      ((0 + k ^ Wl.length * (0 + Bx)) + 0)
      ((CKWP Wl.length k + forCost (k ^ Wl.length) (Ex.v 169).size (CEXS I k + CCALL P Bx)) + 2) := by
  have hW := h.hC.hW; unfold WOK at hW
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have he := exit_ht k hk P p q C α Dl hdec Bx E STEP cur σ0 h hML hlow hBx hqE h43 h45 hd hfresh hST hroom hpw
  have c46 := small_not_CWa I 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have s2 : PSHT W (.st (.asg 46 (.c 1)))
      (fun σ => (∀ a, 16 ≤ a → ¬ XEX I cur a → σ a = σ0 a) ∧ σ 43 = (cur + k ^ Wl.length * STEP : ℕ) ∧
        (∀ a, cur + k ^ Wl.length * STEP ≤ a → σ a = 0) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)))
      (fun σ => (∀ a, 16 ≤ a → ¬ (XEX I cur a ∨ a = 46) → σ a = σ0 a) ∧
        σ 43 = (cur + k ^ Wl.length * STEP : ℕ) ∧ (∀ a, cur + k ^ Wl.length * STEP ≤ a → σ a = 0) ∧
        (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)) ∧ σ 46 = 1 ∧ CW I Wl W σ)
      (phiV I Φ) f44 0 2 := by
    apply PSHT.st _ (phiV_inv I Φ) f44_inv
    rintro σ1 ⟨hf1, h431, hz1, h441⟩
    refine (asgE 46 (.c 1) σ1 (by simp [Ex.depth]) (by norm_num) (by simp [Ex.ok]; omega)).mono
      (fun _ h => h) (fun σ e => ?_) le_rfl
    rw [e]
    have c1 : CW I Wl W σ1 := h.fr16 hf1 (fun a ha => XEX_not_CWa cur a hd ha)
    have hfr : Fr (· = 46) σ1 (Function.update σ1 46 (Ex.eval σ1 (.c 1))) := fun a ha => Function.update_of_ne ha _ _
    refine ⟨⟨fun a ha hX => ?_, ?_, fun a ha => ?_, ?_, by simp [Ex.eval],
      c1.fr hfr (fun a ha => by rw [ha]; exact c46)⟩, ?_⟩
    · rw [hfr a (fun e => hX (Or.inr e))]; exact hf1 a ha (fun e => hX (Or.inl e))
    · rw [hfr 43 (by norm_num)]; exact h431
    · rw [hfr a (by omega)]; exact hz1 a ha
    · rw [hfr 44 (by norm_num)]; exact h441
    · simp only [phiV, f44]
      rw [hfr 44 (by norm_num)]
      split_ifs with h1
      · rw [h1, H0]
      · rw [Function.update_self]; exact H0' _ _
  refine (PSHT.seq he s2).mono (fun _ h => h) (fun _ h => h) (phiV_inv I Φ) (phiV_inv I Φ)
    (Inv16.const _) (Inv16.const _) (fun _ _ => le_rfl) (fun σ e => ?_) le_rfl le_rfl
  subst e
  by_cases h1 : σ 44 = 1
  · rw [if_pos h1, h1, H0]
  · rw [if_neg h1]; exact H1 h1

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def BODYS (k Dl R0 r : ℕ) (P : Program) : PS := .seq (.st DEGP) (.seq (.st (LOWC Dl))
  (.ite (.v 40) (.mul (.c R0) (.v 154)) (EXB1 k P) (NEXB k Dl r)))
def CSTEP (k Dl R0 r : ℕ) (P : Program) : PS := PS.ifEq (.v 46) (.c 0) (BODYS k Dl R0 r P) (.st .skip)

def XSTP (I : ListInstance) (c0 a : ℕ) : Prop := XEX I c0 a ∨ XLF I a ∨ a = 46 ∨ XL a ∨ Slot I 6 a

structure SC (I : ListInstance) (W M k STEP c0 : ℕ) (Wl : List ℕ) (σ : ℕ → ℤ) : Prop where
  hCW : CW I Wl W σ
  hcur : ∃ cur : ℕ, σ 43 = cur ∧ c0 ≤ cur ∧ (σ 46 = 0 → cur = c0) ∧ cur ≤ c0 + k ^ M * STEP ∧
    ∀ a, cur ≤ a → σ a = 0
  h45 : σ 45 = STEP
  h46 : σ 46 = 0 ∨ σ 46 = 1 ∨ σ 46 = 2

def VW (I : ListInstance) (M r : ℕ) (Wl : List ℕ) : Prop :=
  Wl.Nodup ∧ (∀ u ∈ Wl, u < I.n) ∧ Wl.length + (r + 1) ≤ M ∧ Wl.length % (r + 1) = 0

noncomputable def TEX (I : ListInstance) (k M Bx : ℕ) (P : Program) : ℕ :=
  (CKWP M k + forCost (k ^ M) 1 (CEXS I k + CCALL P Bx)) + 2
def TNX (n k Dl r : ℕ) : ℕ := CELIGP n k Dl + ((2 + forCost n 1 (5 + 4)) +
  (1 + 1 + ((1 + 1 + (2 + TPK n r + 2)) + TPK n r + 2)))
noncomputable def TBODY (I : ListInstance) (k Dl R0 r M Bx : ℕ) (P : Program) : ℕ :=
  CDEGP I.n + (CLOWC I.n Dl + ((Ex.v 40).size + (Ex.mul (.c R0) (.v 154)).size +
    (TEX I k M Bx P + TNX I.n k Dl r + 2)))
noncomputable def CSTEPc (I : ListInstance) (k Dl R0 r M Bx : ℕ) (P : Program) : ℕ :=
  (Ex.v 46).size + (Ex.c 0).size + (((Ex.c 0).size + (Ex.v 46).size + (TBODY I k Dl R0 r M Bx P + 0 + 2)) + 0 + 2)
def KST (n k r M Bx : ℕ) : ℕ := k ^ M * Bx + KPK n r

theorem forCost_mono {N N' S Tb : ℕ} (h : N ≤ N') : forCost N S Tb ≤ forCost N' S Tb := by
  unfold forCost; have := Nat.mul_le_mul_right (Tb + 4 + (1 + (S + 2)) + 2) h; omega

theorem small_not_XSTP (I : ListInstance) (c0 a : ℕ) (hc : 400 ≤ c0) (h1 : a < 130) (h2 : a ≠ 20) (h3 : a ≠ 43)
    (h4 : a ≠ 44) (h5 : a ≠ 46) (h6 : a ≠ 52) : ¬ XSTP I c0 a := by
  have := zArr_ge I 6; have := zArr_ge I 7; have := zArr_ge I 8; have := zArr_ge I 9
  have := zArr_ge I 10; have := zArr_ge I 11; have := zArr_ge I 13; have := zArr_ge I 14
  unfold XSTP XEX XS' XLF XS XL Slot; omega

theorem XSTP_lt (I : ListInstance) (c0 a : ℕ) (hc : zN0 I ≤ c0) (ha : XSTP I c0 a) (hb : a < zN0 I) :
    a < c0 := by omega

theorem XEX_mono (I : ListInstance) {c0 cur a : ℕ} (hc : c0 ≤ cur) (h : XEX I cur a) : XEX I c0 a := by
  unfold XEX XS' Slot at *; omega

section
variable {I : ListInstance} {W : ℕ}

set_option maxHeartbeats 1000000 in
theorem cstep_ht (k Dl R0 r M : ℕ) (hk : 1 ≤ k) (P : Program) (p q : Polynomial ℕ) (C : ℝ)
    (hdec : RandDecidesBy P p q encList ListInstance.n
      (fun J => MaxListLE k J ∧ IsBoundedGraph (1 / (R0 : ℝ)) (Dl : ℝ) J.G) ListColorable
      (fun J => C ^ J.n) (expErr 1) zeroErr)
    (Bx E STEP c0 : ℕ) (hML : MaxListLE k I) (hR0 : 1 ≤ R0)
    (hBx : ∀ Wl : List ℕ, Wl.length ≤ M → ∀ idx, budget p (yI I Wl k idx) (C ^ I.n) ≤ Bx)
    (hqE : ∀ Wl : List ℕ, Wl.length ≤ M → ∀ idx, q.eval (bitSize (yI I Wl k idx)) ≤ E)
    (hc0 : zN0 I ≤ c0) (hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP)
    (hroom : 4 * (2 ^ E + c0 + k ^ M * STEP + CPof P) + 2 * zL I + 200 < 2 ^ W)
    (hpw : 2 * (k * k ^ M) + M + 2 < 2 ^ W)
    (hBW : I.n + 2 < W) (hrW : r + 2 < 2 ^ W) (hkW : k < 2 ^ W) (hDl : Dl < 2 ^ W) (hrD : r ≤ Dl)
    (hR0W : R0 * I.n + R0 < 2 ^ W)
    (Φ : ℤ → ℤ → List ℕ → ℝ) (G : ℤ → List ℕ → ℕ → List ℕ → ℝ)
    (H0 : ∀ s l, Φ 1 s l = 1) (H0' : ∀ b l, 0 ≤ Φ b 1 l)
    (H1 : ∀ b Wl, b ≠ 1 → VW I M r Wl → I.n ≤ R0 * lowW I (· ∈ Wl) Dl →
      Φ b 0 Wl ≤ if ListColorable I then 1 - expErr 1 I.n else 0)
    (H2 : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → rkF (eligW I (· ∈ Wl) k Dl) I.n = 0 →
      Φ b 0 Wl ≤ Φ b 2 Wl)
    (H3a : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → 1 ≤ rkF (eligW I (· ∈ Wl) k Dl) I.n →
      Φ b 0 Wl ≤ (∑ y ∈ Finset.range (2 ^ I.n),
        G b Wl (selF (eligW I (· ∈ Wl) k Dl) (y % rkF (eligW I (· ∈ Wl) k Dl) I.n) I.n) []) / 2 ^ I.n)
    (H3b : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c →
      ∀ T : List ℕ, T.length < r → T.Nodup → (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) →
      G b Wl c T ≤ (∑ y ∈ Finset.range (2 ^ I.n), G b Wl c (T ++ [selF (avW I (· ∈ (Wl ++ [c]) ++ T) c)
        (y % rkF (avW I (· ∈ (Wl ++ [c]) ++ T) c) I.n) I.n])) / 2 ^ I.n)
    (H3c : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c →
      ∀ T : List ℕ, T.length = r → T.Nodup → (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) →
      G b Wl c T ≤ Φ b 0 ((Wl ++ [c]) ++ T))
    (σ0 : ℕ → ℤ) (Wl : List ℕ) (hS : SC I W M k STEP c0 Wl σ0) (hM : Wl.length + (r + 1) ≤ M)
    (hdiv : σ0 46 = 0 → Wl.length % (r + 1) = 0) :
    PSHT W (CSTEP k Dl R0 r P) (· = σ0)
      (fun σ => (∃ Wl', SC I W M k STEP c0 Wl' σ ∧
          ((σ 46 = 0 ∧ σ0 46 = 0 ∧ ∃ blk : List ℕ, blk.length = r + 1 ∧ Wl' = Wl ++ blk) ∨
           (σ 46 ≠ 0 ∧ Wl' = Wl))) ∧
        (∀ a, 16 ≤ a → ¬ XSTP I c0 a → σ a = σ0 a) ∧ (σ 44 = σ0 44 ∨ (σ 44 = 1 ∧ ListColorable I)))
      (phiV I Φ) (phiV I Φ) (0 + (0 + KST I.n k r M Bx)) (CSTEPc I k Dl R0 r M Bx P) := by
  have h := hS.hCW
  have hW := h.hC.hW; unfold WOK at hW
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  have g9 := zArr_ge I 9; have g6 := zArr_ge I 6; have l6 := zArr_lt I 6 (by norm_num)
  have d69 := zArr_disj I 6 9 (by norm_num)
  obtain ⟨cur, h43, hc0le, h46c, hcurle, hfresh⟩ := hS.hcur
  have hlW := h.len_le
  have hkM : k ^ Wl.length ≤ k ^ M := Nat.pow_le_pow_right hk (by omega)
  unfold CSTEP CSTEPc
  apply PSHT.ifEq (a := .v 46) (b := .c 0) (T1 := TBODY I k Dl R0 r M Bx P) (T2 := 0)
    (K := 0 + (0 + KST I.n k r M Bx)) (f := phiV I Φ) (phiV_inv I Φ) (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ e => by subst e; simp [Ex.ok])
  · refine PSHT.of_forall3 (fun σ ⟨e, h0⟩ => ?_)
    rw [e] at h0 ⊢
    have h0' : σ0 46 = 0 := by simpa [Ex.eval] using h0
    have hcur0 : cur = c0 := h46c h0'
    have hVW : VW I M r Wl := ⟨h.hnd, h.hlt, hM, hdiv h0'⟩
    have s1 : PSHT W (.st DEGP) (· = σ0) (fun σ => Fr (fun a => XD a ∨ Slot I 6 a) σ0 σ ∧
        AH I σ 6 I.n (fun u => (degW I (· ∈ Wl) u : ℤ))) (phiV I Φ) (phiV I Φ) 0 (CDEGP I.n) := by
      apply PSHT.st _ (phiV_inv I Φ) (phiV_inv I Φ)
      intro σ' e'; rw [e']
      refine (degp_ht h.hC).mono (fun _ h => h) (fun σ hh => ⟨hh, le_of_eq (phiV_congr I Φ _ _
        (fun a ha => (hh.1 a (by unfold XD Slot; omega)).symm))⟩) le_rfl
    refine PSHT.seq s1 (PSHT.of_forall3 (fun σ1 ⟨hf1, hD1⟩ => ?_))
    have c1 : CW I Wl W σ1 := h.fr hf1 (fun a ha => by
      rcases ha with ha | ha
      · unfold XD at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega)
      · exact slot_not_CWa I 6 (Or.inl rfl) a ha.1 ha.2)
    have s2 : PSHT W (.st (LOWC Dl)) (· = σ1) (fun σ => Fr XL σ1 σ ∧ σ 154 = lowW I (· ∈ Wl) Dl)
        (phiV I Φ) (phiV I Φ) 0 (CLOWC I.n Dl) := by
      apply PSHT.st _ (phiV_inv I Φ) (phiV_inv I Φ)
      intro σ' e'; rw [e']
      refine (lowc_ht c1.hC hD1 Dl hDl).mono (fun _ h => h) (fun σ hh => ⟨hh, le_of_eq (phiV_congr I Φ _ _
        (fun a ha => (hh.1 a (by unfold XL; omega)).symm))⟩) le_rfl
    refine PSHT.seq s2 (PSHT.of_forall3 (fun σ2 ⟨hf2, h154⟩ => ?_))
    have c2 : CW I Wl W σ2 := c1.fr hf2 (fun a ha => by
      unfold XL at ha; exact reg_not_CWa I a (by omega) (by omega) (by omega))
    have hD2 : AH I σ2 6 I.n (fun u => (degW I (· ∈ Wl) u : ℤ)) := hD1.fr I hf2 (fun a ha => by
      unfold XL at ha; omega)
    have F02 : ∀ a, ¬ (XD a ∨ Slot I 6 a ∨ XL a) → σ2 a = σ0 a := fun a ha => by
      rw [hf2 a (fun h' => ha (Or.inr (Or.inr h'))),
        hf1 a (fun h' => ha (h'.elim Or.inl (fun h'' => Or.inr (Or.inl h''))))]
    have e2 : ∀ a, a < 130 → σ2 a = σ0 a := fun a ha => F02 a (by unfold XD XL Slot; omega)
    have hlowle : lowW I (· ∈ Wl) Dl ≤ I.n := by
      unfold lowW; exact (Finset.card_filter_le _ _).trans (by simp)
    have hRl : R0 * lowW I (· ∈ Wl) Dl ≤ R0 * I.n := Nat.mul_le_mul_left _ hlowle
    have h40 : σ2 40 = I.n := c2.hC.regs.1
    have h46_2 : σ2 46 = 0 := by rw [e2 46 (by norm_num)]; exact h0'
    have h44_2 : σ2 44 = σ0 44 := e2 44 (by norm_num)
    have hphi2 : phiV I Φ σ2 = Φ (σ2 44) 0 Wl := by simp only [phiV, h46_2, wlOf_eq c2]
    have h43' : σ2 43 = cur := by rw [e2 43 (by norm_num), h43]
    have hfresh2 : ∀ a, cur ≤ a → σ2 a = 0 := fun a ha => by
      rw [F02 a (by unfold XD XL Slot; omega), hfresh a ha]
    try unfold TBODY
    apply PSHT.ite (a := .v 40) (b := .mul (.c R0) (.v 154)) (T1 := TEX I k M Bx P) (T2 := TNX I.n k Dl r)
      (K := KST I.n k r M Bx) (f := phiV I Φ) (phiV_inv I Φ) (by simp [Ex.depth])
      (by simp [Ex.depth]) (fun σ e => by
      subst e
      simp only [Ex.ok, Ex.eval, h154]
      refine ⟨by norm_num, by simp; omega, by norm_num, ?_⟩
      rw [show ((R0 : ℤ) * (lowW I (· ∈ Wl) Dl : ℤ)) = ((R0 * lowW I (· ∈ Wl) Dl : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]
      omega)
    ·
      refine PSHT.of_forall3 (fun σ ⟨e, hle⟩ => ?_)
      rw [e] at hle ⊢
      have hle' : I.n ≤ R0 * lowW I (· ∈ Wl) Dl := by
        simp only [Ex.eval, h40, h154] at hle; exact_mod_cast hle
      have hlow : (1 / (R0 : ℝ)) * I.n ≤ lowW I (· ∈ Wl) Dl := by
        have : (I.n : ℝ) ≤ (R0 : ℝ) * lowW I (· ∈ Wl) Dl := by exact_mod_cast hle'
        have hR : (0 : ℝ) < R0 := by exact_mod_cast hR0
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR]; linarith
      have hkS := Nat.mul_le_mul_right STEP hkM
      have hkk := Nat.mul_le_mul_left k hkM
      have hx := exb1_ht k hk P p q C (1 / (R0 : ℝ)) Dl hdec Bx E STEP cur σ2 Wl c2 hML hlow
        (hBx Wl (by omega)) (hqE Wl (by omega)) h43' (by rw [e2 45 (by norm_num)]; exact hS.h45) (by omega)
        hfresh2 hST (by omega) (by omega) Φ H0 H0' (fun hb => H1 _ Wl hb hVW hle')
      refine hx.mono (fun _ h => h) (fun σ ⟨hfr, h43x, hzx, hfo, h46x, hcx⟩ => ?_) (phiV_inv I Φ) (phiV_inv I Φ)
        (Inv16.const _) (phiV_inv I Φ) (fun _ _ => le_rfl) (fun σ e => by rw [e, hphi2])
        (by unfold KST; have := Nat.mul_le_mul_right Bx hkM; simp only [zero_add, add_zero]; omega) ?_
      · have hfr' : ∀ a, 16 ≤ a → ¬ XSTP I c0 a → σ a = σ0 a := fun a ha hX => by
          rw [hfr a ha (fun h' => hX (h'.elim (fun h'' => Or.inl (XEX_mono I (by omega) h''))
            (fun h'' => Or.inr (Or.inr (Or.inl h''))))),
            F02 a (fun h' => hX (by unfold XSTP; rcases h' with h' | h' | h'
                                    · right; right; right; left; unfold XL; unfold XD at h'; omega
                                    · right; right; right; right; exact h'
                                    · right; right; right; left; exact h'))]
        refine ⟨⟨Wl, ⟨hcx, ⟨cur + k ^ Wl.length * STEP, h43x, by omega, fun h' => by rw [h46x] at h'; simp at h',
          by omega, hzx⟩, ?_, Or.inr (Or.inl h46x)⟩, Or.inr ⟨by rw [h46x]; norm_num, rfl⟩⟩, hfr', ?_⟩
        · rw [hfr' 45 (by norm_num) (small_not_XSTP I c0 45 (by omega) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num))]; exact hS.h45
        · rcases hfo with hfo | hfo
          · exact Or.inl (by rw [hfo, h44_2])
          · exact Or.inr hfo
      · unfold TEX CKWP
        have := forCost_mono (S := 1) (Tb := (Ex.mul (.v 169) (.c k)).size + 1) (show Wl.length ≤ M by omega)
        have := forCost_mono (S := 1) (Tb := CEXS I k + CCALL P Bx) hkM
        simp only [Ex.size] at *
        omega
    ·
      refine PSHT.of_forall3 (fun σ ⟨e, hle⟩ => ?_)
      rw [e] at hle ⊢
      have hlt' : R0 * lowW I (· ∈ Wl) Dl < I.n := by
        simp only [Ex.eval, h40, h154] at hle; push_neg at hle; exact_mod_cast hle
      have hn := nexb_ht k Dl r σ2 Wl c2 hD2 hBW hrW hkW hDl hrD h46_2 Φ (G (σ2 44) Wl)
        (H2 _ Wl hVW hlt') (H3a _ Wl hVW hlt') (H3b _ Wl hVW hlt') (H3c _ Wl hVW hlt')
      refine hn.mono (fun _ h => h) (fun σ ⟨⟨Wl', hc', hor⟩, hfr⟩ => ?_) (phiV_inv I Φ) (phiV_inv I Φ)
        (Inv16.const _) (phiV_inv I Φ) (fun _ _ => le_rfl) (fun σ e => by rw [e, hphi2])
        (by unfold KST; omega) (by unfold TNX; simp only [Ex.size]; omega)
      have hfr' : ∀ a, 16 ≤ a → ¬ XSTP I c0 a → σ a = σ0 a := fun a ha hX => by
        rw [hfr a (fun h' => hX (by unfold XSTP; right; exact h'.elim Or.inl (fun h'' => Or.inr (Or.inl h'')))),
          F02 a (fun h' => hX (by unfold XSTP; rcases h' with h' | h' | h'
                                  · right; right; right; left; unfold XL; unfold XD at h'; omega
                                  · right; right; right; right; exact h'
                                  · right; right; right; left; exact h'))]
      have hsm : ∀ a, a < 130 → a ≠ 46 → a ≠ 52 → σ a = σ2 a := fun a ha h46 h52 => hfr a (fun h' => by
        rcases h' with h' | h'
        · exact small_not_XLF a (by omega) h52 h'
        · exact h46 h')
      have hbig : ∀ a, cur ≤ a → σ a = σ2 a := fun a ha => hfr a (fun h' => by
        have := zArr_lt I 9 (by norm_num); have := zArr_lt I 7 (by norm_num); have := zArr_lt I 8 (by norm_num)
        rcases h' with h' | h'
        · unfold XLF XS XL Slot at h'; omega
        · omega)
      refine ⟨⟨Wl', ⟨hc', ⟨cur, by rw [hsm 43 (by norm_num) (by norm_num) (by norm_num), h43'], hc0le,
        fun _ => hcur0, hcurle, fun a ha => by rw [hbig a ha]; exact hfresh2 a ha⟩, ?_, ?_⟩, ?_⟩, hfr', ?_⟩
      · rw [hsm 45 (by norm_num) (by norm_num) (by norm_num), e2 45 (by norm_num)]; exact hS.h45
      · rcases hor with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact Or.inr (Or.inr h2)
        · exact Or.inl h2
      · rcases hor with ⟨h2, e'⟩ | ⟨h2, blk, hb1, hb2⟩
        · exact Or.inr ⟨by rw [h2]; norm_num, e'⟩
        · exact Or.inl ⟨h2, h0', blk, hb1, hb2⟩
      · exact Or.inl (by rw [hsm 44 (by norm_num) (by norm_num) (by norm_num), h44_2])
  ·
    refine PSHT.of_forall3 (fun σ ⟨e, h0⟩ => ?_)
    rw [e] at h0 ⊢
    have h0' : σ0 46 ≠ 0 := by simpa [Ex.eval] using h0
    refine (PSHT.st (P := (· = σ0)) (g := phiV I Φ) (fun σ' e' => ?_) (phiV_inv I Φ) (phiV_inv I Φ)).mono
      (fun _ h => h) (fun _ h => h) (phiV_inv I Φ) (phiV_inv I Φ) (phiV_inv I Φ) (phiV_inv I Φ)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) (Nat.zero_le _) le_rfl
    rw [e']
    refine (SHT.skip _).mono (fun _ h => h) (fun σ e'' => ?_) le_rfl
    rw [e'']
    exact ⟨⟨⟨Wl, hS, Or.inr ⟨h0', rfl⟩⟩, fun a _ _ => rfl, Or.inl rfl⟩, le_rfl⟩

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def CONST (k Dl R0 r : ℕ) (P : Program) : PS := PS.forL 47 (.v 48) (CSTEP k Dl R0 r P)

def XCO (I : ListInstance) (c0 a : ℕ) : Prop := XSTP I c0 a ∨ a = 47

def CInv (I : ListInstance) (W M k STEP c0 r m : ℕ) (σT : ℕ → ℤ) (i : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ Wl : List ℕ, SC I W M k STEP c0 Wl σ ∧ Wl.length ≤ i * (r + 1) ∧ (σ 46 = 0 → Wl.length = i * (r + 1)) ∧
    (∀ a, 16 ≤ a → ¬ XCO I c0 a → σ a = σT a) ∧ (σ 44 = σT 44 ∨ (σ 44 = 1 ∧ ListColorable I)) ∧
    σ 48 = m

section
variable {I : ListInstance} {W : ℕ}

theorem SC.upd47 {M k STEP c0 : ℕ} {Wl : List ℕ} {σ : ℕ → ℤ} (h : SC I W M k STEP c0 Wl σ)
    (hc0 : zN0 I ≤ c0) (z : ℤ) : SC I W M k STEP c0 Wl (Function.update σ 47 z) := by
  have hfr : Fr (· = 47) σ (Function.update σ 47 z) := fun a ha => Function.update_of_ne ha _ _
  have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
  obtain ⟨cur, e1, e2, e3, e4, e5⟩ := h.hcur
  refine ⟨h.hCW.fr hfr (fun a ha => by
      rw [ha]; exact small_not_CWa I 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)),
    ⟨cur, by rw [hfr 43 (by norm_num)]; exact e1, e2, fun h' => e3 (by rwa [hfr 46 (by norm_num)] at h'), e4,
      fun a ha => by rw [hfr a (by omega)]; exact e5 a ha⟩,
    by rw [hfr 45 (by norm_num)]; exact h.h45, by rw [hfr 46 (by norm_num)]; exact h.h46⟩

theorem CInv.upd {M k STEP c0 r m i : ℕ} {σT σ : ℕ → ℤ} (h : CInv I W M k STEP c0 r m σT i σ)
    (hc0 : zN0 I ≤ c0) (z : ℤ) : CInv I W M k STEP c0 r m σT i (Function.update σ 47 z) := by
  obtain ⟨Wl, hS, h1, h2, h3, h4, h5⟩ := h
  have hfr : Fr (· = 47) σ (Function.update σ 47 z) := fun a ha => Function.update_of_ne ha _ _
  refine ⟨Wl, hS.upd47 hc0 z, h1, fun h' => h2 (by rwa [hfr 46 (by norm_num)] at h'), fun a ha hX => ?_,
    by rw [hfr 44 (by norm_num)]; exact h4, by rw [hfr 48 (by norm_num)]; exact h5⟩
  rw [hfr a (fun e => hX (Or.inr e))]; exact h3 a ha hX

end

structure StepEnv (I : ListInstance) (W k Dl R0 r M : ℕ) (P : Program) (p q : Polynomial ℕ) (C : ℝ)
    (Bx E STEP c0 : ℕ) : Prop where
  hk : 1 ≤ k
  hdec : RandDecidesBy P p q encList ListInstance.n
      (fun J => MaxListLE k J ∧ IsBoundedGraph (1 / (R0 : ℝ)) (Dl : ℝ) J.G) ListColorable
      (fun J => C ^ J.n) (expErr 1) zeroErr
  hML : MaxListLE k I
  hR0 : 1 ≤ R0
  hBx : ∀ Wl : List ℕ, Wl.length ≤ M → ∀ idx, budget p (yI I Wl k idx) (C ^ I.n) ≤ Bx
  hqE : ∀ Wl : List ℕ, Wl.length ≤ M → ∀ idx, q.eval (bitSize (yI I Wl k idx)) ≤ E
  hc0 : zN0 I ≤ c0
  hST : 2 ^ E + zL I + CPof P + 1 ≤ STEP
  hroom : 4 * (2 ^ E + c0 + k ^ M * STEP + CPof P) + 2 * zL I + 200 < 2 ^ W
  hpw : 2 * (k * k ^ M) + M + 2 < 2 ^ W
  hBW : I.n + 2 < W
  hrW : r + 2 < 2 ^ W
  hkW : k < 2 ^ W
  hDl : Dl < 2 ^ W
  hrD : r ≤ Dl
  hR0W : R0 * I.n + R0 < 2 ^ W

structure StepMath (I : ListInstance) (k Dl R0 r M : ℕ) (Φ : ℤ → ℤ → List ℕ → ℝ)
    (G : ℤ → List ℕ → ℕ → List ℕ → ℝ) : Prop where
  H0 : ∀ s l, Φ 1 s l = 1
  H0' : ∀ b l, 0 ≤ Φ b 1 l
  H1 : ∀ b Wl, b ≠ 1 → VW I M r Wl → I.n ≤ R0 * lowW I (· ∈ Wl) Dl →
      Φ b 0 Wl ≤ if ListColorable I then 1 - expErr 1 I.n else 0
  H2 : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → rkF (eligW I (· ∈ Wl) k Dl) I.n = 0 →
      Φ b 0 Wl ≤ Φ b 2 Wl
  H3a : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → 1 ≤ rkF (eligW I (· ∈ Wl) k Dl) I.n →
      Φ b 0 Wl ≤ (∑ y ∈ Finset.range (2 ^ I.n),
        G b Wl (selF (eligW I (· ∈ Wl) k Dl) (y % rkF (eligW I (· ∈ Wl) k Dl) I.n) I.n) []) / 2 ^ I.n
  H3b : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c →
      ∀ T : List ℕ, T.length < r → T.Nodup → (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) →
      G b Wl c T ≤ (∑ y ∈ Finset.range (2 ^ I.n), G b Wl c (T ++ [selF (avW I (· ∈ (Wl ++ [c]) ++ T) c)
        (y % rkF (avW I (· ∈ (Wl ++ [c]) ++ T) c) I.n) I.n])) / 2 ^ I.n
  H3c : ∀ b Wl, VW I M r Wl → R0 * lowW I (· ∈ Wl) Dl < I.n → ∀ c, c < I.n → eligW I (· ∈ Wl) k Dl c →
      ∀ T : List ℕ, T.length = r → T.Nodup → (∀ u ∈ T, avW I (· ∈ Wl ++ [c]) c u) →
      G b Wl c T ≤ Φ b 0 ((Wl ++ [c]) ++ T)

section
variable {I : ListInstance} {W : ℕ}

theorem const_ht {k Dl R0 r m : ℕ} {P : Program} {p q : Polynomial ℕ} {C : ℝ} {Bx E STEP c0 : ℕ}
    (hE : StepEnv I W k Dl R0 r (m * (r + 1)) P p q C Bx E STEP c0)
    {Φ : ℤ → ℤ → List ℕ → ℝ} {G : ℤ → List ℕ → ℕ → List ℕ → ℝ}
    (hM : StepMath I k Dl R0 r (m * (r + 1)) Φ G) (hmW : m + 2 < 2 ^ W)
    (σT : ℕ → ℤ) (hT : SC I W (m * (r + 1)) k STEP c0 [] σT) (h46 : σT 46 = 0) (h48 : σT 48 = m) :
    PSHT W (CONST k Dl R0 r P) (· = σT)
      (fun σ => CInv I W (m * (r + 1)) k STEP c0 r m σT m σ ∧ σ 47 = m)
      (phiV I Φ) (phiV I Φ) (m * (0 + (0 + KST I.n k r (m * (r + 1)) Bx)))
      (forCost m (Ex.v 48).size (CSTEPc I k Dl R0 r (m * (r + 1)) Bx P)) := by
  have hc0 := hE.hc0
  apply PSHT.forL m (CInv I W (m * (r + 1)) k STEP c0 r m σT) (fun _ => phiV I Φ) (by norm_num)
    (by simp [Ex.depth]) hmW
  · intro σ e; subst e
    exact CInv.upd ⟨[], hT, by simp, fun _ => by simp, fun a _ _ => rfl, Or.inl rfl, h48⟩ hc0 0
  · intro j σ _ ⟨_, _, _, _, _, _, h5⟩
    exact ⟨by simp [Ex.ok], by simp [Ex.eval, h5]⟩
  · intro j σ z h; exact h.upd hc0 z
  · intro j; exact phiV_inv I Φ
  · intro j σ z
    exact phiV_congr I Φ _ _ (fun a ha => Function.update_of_ne (by
      have := zArr_ge I 9; rcases ha with ha | ha | ha | ha <;> omega) _ _)
  · intro j hj
    apply PSHT.of_forall3
    rintro σ0 ⟨⟨Wl, hS, hl1, hl2, hfrT, hfoT, h48'⟩, h47⟩
    have hz : 400 ≤ zN0 I := by have := zArr_ge I 15; have := zArr_lt I 15 (by norm_num); omega
    have hlen : Wl.length + (r + 1) ≤ m * (r + 1) := by
      have : (j + 1) * (r + 1) ≤ m * (r + 1) := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this; omega
    have hs := cstep_ht k Dl R0 r (m * (r + 1)) hE.hk P p q C hE.hdec Bx E STEP c0 hE.hML hE.hR0 hE.hBx
      hE.hqE hE.hc0 hE.hST hE.hroom hE.hpw hE.hBW hE.hrW hE.hkW hE.hDl hE.hrD hE.hR0W Φ G hM.H0 hM.H0'
      hM.H1 hM.H2 hM.H3a hM.H3b hM.H3c σ0 Wl hS hlen
      (fun h0 => by rw [hl2 h0]; simp)
    refine hs.mono (fun _ h => h) (fun σ ⟨⟨Wl', hS', hor⟩, hfr, hfo⟩ => ⟨⟨Wl', hS', ?_, ?_, ?_, ?_, ?_⟩, ?_⟩)
      (phiV_inv I Φ) (phiV_inv I Φ) (phiV_inv I Φ) (phiV_inv I Φ) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      le_rfl le_rfl
    · rcases hor with ⟨_, h0, blk, hb, rfl⟩ | ⟨_, rfl⟩
      · rw [List.length_append, hb, hl2 h0, add_mul, one_mul]
      · have : j * (r + 1) ≤ (j + 1) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
    · intro h0
      rcases hor with ⟨_, h00, blk, hb, rfl⟩ | ⟨h0', _⟩
      · rw [List.length_append, hb, hl2 h00, add_mul, one_mul]
      · exact absurd h0 h0'
    · intro a ha hX
      rw [hfr a ha (fun h' => hX (Or.inl h'))]; exact hfrT a ha hX
    · rcases hfo with hfo | hfo
      · rw [hfo]; exact hfoT
      · exact Or.inr hfo
    · rw [hfr 48 (by norm_num) (small_not_XSTP I c0 48 (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))]; exact h48'
    · rw [hfr 47 (by norm_num) (small_not_XSTP I c0 47 (by omega) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))]; exact h47

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

section
variable (I : ListInstance) (k Δ₁ : ℕ) (w : Fin I.n → ℕ)

noncomputable def wN (u : ℕ) : ℕ := if h : u < I.n then w ⟨u, h⟩ else 0

def badN (u : ℕ) : Prop := ∃ h : u < I.n, IsBad k Δ₁ I w ⟨u, h⟩

def cleanP (c : ℕ) (T : List ℕ) : Prop := badN I k Δ₁ w c ∧ ∀ u ∈ T, wN I w u ∉ LN I c

def cleanAt (r : ℕ) (l : List ℕ) (j : ℕ) : Prop :=
  cleanP I k Δ₁ w (l.getD (j * (r + 1)) 0) ((l.drop (j * (r + 1) + 1)).take r)

noncomputable def sC (r : ℕ) (l : List ℕ) : ℕ :=
  ((Finset.range (l.length / (r + 1))).filter (cleanAt I k Δ₁ w r l)).card

theorem sC_le (r : ℕ) (l : List ℕ) : sC I k Δ₁ w r l ≤ l.length / (r + 1) := by
  unfold sC; exact (Finset.card_filter_le _ _).trans (by simp)

theorem cleanAt_append (r : ℕ) (l X : List ℕ) (j : ℕ) (hj : (j + 1) * (r + 1) ≤ l.length) :
    cleanAt I k Δ₁ w r (l ++ X) j ↔ cleanAt I k Δ₁ w r l j := by
  unfold cleanAt
  have h1 : j * (r + 1) < l.length := by nlinarith
  have h2 : j * (r + 1) + 1 + r ≤ l.length := by nlinarith
  rw [List.getD_append _ _ _ _ h1, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem sC_append (r : ℕ) (l T : List ℕ) (c : ℕ) (hl : l.length % (r + 1) = 0) (hT : T.length = r) :
    sC I k Δ₁ w r ((l ++ [c]) ++ T) = sC I k Δ₁ w r l + if cleanP I k Δ₁ w c T then 1 else 0 := by
  obtain ⟨i, hi⟩ : ∃ i, l.length = i * (r + 1) := ⟨l.length / (r + 1), by
    have := Nat.div_add_mod l.length (r + 1); rw [hl] at this; linarith⟩
  have hlen : ((l ++ [c]) ++ T).length / (r + 1) = i + 1 := by
    simp only [List.length_append, List.length_singleton, hT, hi]
    rw [show i * (r + 1) + 1 + r = (i + 1) * (r + 1) by ring]; simp
  have hl' : l.length / (r + 1) = i := by rw [hi]; simp
  unfold sC
  rw [hlen, hl', Finset.range_add_one, Finset.filter_insert]
  have hfilt : (Finset.range i).filter (cleanAt I k Δ₁ w r ((l ++ [c]) ++ T)) =
      (Finset.range i).filter (cleanAt I k Δ₁ w r l) := by
    apply Finset.filter_congr
    intro j hj
    rw [List.append_assoc]
    exact cleanAt_append I k Δ₁ w r l _ j (by rw [hi]; exact Nat.mul_le_mul_right _ (Finset.mem_range.mp hj))
  have hlast : cleanAt I k Δ₁ w r ((l ++ [c]) ++ T) i ↔ cleanP I k Δ₁ w c T := by
    unfold cleanAt
    rw [List.append_assoc, ← hi, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.drop_append]
    have : List.take r (List.drop (l.length + 1) l ++ List.drop (l.length + 1 - l.length) ([c] ++ T)) = T := by
      rw [List.drop_eq_nil_of_le (by omega)]; simp [List.take_of_length_le, hT]
    rw [this]; simp
  rw [hfilt]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem (by simp)]
  · exact absurd (hlast.mp h1) h2
  · exact absurd (hlast.mpr h2) h1
  · rfl

theorem card_fin_filter (p : Fin I.n → Prop) :
    ((Finset.range I.n).filter (fun v => ∃ h : v < I.n, p ⟨v, h⟩)).card = (Finset.univ.filter p).card := by
  symm
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨v.2, v.2, hv⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro v hv; simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨_, h, hp⟩ := hv
    exact ⟨⟨v, h⟩, by simpa using hp, rfl⟩

theorem badCount_eq : badCount k Δ₁ I w = ((Finset.range I.n).filter (badN I k Δ₁ w)).card := by
  unfold badCount badN; convert (card_fin_filter I (IsBad k Δ₁ I w)).symm using 2
  ext v; simp only [Finset.mem_filter]

theorem elig_bad_count (l : List ℕ) (Dl : ℕ) :
    ((Finset.range I.n).filter (badN I k Δ₁ w)).card ≤
      ((Finset.range I.n).filter (fun v => eligW I (· ∈ l) k Dl v ∧ badN I k Δ₁ w v)).card + l.length +
        lowW I (· ∈ l) Dl := by
  have hsub : (Finset.range I.n).filter (badN I k Δ₁ w) ⊆
      ((Finset.range I.n).filter (fun v => eligW I (· ∈ l) k Dl v ∧ badN I k Δ₁ w v) ∪ l.toFinset) ∪
        (Finset.range I.n).filter (fun u => degW I (· ∈ l) u ≤ Dl) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvn, hb⟩ := hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    by_cases hl : v ∈ l
    · exact Or.inl (Or.inr hl)
    by_cases hd : degW I (· ∈ l) v ≤ Dl
    · exact Or.inr ⟨hvn, hd⟩
    left; left
    refine ⟨hvn, ⟨hl, ?_, by omega⟩, hb⟩
    obtain ⟨h, hact, _⟩ := hb
    unfold szN LN; rw [dif_pos h]; exact hact
  have := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((Finset.range I.n).filter (fun v => eligW I (· ∈ l) k Dl v ∧ badN I k Δ₁ w v) ∪ l.toFinset)
    ((Finset.range I.n).filter (fun u => degW I (· ∈ l) u ≤ Dl))
  have h2 := Finset.card_union_le ((Finset.range I.n).filter (fun v => eligW I (· ∈ l) k Dl v ∧ badN I k Δ₁ w v))
    l.toFinset
  have h3 := List.toFinset_card_le l
  unfold lowW
  omega

theorem bad_leaves (c : ℕ) (hc : badN I k Δ₁ w c) :
    ((Finset.range I.n).filter (fun v => adjN I c v ∧ wN I w v ∈ LN I c)).card ≤ k * Δ₁ := by
  obtain ⟨hcn, hact, hcol⟩ := hc
  have hsub : (Finset.range I.n).filter (fun v => adjN I c v ∧ wN I w v ∈ LN I c) ⊆
      (I.L ⟨c, hcn⟩).biUnion (fun col => (Finset.range I.n).filter
        (fun v => ∃ h : v < I.n, I.G.Adj ⟨c, hcn⟩ ⟨v, h⟩ ∧ w ⟨v, h⟩ = col)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvn, ⟨_, hvn', hadj⟩, hcolv⟩ := hv
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    unfold LN at hcolv; rw [dif_pos hcn] at hcolv
    unfold wN at hcolv; rw [dif_pos hvn] at hcolv
    exact ⟨_, hcolv, hvn, hvn, hadj, rfl⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc ∑ col ∈ I.L ⟨c, hcn⟩, ((Finset.range I.n).filter
        (fun v => ∃ h : v < I.n, I.G.Adj ⟨c, hcn⟩ ⟨v, h⟩ ∧ w ⟨v, h⟩ = col)).card
      ≤ ∑ col ∈ I.L ⟨c, hcn⟩, Δ₁ := Finset.sum_le_sum (fun col hcol' => by
        have := card_fin_filter I (fun u => I.G.Adj ⟨c, hcn⟩ u ∧ w u = col)
        have h2 := hcol col hcol'
        calc _ = (Finset.univ.filter (fun u => I.G.Adj ⟨c, hcn⟩ u ∧ w u = col)).card := by
              convert this using 2 <;> (ext v; simp only [Finset.mem_filter])
          _ ≤ Δ₁ := by convert h2 using 2)
    _ = k * Δ₁ := by rw [Finset.sum_const, smul_eq_mul]; unfold IsActive at hact; rw [hact]

theorem av_count' (l T : List ℕ) (c Dl : ℕ) (hcW : c ∉ l) :
    degW I (· ∈ l) c ≤ rkF (avW I (· ∈ (l ++ [c]) ++ T) c) I.n + T.length := by
  unfold rkF degW
  have hsub : (Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ l ↔ w ∈ l)) \ T.toFinset ⊆
      (Finset.range I.n).filter (avW I (· ∈ (l ++ [c]) ++ T) c) := by
    intro u hu
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hu ⊢
    obtain ⟨⟨hu1, hadj, hiff⟩, huT⟩ := hu
    refine ⟨hu1, fun hm => ?_, hadj⟩
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with (hm | hm) | hm
    · exact hcW (hiff.mpr hm)
    · subst hm; obtain ⟨_, _, ha⟩ := hadj; exact absurd ha (I.G.irrefl)
    · exact huT hm
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.le_card_sdiff T.toFinset ((Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ l ↔ w ∈ l)))
  have h3 := List.toFinset_card_le T
  have hf : ((Finset.range I.n).filter (fun w => adjN I c w ∧ (c ∈ l ↔ w ∈ l))).card ≤
      rkF (avW I (· ∈ (l ++ [c]) ++ T) c) I.n + T.length := by unfold rkF; omega
  convert hf using 3
  unfold rkF; simp only [Finset.filter_congr_decidable]

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

section
variable (I : ListInstance) (k Δ₁ : ℕ) (w : Fin I.n → ℕ) (r m : ℕ) (κ π ρ γ : ℝ)

noncomputable def qv (c : ℕ) (T : List ℕ) : ℝ :=
  if cleanP I k Δ₁ w c T then 1 - ((r : ℝ) - T.length) / (2 * r) else 0

noncomputable def PhiB : ℤ → ℤ → List ℕ → ℝ := fun b s l =>
  if b = 1 then 1 else if s = 0 then
    κ * (π * ((sC I k Δ₁ w r l : ℝ) + ρ * ((m : ℝ) - ((l.length / (r + 1) : ℕ) : ℝ))) - γ * m) else 0

noncomputable def GBc : ℤ → List ℕ → ℕ → List ℕ → ℝ := fun b l c T =>
  if b = 1 then 1 else
    κ * (π * ((sC I k Δ₁ w r l : ℝ) + qv I k Δ₁ w r c T +
      ρ * ((m : ℝ) - ((l.length / (r + 1) : ℕ) : ℝ) - 1)) - γ * m)

theorem one_sub_div_nonneg (x : ℕ) : 0 ≤ 1 - ((r : ℝ) - x) / (2 * r) := by
  have : ((r : ℝ) - x) / (2 * r) ≤ 1 := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp
    · rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ x := by positivity
      have : (1 : ℝ) ≤ r := by exact_mod_cast h
      linarith
  linarith

theorem qv_nonneg (c : ℕ) (T : List ℕ) : 0 ≤ qv I k Δ₁ w r c T := by
  unfold qv; split_ifs
  · exact one_sub_div_nonneg r T.length
  · exact le_rfl

end

structure CaseB (I : ListInstance) (k Δ₁ : ℕ) (w : Fin I.n → ℕ) (Dl R0 r m : ℕ) (β κ π ρ γ : ℝ) : Prop where
  hw : IsListColoring I w
  hbad : β * I.n < badCount k Δ₁ I w
  hR0 : 1 ≤ R0
  hMn : ((m * (r + 1) : ℕ) : ℝ) + I.n / R0 ≤ β * I.n / 2
  hDl : r * (1 + 4 * (k * Δ₁)) ≤ Dl
  hr : 1 ≤ r
  hκ : 0 ≤ κ
  hκm : κ * m ≤ 1 / 4
  hπ0 : 0 ≤ π
  hπ1 : π ≤ 1
  hρ0 : 0 ≤ ρ
  hρ1 : ρ ≤ 1
  hρβ : 8 * ρ ≤ β
  hγ : 0 ≤ γ

section
variable {I : ListInstance} {k Δ₁ : ℕ} {w : Fin I.n → ℕ} {Dl R0 r m : ℕ} {β κ π ρ γ : ℝ}

theorem CaseB.elig_bad (h : CaseB I k Δ₁ w Dl R0 r m β κ π ρ γ) (Wl : List ℕ)
    (hV : VW I (m * (r + 1)) r Wl) (hlow : R0 * lowW I (· ∈ Wl) Dl < I.n) :
    β * I.n / 2 < (((Finset.range I.n).filter
      (fun v => eligW I (· ∈ Wl) k Dl v ∧ badN I k Δ₁ w v)).card : ℝ) := by
  have h1 := elig_bad_count I k Δ₁ w Wl Dl
  rw [← badCount_eq] at h1
  have h1' : (badCount k Δ₁ I w : ℝ) ≤ (((Finset.range I.n).filter
      (fun v => eligW I (· ∈ Wl) k Dl v ∧ badN I k Δ₁ w v)).card : ℝ) + Wl.length +
        lowW I (· ∈ Wl) Dl := by exact_mod_cast h1
  have hl : (Wl.length : ℝ) ≤ ((m * (r + 1) : ℕ) : ℝ) := by
    have := hV.2.2.1; exact_mod_cast (by omega : Wl.length ≤ m * (r + 1))
  have hR : (1 : ℝ) ≤ R0 := by exact_mod_cast h.hR0
  have hlw : (lowW I (· ∈ Wl) Dl : ℝ) ≤ I.n / R0 := by
    rw [le_div_iff₀ (by linarith)]
    have : ((R0 * lowW I (· ∈ Wl) Dl : ℕ) : ℝ) ≤ I.n := by exact_mod_cast hlow.le
    push_cast at this; linarith
  have := h.hbad; have := h.hMn
  linarith

theorem CaseB.n_pos (h : CaseB I k Δ₁ w Dl R0 r m β κ π ρ γ) : 1 ≤ I.n := by
  rcases Nat.eq_zero_or_pos I.n with h0 | h0
  · have hb := h.hbad
    have : badCount k Δ₁ I w = 0 := by
      unfold badCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v; exact absurd v.2 (by omega)
    rw [this, h0] at hb; simp at hb
  · exact h0

theorem CaseB.beta_nonneg (h : CaseB I k Δ₁ w Dl R0 r m β κ π ρ γ) : 0 ≤ β := by
  have := h.hρ0; have := h.hρβ; linarith

theorem sel_avg_ge2' (fl bad : ℕ → Prop) (n B : ℕ) (F : ℕ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : 1 ≤ rkF fl n)
    (hB : rkF fl n ≤ 2 ^ B) (hF : ∀ v, v < n → fl v → a ≤ F v) (hG : ∀ v, v < n → fl v → ¬ bad v → b ≤ F v)
    (K : ℕ) (hK : ((Finset.range n).filter (fun v => fl v ∧ bad v)).card ≤ K) :
    b - (b - a) * (2 * (K : ℝ) / rkF fl n) ≤
      (∑ y ∈ Finset.range (2 ^ B), F (selF fl (y % rkF fl n) n)) / 2 ^ B := by
  refine le_trans ?_ (sel_avg_ge2 fl bad n B F a b hab hc hB hF hG)
  have hK' : (((Finset.range n).filter (fun v => fl v ∧ bad v)).card : ℝ) ≤ K := by exact_mod_cast hK
  have hN : (0 : ℝ) < rkF fl n := by exact_mod_cast hc
  have : 2 * (((Finset.range n).filter (fun v => fl v ∧ bad v)).card : ℝ) / rkF fl n ≤ 2 * (K : ℝ) / rkF fl n :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ b - a)
  linarith

theorem caseB_math (h : CaseB I k Δ₁ w Dl R0 r m β κ π ρ γ) :
    StepMath I k Dl R0 r (m * (r + 1)) (PhiB I k Δ₁ w r m κ π ρ γ) (GBc I k Δ₁ w r m κ π ρ γ) := by
  have hκπ : 0 ≤ κ * π := mul_nonneg h.hκ h.hπ0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h.hr
  have hβ0 := h.beta_nonneg
  have hn1 := h.n_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l; simp [PhiB]
  · intro b l; simp only [PhiB, one_ne_zero, if_false]; split_ifs <;> norm_num
  ·
    intro b Wl hb hV hlow
    have hcol : ListColorable I := ⟨w, h.hw⟩
    rw [if_pos hcol]
    unfold PhiB; rw [if_neg hb, if_pos rfl]
    set i := Wl.length / (r + 1)
    have hlm : Wl.length ≤ m * (r + 1) := by have := hV.2.2.1; omega
    have him : i ≤ m := Nat.div_le_of_le_mul (by linarith [hlm, Nat.mul_comm m (r + 1)])
    have hsC : sC I k Δ₁ w r Wl ≤ m := (sC_le I k Δ₁ w r Wl).trans him
    have hsC' : (sC I k Δ₁ w r Wl : ℝ) ≤ m := by exact_mod_cast hsC
    have him' : (i : ℝ) ≤ m := by exact_mod_cast him
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have hs0 : (0 : ℝ) ≤ sC I k Δ₁ w r Wl := by positivity
    set X : ℝ := (sC I k Δ₁ w r Wl : ℝ) + ρ * ((m : ℝ) - i)
    have hX0 : 0 ≤ X := by have := mul_nonneg h.hρ0 (by linarith : (0 : ℝ) ≤ m - i); linarith
    have hX : X ≤ 2 * m := by
      have : ρ * ((m : ℝ) - i) ≤ 1 * ((m : ℝ) - i) := mul_le_mul_of_nonneg_right h.hρ1 (by linarith)
      linarith
    have hπX : π * X ≤ X := by nlinarith [h.hπ1]
    have hγm : 0 ≤ γ * m := mul_nonneg h.hγ (by positivity)
    have h1 : κ * (π * X - γ * m) ≤ 1 / 2 := by
      have := h.hκm; nlinarith [h.hκ]
    have he : Real.exp (-(1 * (I.n : ℝ))) ≤ 1 / 2 := by
      have hn : (1 : ℝ) ≤ I.n := by exact_mod_cast hn1
      have h2 : Real.exp (-(1 * (I.n : ℝ))) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have h3 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
      have h4 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have h5 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      linarith
    show κ * (π * X - γ * m) ≤ 1 - Real.exp (-(1 * (I.n : ℝ)))
    linarith
  ·
    intro b Wl hV hlow h0
    exfalso
    have := h.elig_bad Wl hV hlow
    have hsub : ((Finset.range I.n).filter (fun v => eligW I (· ∈ Wl) k Dl v ∧ badN I k Δ₁ w v)).card ≤
        rkF (eligW I (· ∈ Wl) k Dl) I.n := by
      unfold rkF; exact Finset.card_le_card (fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩)
    rw [h0] at hsub
    have : (((Finset.range I.n).filter (fun v => eligW I (· ∈ Wl) k Dl v ∧ badN I k Δ₁ w v)).card : ℝ) = 0 := by
      exact_mod_cast (by omega : ((Finset.range I.n).filter (fun v => eligW I (· ∈ Wl) k Dl v ∧ badN I k Δ₁ w v)).card = 0)
    have : (0 : ℝ) ≤ β * I.n / 2 := by positivity
    linarith
  ·
    intro b Wl hV hlow hc
    by_cases hb : b = 1
    · subst hb; simp [PhiB, GBc]
    set fl := eligW I (· ∈ Wl) k Dl
    set N := rkF fl I.n with hN
    set a : ℝ := κ * (π * ((sC I k Δ₁ w r Wl : ℝ) + 0 + ρ * ((m : ℝ) - ((Wl.length / (r + 1) : ℕ) : ℝ) - 1)) - γ * m)
    have hF : ∀ v, v < I.n → fl v → a ≤ GBc I k Δ₁ w r m κ π ρ γ b Wl v [] := by
      intro v _ _
      simp only [GBc, if_neg hb, a]
      have := qv_nonneg I k Δ₁ w r v []
      have := mul_le_mul_of_nonneg_left this hκπ
      nlinarith
    have hNB : N ≤ 2 ^ I.n := (rkF_le fl I.n).trans (Nat.lt_two_pow_self).le
    have hsel := sel_avg_ge fl I.n I.n (fun v => GBc I k Δ₁ w r m κ π ρ γ b Wl v []) a hc hNB hF
    refine le_trans ?_ hsel
    set E := (Finset.range I.n).filter (fun v => fl v ∧ badN I k Δ₁ w v)
    have hE := h.elig_bad Wl hV hlow
    have hS : κ * π / 2 * E.card ≤ ∑ v ∈ (Finset.range I.n).filter fl,
        (GBc I k Δ₁ w r m κ π ρ γ b Wl v [] - a) := by
      have hpt : ∀ v ∈ (Finset.range I.n).filter fl,
          (if badN I k Δ₁ w v then κ * π / 2 else 0) ≤ GBc I k Δ₁ w r m κ π ρ γ b Wl v [] - a := by
        intro v hv
        have hge := hF v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2
        split_ifs with hbv
        · simp only [GBc, if_neg hb, a, qv]
          rw [if_pos ⟨hbv, by simp⟩]
          have : (1 : ℝ) - ((r : ℝ) - (([] : List ℕ).length : ℕ)) / (2 * r) = 1 / 2 := by
            simp; field_simp; ring
          rw [this]; apply le_of_eq; ring
        · linarith
      refine le_trans ?_ (Finset.sum_le_sum hpt)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        Finset.filter_filter, mul_comm]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hc
    have hNn : (N : ℝ) ≤ I.n := by exact_mod_cast rkF_le fl I.n
    have hgoal : κ * π * ρ ≤ (∑ v ∈ (Finset.range I.n).filter fl,
        (GBc I k Δ₁ w r m κ π ρ γ b Wl v [] - a)) / (2 * N) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : κ * π * ρ * (2 * N) ≤ κ * π * ρ * (2 * I.n) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκπ h.hρ0)
      have h2 : κ * π * ρ * (2 * I.n) ≤ κ * π / 2 * E.card := by
        have := h.hρβ
        have h3 : ρ * (2 * I.n) ≤ (β * I.n / 2) / 2 := by
          have : (0 : ℝ) ≤ I.n := by positivity
          nlinarith
        have h4 : ρ * (2 * I.n) ≤ (E.card : ℝ) / 2 := by linarith
        calc κ * π * ρ * (2 * I.n) = κ * π * (ρ * (2 * I.n)) := by ring
          _ ≤ κ * π * ((E.card : ℝ) / 2) := mul_le_mul_of_nonneg_left h4 hκπ
          _ = κ * π / 2 * E.card := by ring
      linarith
    have heq : PhiB I k Δ₁ w r m κ π ρ γ b 0 Wl = a + κ * π * ρ := by
      simp only [PhiB, if_neg hb, if_pos rfl, a, if_true, ↓reduceIte]; ring
    rw [heq]; linarith
  ·
    intro b Wl hV hlow c hcn hce T hT hTn hTa
    by_cases hb : b = 1
    · subst hb; simp [GBc]
    have hcW : c ∉ Wl := hce.1
    have hav := av_count' I Wl T c Dl hcW
    set fl := avW I (· ∈ (Wl ++ [c]) ++ T) c
    set N := rkF fl I.n with hN
    have hav' : degW I (· ∈ Wl) c ≤ N + T.length := hav
    have hdeg := hce.2.2
    have hDl := h.hDl
    have hNge : 4 * r * (k * Δ₁) + 1 ≤ N := by
      have e1 : r * (1 + 4 * (k * Δ₁)) = r + 4 * (r * (k * Δ₁)) := by ring
      have e2 : 4 * r * (k * Δ₁) = 4 * (r * (k * Δ₁)) := by ring
      rw [e1] at hDl; rw [e2]
      generalize r * (k * Δ₁) = X at hDl ⊢
      have : T.length < r := hT
      omega
    have hc1 : 1 ≤ N := by omega
    have hNB : N ≤ 2 ^ I.n := (rkF_le fl I.n).trans (Nat.lt_two_pow_self).le
    set a : ℝ := κ * (π * ((sC I k Δ₁ w r Wl : ℝ) + 0 + ρ * ((m : ℝ) - ((Wl.length / (r + 1) : ℕ) : ℝ) - 1)) - γ * m)
    have hF : ∀ v, v < I.n → fl v → a ≤ GBc I k Δ₁ w r m κ π ρ γ b Wl c (T ++ [v]) := by
      intro v _ _
      simp only [GBc, if_neg hb, a]
      have := qv_nonneg I k Δ₁ w r c (T ++ [v])
      have := mul_le_mul_of_nonneg_left this hκπ
      nlinarith
    by_cases hcl : cleanP I k Δ₁ w c T
    · set Q1 : ℝ := 1 - ((r : ℝ) - (T.length + 1 : ℕ)) / (2 * r)
      set bb : ℝ := κ * (π * ((sC I k Δ₁ w r Wl : ℝ) + Q1 + ρ * ((m : ℝ) - ((Wl.length / (r + 1) : ℕ) : ℝ) - 1)) - γ * m)
      have hab : a ≤ bb := by
        have hQ : 0 ≤ Q1 := one_sub_div_nonneg r _
        simp only [a, bb]; have := mul_le_mul_of_nonneg_left hQ hκπ; nlinarith
      have hG : ∀ v, v < I.n → fl v → ¬ (wN I w v ∈ LN I c) → bb ≤ GBc I k Δ₁ w r m κ π ρ γ b Wl c (T ++ [v]) := by
        intro v _ _ hv
        have hcl' : cleanP I k Δ₁ w c (T ++ [v]) := ⟨hcl.1, fun u hu => by
          rcases List.mem_append.mp hu with hu | hu
          · exact hcl.2 u hu
          · rw [List.mem_singleton.mp hu]; exact hv⟩
        simp only [GBc, if_neg hb, bb, qv, if_pos hcl', List.length_append, List.length_singleton, Q1]
        apply le_of_eq; push_cast; ring
      have hsel := sel_avg_ge2' fl (fun v => wN I w v ∈ LN I c) I.n I.n
        (fun v => GBc I k Δ₁ w r m κ π ρ γ b Wl c (T ++ [v])) a bb hab hc1 hNB hF hG (k * Δ₁)
        (le_trans (Finset.card_le_card (fun v hv => by
          simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1.2, hv.2.2⟩)) (bad_leaves I k Δ₁ w c hcl.1))
      refine le_trans ?_ hsel
      have hrat : 2 * ((k * Δ₁ : ℕ) : ℝ) / N ≤ 1 / (2 * r) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : ((4 * r * (k * Δ₁) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 4 * r * (k * Δ₁) ≤ N)
        push_cast at this ⊢; linarith
      have hQ1 : Q1 ≤ 1 := by
        have : (T.length + 1 : ℕ) ≤ r := hT
        have h2 : (0 : ℝ) ≤ ((r : ℝ) - (T.length + 1 : ℕ)) / (2 * r) := by
          apply div_nonneg _ (by positivity); have : ((T.length + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast this
          linarith
        simp only [Q1]; linarith
      have hba : bb - a = κ * π * Q1 := by simp only [a, bb]; ring
      have hq : qv I k Δ₁ w r c T = Q1 - 1 / (2 * r) := by
        simp only [qv, if_pos hcl, Q1]; push_cast; field_simp; ring
      have hlhs : GBc I k Δ₁ w r m κ π ρ γ b Wl c T = bb - κ * π * (1 / (2 * r)) := by
        simp only [GBc, if_neg hb, hq, bb]; ring
      rw [hlhs, hba]
      have h0 : 0 ≤ 2 * ((k * Δ₁ : ℕ) : ℝ) / N := by positivity
      have : κ * π * Q1 * (2 * ((k * Δ₁ : ℕ) : ℝ) / N) ≤ κ * π * (1 / (2 * r)) := by
        calc κ * π * Q1 * (2 * ((k * Δ₁ : ℕ) : ℝ) / N) ≤ κ * π * 1 * (1 / (2 * r)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hQ1 hκπ) hrat h0 (by positivity)
          _ = κ * π * (1 / (2 * r)) := by ring
      linarith
    · have hsel := sel_avg_ge fl I.n I.n (fun v => GBc I k Δ₁ w r m κ π ρ γ b Wl c (T ++ [v])) a hc1 hNB hF
      refine le_trans ?_ hsel
      have hlhs : GBc I k Δ₁ w r m κ π ρ γ b Wl c T = a := by
        simp only [GBc, if_neg hb, qv, if_neg hcl, a]
      rw [hlhs]
      have : 0 ≤ (∑ v ∈ (Finset.range I.n).filter fl,
          (GBc I k Δ₁ w r m κ π ρ γ b Wl c (T ++ [v]) - a)) / (2 * N) := by
        apply div_nonneg _ (by positivity)
        apply Finset.sum_nonneg; intro v hv
        have := hF v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2
        linarith
      linarith
  ·
    intro b Wl hV hlow c hcn hce T hT hTn hTa
    by_cases hb : b = 1
    · subst hb; simp [GBc, PhiB]
    have hl0 := hV.2.2.2
    have happ := sC_append I k Δ₁ w r Wl T c hl0 hT
    have hlen : ((Wl ++ [c]) ++ T).length / (r + 1) = Wl.length / (r + 1) + 1 := by
      obtain ⟨i, hi⟩ : ∃ i, Wl.length = i * (r + 1) := ⟨Wl.length / (r + 1), by
        have := Nat.div_add_mod Wl.length (r + 1); rw [hl0] at this; linarith⟩
      simp only [List.length_append, List.length_singleton, hT, hi]
      rw [show i * (r + 1) + 1 + r = (i + 1) * (r + 1) by ring]; simp
    simp only [PhiB, GBc, if_neg hb, if_pos rfl, happ, hlen, qv, hT, sub_self, zero_div, sub_zero]
    split_ifs <;> push_cast <;> ring_nf <;> exact le_rfl

end

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

def dig (y c : ℕ) : ℕ := y / 4 ^ c % 4

theorem sum_range_four_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.range (4 * N), f y = ∑ y' ∈ Finset.range N, ∑ d ∈ Finset.range 4, f (4 * y' + d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 4 * (N + 1) = 4 * N + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ N]

theorem dig_zero (y' d : ℕ) (hd : d < 4) : dig (4 * y' + d) 0 = d := by
  simp only [dig, pow_zero, Nat.div_one]; omega

theorem dig_succ (y' d c : ℕ) (hd : d < 4) : dig (4 * y' + d) (c + 1) = dig y' c := by
  simp only [dig, pow_succ]
  rw [mul_comm (4 ^ c) 4, ← Nat.div_div_eq_div_mul]
  congr 2; omega

theorem sum_prod_dig (D : ℕ) : ∀ (g : ℕ → ℕ → ℝ),
    ∑ y ∈ Finset.range (4 ^ D), ∏ c ∈ Finset.range D, g c (dig y c) =
      ∏ c ∈ Finset.range D, ∑ d ∈ Finset.range 4, g c d := by
  induction D with
  | zero => intro g; simp
  | succ D ih =>
    intro g
    rw [pow_succ, mul_comm, sum_range_four_mul, Finset.prod_range_succ' _ D]
    have h1 : ∀ y' ∈ Finset.range (4 ^ D), ∑ d ∈ Finset.range 4,
        ∏ c ∈ Finset.range (D + 1), g c (dig (4 * y' + d) c) =
        (∏ c ∈ Finset.range D, g (c + 1) (dig y' c)) * ∑ d ∈ Finset.range 4, g 0 d := by
      intro y' _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := Finset.mem_range.mp hd
      rw [Finset.prod_range_succ', dig_zero y' d hd']
      congr 1
      apply Finset.prod_congr rfl
      intro c _; rw [dig_succ y' d c hd']
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ih (fun c => g (c + 1))]

theorem event_avg (D : ℕ) (Lc Tc : Finset ℕ) (hL : Lc ⊆ Finset.range D) (hT : Tc ⊆ Finset.range D)
    (hdis : Disjoint Lc Tc) :
    (∑ y ∈ Finset.range (4 ^ D),
      (if (∀ c ∈ Lc, dig y c = 3) ∧ (∀ c ∈ Tc, dig y c ≠ 3) then (1 : ℝ) else 0)) / 4 ^ D =
      (1 / 4 : ℝ) ^ Lc.card * (3 / 4 : ℝ) ^ Tc.card := by
  let g : ℕ → ℕ → ℝ := fun c d => if c ∈ Lc then (if d = 3 then 1 else 0)
    else if c ∈ Tc then (if d = 3 then 0 else 1) else 1
  have hpt : ∀ y ∈ Finset.range (4 ^ D),
      (if (∀ c ∈ Lc, dig y c = 3) ∧ (∀ c ∈ Tc, dig y c ≠ 3) then (1 : ℝ) else 0) =
        ∏ c ∈ Finset.range D, g c (dig y c) := by
    intro y _
    split_ifs with hev
    · symm; apply Finset.prod_eq_one
      intro c _
      simp only [g]
      split_ifs with h1 h2 h3 h4 <;> first | rfl | exact absurd (hev.1 c h1) h2 | exact absurd h4 (hev.2 c h3)
    · symm
      rw [not_and_or] at hev
      rcases hev with hev | hev
      · push_neg at hev
        obtain ⟨c, hc, hd⟩ := hev
        apply Finset.prod_eq_zero (hL hc)
        simp only [g, if_pos hc, if_neg hd]
      · push_neg at hev
        obtain ⟨c, hc, hd⟩ := hev
        apply Finset.prod_eq_zero (hT hc)
        have : c ∉ Lc := fun h => Finset.disjoint_left.mp hdis h hc
        simp only [g, if_neg this, if_pos hc, if_pos hd]
  rw [Finset.sum_congr rfl hpt, sum_prod_dig D g]
  have hs : ∀ c ∈ Finset.range D, ∑ d ∈ Finset.range 4, g c d =
      4 * (if c ∈ Lc then (1 / 4 : ℝ) else if c ∈ Tc then 3 / 4 else 1) := by
    intro c _
    by_cases h1 : c ∈ Lc <;> by_cases h2 : c ∈ Tc <;>
      simp [g, h1, h2, Finset.sum_range_succ] <;> norm_num
  rw [Finset.prod_congr rfl hs, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.prod_const_one, mul_one]
  have e1 : (Finset.range D).filter (· ∈ Lc) = Lc := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp (hL h), h⟩⟩
  have e2 : ((Finset.range D).filter (fun c => ¬ c ∈ Lc)).filter (· ∈ Tc) = Tc := by
    ext c; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_range.mp (hT h), fun h' => Finset.disjoint_left.mp hdis h' h⟩, h⟩⟩
  rw [e1, e2]
  have : (4 : ℝ) ^ D ≠ 0 := by positivity
  field_simp

theorem succ_avg (D m k r : ℕ) (Lc Tc : ℕ → Finset ℕ) (hL : ∀ i, Lc i ⊆ Finset.range D)
    (hT : ∀ i, Tc i ⊆ Finset.range D) (hLk : ∀ i, (Lc i).card ≤ k) (hTr : ∀ i, (Tc i).card ≤ r) :
    (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * ((Finset.range m).filter (fun i => Disjoint (Lc i) (Tc i))).card ≤
      (∑ y ∈ Finset.range (4 ^ D), (((Finset.range m).filter
        (fun i => (∀ c ∈ Lc i, dig y c = 3) ∧ (∀ c ∈ Tc i, dig y c ≠ 3))).card : ℝ)) / 4 ^ D := by
  have hswap : ∑ y ∈ Finset.range (4 ^ D), (((Finset.range m).filter
        (fun i => (∀ c ∈ Lc i, dig y c = 3) ∧ (∀ c ∈ Tc i, dig y c ≠ 3))).card : ℝ) =
      ∑ i ∈ Finset.range m, ∑ y ∈ Finset.range (4 ^ D),
        (if (∀ c ∈ Lc i, dig y c = 3) ∧ (∀ c ∈ Tc i, dig y c ≠ 3) then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.card_filter]; push_cast; rfl
  rw [hswap, Finset.sum_div]
  have hpt : ∀ i ∈ Finset.range m, (if Disjoint (Lc i) (Tc i) then (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r else 0) ≤
      (∑ y ∈ Finset.range (4 ^ D),
        (if (∀ c ∈ Lc i, dig y c = 3) ∧ (∀ c ∈ Tc i, dig y c ≠ 3) then (1 : ℝ) else 0)) / 4 ^ D := by
    intro i _
    split_ifs with hd
    · rw [event_avg D (Lc i) (Tc i) (hL i) (hT i) hd]
      apply mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hLk i))
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hTr i)) (by positivity) (by positivity)
    · apply div_nonneg _ (by positivity)
      apply Finset.sum_nonneg; intro y _; split_ifs <;> norm_num
  refine le_trans ?_ (Finset.sum_le_sum hpt)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

end KColoringFaster.ListBootstrap.BS
end


