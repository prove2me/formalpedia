-- Prove2me | Definitions.hex_70.hex_90.Def_PropTSP_P4b
-- name    : PropTSP_P4b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:37:51.745073+00:00
-- url     : https://prove2.me/theorems/70901c8c-cb8c-4769-923e-1aaf9782550d
-- title:
--   Proportional TSP: enumeration phase, part 2
-- statement:
--   Second part of the verified HL implementation of the enumeration phase (phase 4) for Theorem 1.1 of Fang–Guo–Lu–Yao. It covers the mask loop over root sets, the first-positive-index, new-vertex and root computations, the per-load processing via the backtracking macro, and the outer odometer loop. Together these show that the marked family equals the generated family, within $\mathrm{pf}(n)\,(3^m+N_{m,k})$ steps.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_c3.hex_8b.Def_PropTSP_P4a
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
theorem findP_spec {ctx : Ctx} (σ₀ : HState) (d : Load m)
    (h18 : ∀ l : Fin m, σ₀.arr 18 l = d l) (h481 : σ₀.nat 481 = 1) (h483 : σ₀.nat 483 = 0)
    (h2 : σ₀.nat 2 = m) (hex : ∃ l, 0 < d l) (hmM : m ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) findP (fun σ => σ.nat 455 = firstPositive d ∧
      FrL [455, 473, 458, 476] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 7 * m + 4 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  have hM1 : 1 ≤ ctx.M := le_trans (Nat.one_le_iff_ne_zero.2 (NeZero.ne m)) hmM
  obtain ⟨hfp1, hfp2⟩ := firstPositive_spec d hex
  set fp := firstPositive d
  set σ1 := ((σ.setN 455 0).tick.setN 473 0).tick with hσ1
  have hloop : HT ctx (fun τ => τ = σ1) (forUp 458 2 fpBody) (fun τ => τ.nat 455 = fp ∧
      FrL [455, 473, 458, 476] σ τ ∧ τ.clk ≤ σ.clk + 7 * m + 4 ∧ τ.out = σ.out) := by
    refine ht_forUp m (fun j τ => ((τ.nat 473 = 0 ∧ ∀ l : Fin m, (l : ℕ) < j → d l = 0) ∨
        (τ.nat 473 = 1 ∧ τ.nat 455 = fp ∧ (fp : ℕ) < j)) ∧
        FrL [455, 473, 458, 476] σ τ ∧ τ.clk ≤ σ.clk + 3 + 7 * j ∧ τ.out = σ.out)
      (by norm_num) (by norm_num) (by norm_num) hmM ?_ ?_ ?_
    · rintro τ rfl
      refine ⟨by simp [σ1, h2], Or.inl ⟨by simp [σ1], fun l hl => absurd hl (Nat.not_lt_zero _)⟩,
        ?_, by simp [σ1], by simp [σ1]⟩
      intro a ha; simp at ha; simp [σ1, ha.1, ha.2.1, ha.2.2.1]
    · intro j hj σ' ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
      subst hσ
      have e18 : τ.arr 18 j = d ⟨j, hj⟩ := by
        rw [arr_def, q2.get (by simp), ← arr_def]; exact h18 ⟨j, hj⟩
      have e481 : τ.nat 481 = 1 := by rw [q2.get (by simp)]; exact h481
      have e483 : τ.nat 483 = 0 := by rw [q2.get (by simp)]; exact h483
      rcases q1 with ⟨r0, rall⟩ | ⟨r1, r455, rlt⟩
      · have c0 : (nle 473 483).eval τ.tick := by simp [Cond.eval, r0, e483]
        set σa := (τ.tick.tick.setN 476 (τ.tick.tick.arr 18 (τ.tick.tick.nat 458))).tick with hσa
        have ea : σa.nat 476 = d ⟨j, hj⟩ := by simp [σa, hτi]; simpa using e18
        by_cases hdj : 1 ≤ d ⟨j, hj⟩
        · have c1 : (nle 481 476).eval σa := by
            simp only [Cond.eval]; rw [ea]; simp [σa, e481]; exact hdj
          have hfj : (fp : ℕ) = j := by
            rcases lt_trichotomy (fp : ℕ) j with h | h | h
            · have := rall fp h; omega
            · exact h
            · have := hfp2 ⟨j, hj⟩ (by show j < (fp : ℕ); exact h); omega
          refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c0 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.seq _ _ _ _ _
              (.ncopy _ 455 458 (by norm_num) (by norm_num))
              (.nconst _ 473 1 (by norm_num) hM1)))), ?_, ?_, ?_⟩
          · simp [σa, hτi]
          · simp [σa, hτe]
          · refine ⟨Or.inr ⟨by simp, by simp [σa, hτi, hfj], by omega⟩, ?_, ?_, ?_⟩
            · intro a ha; simp at ha; simp [σa, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
              exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
            · simp [σa]; omega
            · simp [σa, q4]
        · have c1 : ¬ (nle 481 476).eval σa := by
            simp only [Cond.eval]; rw [ea]; simp [σa, e481]; omega
          refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c0 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c1 (.skip _))), ?_, ?_, ?_⟩
          · simp [σa, hτi]
          · simp [σa, hτe]
          · refine ⟨Or.inl ⟨by simp [σa, r0], fun l hl => ?_⟩, ?_, ?_, ?_⟩
            · by_cases hlj : (l : ℕ) = j
              · have : l = ⟨j, hj⟩ := Fin.ext hlj
                subst this; omega
              · exact rall l (by omega)
            · intro a ha; simp at ha; simp [σa, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
              exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
            · simp [σa]; omega
            · simp [σa, q4]
      · have c0 : ¬ (nle 473 483).eval τ.tick := by simp [Cond.eval, r1, e483]
        refine ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c0 (.skip _), by simp [hτi],
          by simp [hτe], Or.inr ⟨by simp [r1], by simp [r455], by omega⟩, ?_, ?_, by simp [q4]⟩
        · intro a ha; simp at ha; simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
        · simp; omega
    · rintro τ ⟨q1, q2, q3, q4⟩ _ _
      rcases q1 with ⟨-, rall⟩ | ⟨-, r455, -⟩
      · obtain ⟨l, hl⟩ := hex; have := rall l l.isLt; omega
      · exact ⟨by simpa using r455, q2, by simp; omega, by simpa using q4⟩
  obtain ⟨σ2, e2, b1, b2, b3, b4⟩ := hloop σ1 rfl
  exact ⟨σ2, .seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) e2), b1, b2, b3, b4⟩
theorem copyA_spec {ctx : Ctx} (σ₀ : HState) (h1 : σ₀.nat 1 = k) (hkM : k ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) copyA (fun σ => (∀ r : Fin k, σ.arr 19 r = σ₀.arr 15 r) ∧
      FrA [457, 459] [19] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 4 * k + 2 ∧ σ.out = σ₀.out) := by
  refine ht_forUp k (fun j τ => (∀ r : Fin k, (r : ℕ) < j → τ.arr 19 r = σ₀.arr 15 r) ∧
      FrA [457, 459] [19] σ₀ τ ∧ τ.clk ≤ σ₀.clk + 1 + 4 * j ∧ τ.out = σ₀.out)
    (by norm_num) (by norm_num) (by norm_num) hkM ?_ ?_ ?_
  · rintro τ rfl
    refine ⟨h1, fun r hr => absurd hr (Nat.not_lt_zero _), ?_, by simp, by simp⟩
    intro a ha _; simp at ha; simp [ha.1]
  · intro j hj σ' ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
    subst hσ
    have e15 : τ.arr 15 j = σ₀.arr 15 j :=
      q2.arr (by decide) (by norm_num) (by decide) j
    refine ⟨_, .seq _ _ _ _ _ (.nget _ 459 15 457 (by norm_num) (by norm_num) (by norm_num))
      (.nset _ 19 457 459 (by norm_num) (by norm_num) (by norm_num)), ?_, ?_, ?_⟩
    · simp [hτi]
    · simp [hτe]
    · refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
      · have n457 : ((457 : ℕ) = 459) = False := by decide
        simp only [arr_def, tick_nat, setN_nat, if_true, n457, if_false, hτi]
        simp only [arrAddr_eq_small (show 459 < 1024 by norm_num),
          arrAddr_eq_small (show 457 < 1024 by norm_num), if_false]
        simp only [arr_def] at e15
        by_cases hrj : (r : ℕ) = j
        · rw [if_pos (by rw [hrj])]; rw [hrj]; exact e15
        · rw [if_neg (by rw [arrAddr_eq_arrAddr (by norm_num) (by norm_num)]; omega)]
          have := q1 r (by omega); simpa using this
      · intro a ha hb
        simp only [tick_nat, setN_nat]
        rw [if_neg (fun h => ha (by simp [h])), if_neg (fun h => hb 19 (by simp) _ h),
          if_neg (fun h => ha (by simp [h]))]
        exact q2 a ha hb
      · simp; omega
      · simp [q4]
  · rintro τ ⟨q1, q2, q3, q4⟩ _ _
    exact ⟨fun r => q1 r r.isLt, q2, by simp; omega, q4⟩
theorem eqt_exec {ctx : Ctx} {a b : ℕ} (ha : a < 1000) (hb : b < 1000) {s₁ s₂ : Stmt}
    {σ : HState} {R : HState → Prop}
    (h₁ : σ.nat a = σ.nat b → ∃ σ', Exec ctx s₁ σ.tick.tick σ' ∧ R σ')
    (h₂ : σ.nat a ≠ σ.nat b → ∀ τ, τ.nat = σ.nat → τ.out = σ.out → τ.clk ≤ σ.clk + 2 →
      ∃ σ', Exec ctx s₂ τ σ' ∧ R σ') :
    ∃ σ', Exec ctx (ite (nle a b) (ite (nle b a) s₁ s₂) s₂) σ σ' ∧ R σ' := by
  by_cases c1 : σ.nat a ≤ σ.nat b
  · by_cases c2 : σ.nat b ≤ σ.nat a
    · obtain ⟨σ', e, r⟩ := h₁ (by omega)
      exact ⟨σ', .iteT _ _ _ _ _ ⟨ha, hb⟩ c1 (.iteT _ _ _ _ _ ⟨hb, ha⟩ c2 e), r⟩
    · obtain ⟨σ', e, r⟩ := h₂ (by omega) σ.tick.tick rfl rfl (by simp)
      exact ⟨σ', .iteT _ _ _ _ _ ⟨ha, hb⟩ c1 (.iteF _ _ _ _ _ ⟨hb, ha⟩ c2 e), r⟩
  · obtain ⟨σ', e, r⟩ := h₂ (by omega) σ.tick rfl rfl (by simp)
    exact ⟨σ', .iteF _ _ _ _ _ ⟨ha, hb⟩ c1 e, r⟩
theorem findR_spec {ctx : Ctx} (σ₀ : HState) (A B : Assignment m k) (j : Fin m)
    (h456 : σ₀.nat 456 = j) (h15 : ∀ r : Fin k, σ₀.arr 15 r = B r)
    (h19 : ∀ r : Fin k, σ₀.arr 19 r = A r) (h1 : σ₀.nat 1 = k) (h483 : σ₀.nat 483 = 0)
    (hkM : k ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) findR (fun σ => σ.nat 460 = newVertex A B j ∧
      FrL [460, 473, 457, 459, 476] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 11 * k + 4 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  have hM1 : 1 ≤ ctx.M := le_trans (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)) hkM
  set P : Fin k → Prop := fun r => B r = j ∧ A r ≠ j with hP
  set σ1 := ((σ.setN 460 0).tick.setN 473 0).tick with hσ1
  have hloop : HT ctx (fun τ => τ = σ1) (forUp 457 1 frBody) (fun τ => τ.nat 460 = newVertex A B j ∧
      FrL [460, 473, 457, 459, 476] σ τ ∧ τ.clk ≤ σ.clk + 11 * k + 4 ∧ τ.out = σ.out) := by
    refine ht_forUp k (fun t τ => ((τ.nat 473 = 0 ∧ τ.nat 460 = 0 ∧ ∀ r : Fin k, (r : ℕ) < t → ¬ P r) ∨
        (τ.nat 473 = 1 ∧ ∃ x : Fin k, P x ∧ τ.nat 460 = x ∧ ∀ y : Fin k, y < x → ¬ P y)) ∧
        FrL [460, 473, 457, 459, 476] σ τ ∧ τ.clk ≤ σ.clk + 3 + 11 * t ∧ τ.out = σ.out)
      (by norm_num) (by norm_num) (by norm_num) hkM ?_ ?_ ?_
    · rintro τ rfl
      refine ⟨by simp [σ1, h1], Or.inl ⟨by simp [σ1], by simp [σ1],
        fun l hl => absurd hl (Nat.not_lt_zero _)⟩, ?_, by simp [σ1], by simp [σ1]⟩
      intro a ha; simp at ha; simp [σ1, ha.1, ha.2.1, ha.2.2.1]
    · intro t ht σ' ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
      subst hσ
      set r : Fin k := ⟨t, ht⟩ with hr
      have e15 : τ.arr 15 t = B r := by rw [arr_def, q2.get (by simp), ← arr_def]; exact h15 r
      have e19 : τ.arr 19 t = A r := by rw [arr_def, q2.get (by simp), ← arr_def]; exact h19 r
      have e456 : τ.nat 456 = j := by rw [q2.get (by simp)]; exact h456
      have e483 : τ.nat 483 = 0 := by rw [q2.get (by simp)]; exact h483
      have hfr : ∀ τ' : HState, τ'.nat = τ.nat → (∀ a, a ∉ [460, 473, 457, 459, 476] → τ'.nat a = σ.nat a) := by
        intro τ' h a ha; rw [h]; exact q2 a ha
      rcases q1 with ⟨r0, r460, rall⟩ | ⟨r1, x, hPx, r460, rmin⟩
      · have c0 : (nle 473 483).eval τ.tick := by simp [Cond.eval, r0, e483]
        set σa := (τ.tick.tick.setN 459 (τ.tick.tick.arr 15 (τ.tick.tick.nat 457))).tick with hσa
        have ea459 : σa.nat 459 = B r := by simp [σa, hτi]; simpa using e15
        have ea456 : σa.nat 456 = j := by simp [σa, e456]
        have key : ∃ σb, Exec ctx (ite (nle 459 456) (ite (nle 456 459)
            (seq (nget 476 19 457) (ite (nle 476 456) (ite (nle 456 476) skip found) found)) skip)
            skip) σa σb ∧
            (σb.nat 457 = t ∧ σb.nat 1 = k ∧
            (((σb.nat 473 = 0 ∧ σb.nat 460 = 0 ∧ ¬ P r)) ∨ (σb.nat 473 = 1 ∧ σb.nat 460 = t ∧ P r)) ∧
            (∀ a, a ∉ [460, 473, 457, 459, 476] → σb.nat a = σ.nat a) ∧
            σb.clk ≤ σa.clk + 7 ∧ σb.out = σa.out) := by
          have fa : ∀ a, a ∉ [460, 473, 457, 459, 476] → σa.nat a = σ.nat a := by
            intro a ha; simp at ha; simp [σa, ha.2.2.2.1]; exact q2 a (by simp [ha.1, ha.2.1,
              ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
          have ea457 : σa.nat 457 = t := by simp [σa, hτi]
          have ea1 : σa.nat 1 = k := by simp [σa, hτe]
          have e460a : σa.nat 460 = 0 := by simp [σa, r460]
          have e473a : σa.nat 473 = 0 := by simp [σa, r0]
          apply eqt_exec (by norm_num) (by norm_num)
          · intro hBj
            rw [ea459, ea456] at hBj
            set σc := (σa.tick.tick.setN 476 (σa.tick.tick.arr 19 (σa.tick.tick.nat 457))).tick
              with hσc
            have ec476 : σc.nat 476 = A r := by simp [σc, ea457]; simpa [σa] using e19
            have ec456 : σc.nat 456 = j := by simp [σc, ea456]
            have fc : ∀ a, a ∉ [460, 473, 457, 459, 476] → σc.nat a = σ.nat a := by
              intro a ha; simp at ha; simp [σc, ha.2.2.2.2]; exact fa a (by simp [ha.1, ha.2.1,
                ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
            obtain ⟨σb, eb, rb⟩ : ∃ σb, Exec ctx (ite (nle 476 456) (ite (nle 456 476) skip found)
                found) σc σb ∧ (σb.nat 457 = t ∧ σb.nat 1 = k ∧
                (((σb.nat 473 = 0 ∧ σb.nat 460 = 0 ∧ ¬ P r)) ∨
                  (σb.nat 473 = 1 ∧ σb.nat 460 = t ∧ P r)) ∧
                (∀ a, a ∉ [460, 473, 457, 459, 476] → σb.nat a = σ.nat a) ∧
                σb.clk ≤ σa.clk + 7 ∧ σb.out = σa.out) := by
              apply eqt_exec (by norm_num) (by norm_num)
              · intro hAj
                rw [ec476, ec456] at hAj
                refine ⟨_, .skip _, by simp [σc, ea457], by simp [σc, ea1],
                  Or.inl ⟨by simp [σc, e473a], by simp [σc, e460a], fun h => h.2 (Fin.ext hAj)⟩,
                  fun a ha => by simpa using fc a ha, by simp [σc], by simp [σc]⟩
              · intro hAj τ' hn ho hc
                rw [ec476, ec456] at hAj
                refine ⟨_, .seq _ _ _ _ _ (.ncopy _ 460 457 (by norm_num) (by norm_num))
                  (.nconst _ 473 1 (by norm_num) hM1), ?_, ?_, Or.inr ⟨by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
                · simp [hn, σc, ea457]
                · simp [hn, σc, ea1]
                · simp [hn, σc, ea457]
                · exact ⟨Fin.ext hBj, fun h => hAj (by rw [h])⟩
                · intro a ha; simp at ha; simp [hn, ha.1, ha.2.1]; exact fc a (by simp [ha.1,
                    ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2])
                · simp [σc] at hc; simp; omega
                · simp [ho, σc]
            exact ⟨σb, .seq _ _ _ _ _ (.nget _ 476 19 457 (by norm_num) (by norm_num) (by norm_num))
              eb, rb⟩
          · intro hBj τ' hn ho hc
            rw [ea459, ea456] at hBj
            refine ⟨_, .skip _, by simp [hn, ea457], by simp [hn, ea1],
              Or.inl ⟨by simp [hn, e473a], by simp [hn, e460a], fun h => hBj (by rw [h.1])⟩,
              fun a ha => by rw [hn]; exact fa a ha, by omega, by simp [ho]⟩
        obtain ⟨σb, eb, b457, b1, bP, bfr, bclk, bout⟩ := key
        refine ⟨σb, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c0 (.seq _ _ _ _ _
          (.nget _ 459 15 457 (by norm_num) (by norm_num) (by norm_num)) eb), b457, b1, ?_, ?_,
          ?_, ?_⟩
        · rcases bP with ⟨b0, b460, bnP⟩ | ⟨b1', b460, bPr⟩
          · refine Or.inl ⟨by simp [b0], by simp [b460], fun y hy => ?_⟩
            by_cases hyt : (y : ℕ) = t
            · have : y = r := Fin.ext hyt
              subst this; exact bnP
            · exact rall y (by omega)
          · refine Or.inr ⟨by simp [b1'], r, bPr, by simp [b460, r], fun y hy => rall y hy⟩
        · intro a ha; simp only [tick_nat, setN_nat]; simp at ha
          rw [if_neg ha.2.2.1]; exact bfr a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1,
            ha.2.2.2.2])
        · simp; simp [σa] at bclk; omega
        · simp [bout, σa, q4]
      · have c0 : ¬ (nle 473 483).eval τ.tick := by simp [Cond.eval, r1, e483]
        refine ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c0 (.skip _), by simp [hτi],
          by simp [hτe], Or.inr ⟨by simp [r1], x, hPx, by simp [r460], rmin⟩, ?_, ?_, by simp [q4]⟩
        · intro a ha; simp at ha; simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
          exact q2 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2])
        · simp; omega
    · rintro τ ⟨q1, q2, q3, q4⟩ _ _
      refine ⟨?_, q2, by simp; omega, by simpa using q4⟩
      simp only [tick_nat]
      unfold newVertex
      symm
      apply find_finRange_val
      rcases q1 with ⟨-, r460, rall⟩ | ⟨-, x, hPx, r460, rmin⟩
      · exact Or.inr ⟨fun x hx => rall x x.isLt (by simpa using hx), r460⟩
      · exact Or.inl ⟨x, by simpa using hPx, r460.symm, fun y hy h => rmin y hy (by simpa using h)⟩
  obtain ⟨σ2, e2, b1, b2, b3, b4⟩ := hloop σ1 rfl
  exact ⟨σ2, .seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) e2), b1, b2, b3, b4⟩
theorem rootList_eq (d : Load m) :
    rootList d = (List.finRange m).filter (fun x => decide (¬ inJ d x)) := rfl
theorem idxOf_rootList (d : Load m) (l : Fin m) (hl : ¬ inJ d l) :
    (rootList d).idxOf l = (((List.finRange m).take l).filter (fun x => decide (¬ inJ d x))).length :=
  idxOf_filter_finRange (fun x => ¬ inJ d x) l hl
theorem roots_spec {ctx : Ctx} (σ₀ : HState) (d : Load m)
    (h455 : σ₀.nat 455 = firstPositive d) (h18 : ∀ l : Fin m, σ₀.arr 18 l = d l)
    (h481 : σ₀.nat 481 = 1) (h2 : σ₀.nat 2 = m) (hmM : m + 1 ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) roots (fun σ => σ.nat 465 = (rootList d).length ∧
      (∀ l, ¬ inJ d l → σ.arr 21 l = (rootList d).idxOf l) ∧
      FrA [465, 458, 476] [21] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 7 * m + 3 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  set cnt : ℕ → ℕ := fun t => (((List.finRange m).take t).filter (fun x => decide (¬ inJ d x))).length
    with hcnt
  have cnt_le : ∀ t, cnt t ≤ m := fun t => le_trans (List.length_filter_le _ _)
    (by simp)
  set σ1 := (σ.setN 465 0).tick with hσ1
  have hloop : HT ctx (fun τ => τ = σ1) (forUp 458 2
      (ite (nlt 455 458) (seq (nget 476 18 458) (ite (nle 476 481) skip rootStep)) rootStep))
      (fun τ => τ.nat 465 = (rootList d).length ∧
      (∀ l, ¬ inJ d l → τ.arr 21 l = (rootList d).idxOf l) ∧
      FrA [465, 458, 476] [21] σ τ ∧ τ.clk ≤ σ.clk + 7 * m + 3 ∧ τ.out = σ.out) := by
    refine ht_forUp m (fun t τ => τ.nat 465 = cnt t ∧
        (∀ l : Fin m, (l : ℕ) < t → ¬ inJ d l → τ.arr 21 l = (rootList d).idxOf l) ∧
        FrA [465, 458, 476] [21] σ τ ∧ τ.clk ≤ σ.clk + 2 + 7 * t ∧ τ.out = σ.out)
      (by norm_num) (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_
    · rintro τ rfl
      refine ⟨by simp [σ1, h2], by simp [σ1, cnt], fun l hl => absurd hl (Nat.not_lt_zero _),
        ?_, by simp [σ1], by simp [σ1]⟩
      intro a ha _; simp at ha; simp [σ1, ha.1, ha.2.1]
    · intro t ht σ' ⟨τ, ⟨q1, qa, q2, q3, q4⟩, hτi, hτe, hσ⟩
      subst hσ
      set l : Fin m := ⟨t, ht⟩ with hl
      have e18 : τ.arr 18 t = d l := by
        rw [q2.arr (by decide) (by norm_num) (by decide)]; exact h18 l
      have e455 : τ.nat 455 = firstPositive d := by rw [q2.get (by decide) (by norm_num)]; exact h455
      have e481 : τ.nat 481 = 1 := by rw [q2.get (by decide) (by norm_num)]; exact h481
      have hsucc : cnt (t + 1) = cnt t + (if inJ d l then 0 else 1) := by
        simp only [cnt]; rw [take_succ_finRange t ht, List.filter_append, List.length_append]
        by_cases h : inJ d l <;> simp [h, l]
      have hroot : ¬ inJ d l → ∀ τ' : HState, (∀ a, a ≠ 476 → τ'.nat a = τ.nat a) → τ'.out = τ.out →
          τ'.clk ≤ τ.clk + 4 → ∃ σ'', Exec ctx rootStep τ' σ'' ∧ (σ''.nat 458 = t ∧ σ''.nat 2 = m ∧
            (σ''.setN 458 (t + 1)).tick.nat 465 = cnt (t + 1) ∧
            (∀ l' : Fin m, (l' : ℕ) < t + 1 → ¬ inJ d l' →
              (σ''.setN 458 (t + 1)).tick.arr 21 l' = (rootList d).idxOf l') ∧
            FrA [465, 458, 476] [21] σ (σ''.setN 458 (t + 1)).tick ∧
            (σ''.setN 458 (t + 1)).tick.clk ≤ σ.clk + 2 + 7 * (t + 1) ∧
            (σ''.setN 458 (t + 1)).tick.out = σ.out) := by
        intro hJ τ' hn ho hc
        have t458 : τ'.nat 458 = t := (hn 458 (by norm_num)).trans hτi
        have t465 : τ'.nat 465 = cnt t := (hn 465 (by norm_num)).trans q1
        have t2 : τ'.nat 2 = m := (hn 2 (by norm_num)).trans hτe
        have t21 : ∀ i, τ'.nat (arrAddr 21 i) = τ.nat (arrAddr 21 i) := fun i => hn _ (by simp)
        have hb : (τ'.setN (arrAddr 21 (τ'.nat 458)) (τ'.nat 465)).tick.nat 465 + 1 ≤ ctx.M := by
          simp [t465]; have := cnt_le t; omega
        refine ⟨_, .seq _ _ _ _ _ (.nset _ 21 458 465 (by norm_num) (by norm_num) (by norm_num))
          (.naddi _ 465 465 1 (by norm_num) (by norm_num) hb), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [t458]
        · simp [t2]
        · simp [t465, hsucc, hJ]
        · intro l' hl' hJ'
          simp only [arr_def, tick_nat, setN_nat, t458, t465, t21]
          simp only [arrAddr_eq_small (show 458 < 1024 by norm_num),
            arrAddr_eq_small (show 465 < 1024 by norm_num), if_false]
          by_cases hlt : (l' : ℕ) = t
          · rw [if_pos (by rw [hlt])]
            have : l' = l := Fin.ext hlt
            subst this
            rw [idxOf_rootList d l hJ]
          · rw [if_neg (by rw [arrAddr_eq_arrAddr (by norm_num) (by norm_num)]; omega)]
            have h := qa l' (by omega) hJ'
            simpa using h
        · intro a ha hb'
          simp only [tick_nat, setN_nat]
          rw [if_neg (fun h => ha (by simp [h])), if_neg (fun h => ha (by simp [h])),
            if_neg (fun h => hb' 21 (by simp) _ h)]
          rw [hn a (fun h => ha (by simp [h]))]
          exact q2 a ha hb'
        · simp; omega
        · simp [ho, q4]
      by_cases c1 : firstPositive d < l
      · have e1 : (nlt 455 458).eval τ.tick := by
          simp only [Cond.eval, tick_nat, e455, hτi]; exact c1
        set σa := (τ.tick.tick.setN 476 (τ.tick.tick.arr 18 (τ.tick.tick.nat 458))).tick with hσa
        have ea : σa.nat 476 = d l := by simp [σa, hτi]; simpa using e18
        by_cases c2 : d l ≤ 1
        · have hJ : inJ d l := ⟨c1, c2⟩
          have c2' : (nle 476 481).eval σa := by
            simp only [Cond.eval]; rw [ea]; simp [σa, e481]; exact c2
          refine ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c2' (.skip _))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [σa, hτi]
          · simp [σa, hτe]
          · simp [σa, q1, hsucc, hJ]
          · intro l' hl' hJ'
            have hne : (l' : ℕ) ≠ t := fun h => hJ' (by have : l' = l := Fin.ext h; rw [this]; exact hJ)
            have h := qa l' (by omega) hJ'
            simp only [arr_def] at h ⊢
            simp [σa, h]
          · intro a ha hb'
            simp only [σa, tick_nat, setN_nat]
            rw [if_neg (fun h => ha (by simp [h])), if_neg (fun h => ha (by simp [h]))]
            exact q2 a ha hb'
          · simp [σa]; omega
          · simp [σa, q4]
        · have hJ : ¬ inJ d l := fun h => c2 h.2
          have c2' : ¬ (nle 476 481).eval σa := by
            simp only [Cond.eval]; rw [ea]; simp [σa, e481]; omega
          obtain ⟨σ'', e'', r⟩ := hroot hJ σa.tick (by
              intro a ha; simp [σa, ha]) (by simp [σa]) (by simp [σa])
          exact ⟨σ'', .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ c2' e'')), r⟩
      · have hJ : ¬ inJ d l := fun h => c1 h.1
        have e1 : ¬ (nlt 455 458).eval τ.tick := by
          simp only [Cond.eval, tick_nat, e455, hτi]; exact c1
        obtain ⟨σ'', e'', r⟩ := hroot hJ τ.tick.tick (fun a _ => rfl) rfl (by simp)
        exact ⟨σ'', .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ e1 e'', r⟩
    · rintro τ ⟨q1, q2, q2', q3, q4⟩ _ _
      refine ⟨?_, fun l hJ => q2 l l.isLt hJ, q2', by simp; omega, q4⟩
      simp only [tick_nat, q1, cnt, rootList_eq]
      rw [List.take_of_length_le (by simp)]
  obtain ⟨σ2, e2, b⟩ := hloop σ1 rfl
  exact ⟨σ2, .seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) e2, b⟩
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
theorem Frame.W4_transG {σ₀ σ₁ σ₂ : HState} {ls As : List ℕ} (h₁ : Frame W4 σ₀ σ₁)
    (h₂ : FrA ls As σ₁ σ₂) (hls : ∀ a ∈ ls, W4 a)
    (hAs : ∀ A ∈ As, 15 ≤ A ∧ A < 30) : Frame W4 σ₀ σ₂ := by
  intro a ha
  rw [← h₁ a ha]
  apply h₂ a
  · intro hm; exact ha (hls a hm)
  · intro A hA i he
    apply ha; subst he
    exact Or.inr ⟨A, by have := hAs A hA; simp; omega, i, rfl⟩
theorem W4_of_range {a : ℕ} (h : 400 ≤ a ∧ a < 600) : W4 a := Or.inl h
theorem callBT_spec (bt : Stmt) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σI : HState) (hP3 : Post3 (ctxOf G w) bt G w ρ σI)
    (σ₀ : HState) (v : ℕ) (hv : v < 1000) (d : Load m) (hd : FeasBal k d)
    (hW : Frame W4 σI σ₀) (hval : σ₀.nat v = loadCode d) :
    HT (ctxOf G w) (fun σ => σ = σ₀) (callBT v bt) (fun σ =>
      (∀ r : Fin k, σ.arr 15 r = Canon G w ρ d r) ∧ FrA (List.range' 400 50) [15] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 1 + btCost n ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  set σ1 := (σ.setN 400 (σ.nat v)).tick with hσ1
  have htab : ∀ a, TabCell a → σ1.nat a = σI.nat a := by
    intro a ha
    have h400 : a ≠ 400 := by
      intro h; subst h; exact tab_not_W4 ha (Or.inl ⟨le_rfl, by norm_num⟩)
    simp [σ1, h400]; exact hW a (tab_not_W4 ha)
  obtain ⟨σ2, e2, r1, r2, r3, r4⟩ := hP3 d hd σ1 htab (by simp [σ1, hval])
  refine ⟨σ2, .seq _ _ _ _ _ (.ncopy _ 400 v (by norm_num) hv) e2, r1, ?_, ?_, ?_⟩
  · intro a ha hb
    rw [frA_of_bt r2 a ha hb]
    have : a ≠ 400 := fun h => ha (by simp [h])
    simp [σ1, this]
  · simp [σ1] at r4; omega
  · rw [r3]; simp [σ1]
theorem four_le_Mb {n e : ℕ} (he : e ≤ n + 1) : 4 ^ e ≤ Mb n := pow_le_Mb (by norm_num) (by omega)
theorem feas_pos {d : Load m} (hd : FeasBal k d) : ∃ l, 0 < d l := by
  by_contra hc; push Not at hc
  have : ∑ l, d l = 0 := Finset.sum_eq_zero (fun l _ => by have := hc l; omega)
  have hk : k ≠ 0 := NeZero.ne k
  rw [hd.1] at this; exact hk this
theorem jbody_spec (bt : Stmt) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σI : HState) (hP3 : Post3 (ctxOf G w) bt G w ρ σI)
    (hmn : m ≤ n) (hkn : k ≤ n)
    (σ₀ : HState) (d : Load m) (hd : FeasBal k d) (j : Fin m) (hj : inJ d j)
    (hW : Frame W4 σI σ₀) (h455 : σ₀.nat 455 = firstPositive d) (h456 : σ₀.nat 456 = j)
    (h453 : σ₀.nat 453 = loadCode d) (h19 : ∀ r : Fin k, σ₀.arr 19 r = Canon G w ρ d r)
    (h1 : σ₀.nat 1 = k) (h483 : σ₀.nat 483 = 0) :
    HT (ctxOf G w) (fun σ => σ = σ₀) (jbody bt) (fun σ =>
      σ.arr 20 j = par (Canon G w ρ) d j ∧
      FrA (List.range' 400 50 ++ [459, 461, 462, 460, 473, 457, 476, arrAddr 20 j]) [15] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + btCost n + 19 * n + 15 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  set ctx := ctxOf G w
  have hMM : ctx.M = Mb n := rfl
  obtain ⟨hp, hpmin⟩ := firstPositive_spec d (feas_pos hd)
  set p := firstPositive d with hpdef
  have hjp : j ≠ p := (ne_of_lt hj.1).symm
  have hpm : (p : ℕ) < m := p.isLt
  have hjm : (j : ℕ) < m := j.isLt
  obtain ⟨σa, ea, a1, a2, a3, a4⟩ := pow4_spec (ctx := ctx) (x := 461) (e := 455) (t := 462)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ
    (by rw [h455, hMM]; exact four_le_Mb (by omega)) σ rfl
  rw [h455] at a1 a3
  have ha453 : σa.nat 453 = loadCode d := by rw [a2.get (by simp)]; exact h453
  set σb := (σa.setN 459 (σa.nat 453 - σa.nat 461)).tick with hσb
  have hb459 : σb.nat 459 = loadCode d - 4 ^ (p : ℕ) := by simp [σb, ha453, a1]
  have hb456 : σb.nat 456 = j := by simp [σb]; rw [a2.get (by simp)]; exact h456
  obtain ⟨σc, ec, c1, c2, c3, c4⟩ := pow4_spec (ctx := ctx) (x := 461) (e := 456) (t := 462)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σb
    (by rw [hb456, hMM]; exact four_le_Mb (by omega)) σb rfl
  rw [hb456] at c1 c3
  have hc459 : σc.nat 459 = loadCode d - 4 ^ (p : ℕ) := by rw [c2.get (by simp)]; exact hb459
  have hcode := loadCode_dj d j hp hjp
  rw [← hpdef] at hcode
  have hsingle := loadCode_single_le d p hp
  have hdjF := dj_feasBal d hd (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)) j hj
  have hdjlt := loadCode_lt (dj d j) (fun l => by have := hdjF.2 l; omega)
  have hval : σc.nat 459 + σc.nat 461 = loadCode (dj d j) := by rw [hc459, c1]; omega
  have hbd : σc.nat 459 + σc.nat 461 ≤ ctx.M := by
    rw [hval, hMM]; exact le_trans (le_of_lt hdjlt) (four_le_Mb (by omega))
  set σd := (σc.setN 459 (σc.nat 459 + σc.nat 461)).tick with hσd
  have fd : FrA [461, 462, 459] [] σ σd := by
    intro a ha _
    simp at ha
    simp [σd, ha.2.2]
    rw [c2 a (by simp [ha.1, ha.2.1]), hσb]; simp [ha.2.2]
    exact a2 a (by simp [ha.1, ha.2.1])
  have hWd : Frame W4 σI σd := Frame.W4_transG hW fd
    (by intro a h; simp at h; rcases h with rfl | rfl | rfl <;> exact W4_of_range (by norm_num))
    (by decide)
  obtain ⟨σe, ee, e1, e2, e3, e4⟩ := callBT_spec bt G w ρ σI hP3 σd 459 (by norm_num) (dj d j)
    hdjF hWd (by simp [σd, hval]) σd rfl
  have fe := fd.mono (ls' := [461, 462, 459] ++ List.range' 400 50) (As' := [15])
    (by decide) (by decide) |>.trans (e2.mono (by intro a h; simp at h ⊢; omega) (by decide))
  have he456 : σe.nat 456 = j := by
    rw [fe.get (by simp) (by norm_num)]; exact h456
  have he19 : ∀ r : Fin k, σe.arr 19 r = Canon G w ρ d r := by
    intro r; rw [fe.arr (by intro a h; simp at h; omega) (by norm_num) (by decide)]; exact h19 r
  have he1 : σe.nat 1 = k := by rw [fe.get (by simp) (by norm_num)]; exact h1
  have he483 : σe.nat 483 = 0 := by rw [fe.get (by simp) (by norm_num)]; exact h483
  have hkM : k ≤ ctx.M := by rw [hMM]; exact le_Mb (by omega)
  obtain ⟨σf, ef, f1, f2, f3, f4⟩ := findR_spec (ctx := ctx) σe (Canon G w ρ d)
    (Canon G w ρ (dj d j)) j he456 e1 he19 he1 he483 hkM σe rfl
  have hf19 : σf.arr 19 (σf.nat 460) = par (Canon G w ρ) d j := by
    rw [f1, arr_def, f2.get (by simp), ← arr_def, he19]; rfl
  have hf456 : σf.nat 456 = j := by rw [f2.get (by simp)]; exact he456
  refine ⟨_, .seq _ _ _ _ _ ea (.seq _ _ _ _ _ (.nsub _ 459 453 461 (by norm_num) (by norm_num)
    (by norm_num)) (.seq _ _ _ _ _ ec (.seq _ _ _ _ _ (.nadd _ 459 459 461 (by norm_num)
    (by norm_num) (by norm_num) hbd) (.seq _ _ _ _ _ ee (.seq _ _ _ _ _ ef (.seq _ _ _ _ _
    (.nget _ 459 19 460 (by norm_num) (by norm_num) (by norm_num))
    (.nset _ 20 456 459 (by norm_num) (by norm_num) (by norm_num)))))))), ?_, ?_, ?_, ?_⟩
  · simp only [arr_def, tick_nat, setN_nat]
    simp [hf456]; simpa using hf19
  · intro a ha hb
    have ha' : a ≠ arrAddr 20 j := fun h => ha (by simp [h])
    simp only [tick_nat, setN_nat]
    rw [if_neg (by simp [hf456]; exact ha'), if_neg (fun h => ha (by simp [h]))]
    rw [f2 a (by intro h; apply ha; simp at h ⊢; omega)]
    exact fe a (by intro h; apply ha; simp at h ⊢; omega) hb
  · simp
    have h1' := a3; have h2' := c3; have h3' := e3; have h4' := f3
    simp [σd, σb] at h2' h3'
    omega
  · simp [f4, e4, σd, c4, σb, a4]
theorem FrA.mono' {ls As ls' As' : List ℕ} {σ₁ σ₂ : HState} (h : FrA ls As σ₁ σ₂)
    (hl : ∀ a ∈ ls, a ∈ ls' ∨ ∃ A ∈ As', ∃ i, a = arrAddr A i) (hA : ∀ A ∈ As, A ∈ As') :
    FrA ls' As' σ₁ σ₂ := by
  intro a ha hb
  apply h a
  · intro hm
    rcases hl a hm with h1 | ⟨A, hA', i, rfl⟩
    · exact ha h1
    · exact hb A hA' i rfl
  · intro A hA' i; exact hb A (hA A hA') i
def LJ : List ℕ := List.range' 400 50 ++ [456, 459, 461, 462, 460, 473, 457, 476]
theorem LJ_W4 : ∀ a ∈ LJ, W4 a := by
  intro a h; apply W4_of_range; simp [LJ] at h; omega
theorem jloop_spec (bt : Stmt) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σI : HState) (hP3 : Post3 (ctxOf G w) bt G w ρ σI)
    (hmn : m ≤ n) (hkn : k ≤ n)
    (σ₀ : HState) (d : Load m) (hd : FeasBal k d)
    (hW : Frame W4 σI σ₀) (h455 : σ₀.nat 455 = firstPositive d)
    (h18 : ∀ l : Fin m, σ₀.arr 18 l = d l) (h481 : σ₀.nat 481 = 1) (h2 : σ₀.nat 2 = m)
    (h453 : σ₀.nat 453 = loadCode d) (h19 : ∀ r : Fin k, σ₀.arr 19 r = Canon G w ρ d r)
    (h1 : σ₀.nat 1 = k) (h483 : σ₀.nat 483 = 0) :
    HT (ctxOf G w) (fun σ => σ = σ₀) (jloop bt) (fun σ =>
      (∀ j, inJ d j → σ.arr 20 j = par (Canon G w ρ) d j) ∧ FrA LJ [15, 20] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 2 + m * (btCost n + 19 * n + 20) ∧ σ.out = σ₀.out) := by
  have hmM : m ≤ (ctxOf G w).M := le_Mb (by omega)
  refine ht_forUp m (fun t τ => (∀ j : Fin m, (j : ℕ) < t → inJ d j → τ.arr 20 j = par (Canon G w ρ) d j) ∧
      FrA LJ [15, 20] σ₀ τ ∧ τ.clk ≤ σ₀.clk + 1 + t * (btCost n + 19 * n + 20) ∧ τ.out = σ₀.out)
    (by norm_num) (by norm_num) (by norm_num) hmM ?_ ?_ ?_
  · rintro τ rfl
    refine ⟨h2, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, by simp, by simp⟩
    intro a ha _; simp only [tick_nat, setN_nat]; rw [if_neg (fun h => ha (by simp [LJ, h]))]
  · intro t ht σ' ⟨τ, ⟨q1, q2, q3, q4⟩, hτi, hτe, hσ⟩
    subst hσ
    set l : Fin m := ⟨t, ht⟩ with hl
    have hlj : ∀ a ∈ LJ, a < 1024 := by intro a h; simp [LJ] at h; omega
    have e455 : τ.nat 455 = firstPositive d := by rw [q2.get (by decide) (by norm_num)]; exact h455
    have e18 : τ.arr 18 t = d l := by rw [q2.arr hlj (by norm_num) (by decide)]; exact h18 l
    have e481 : τ.nat 481 = 1 := by rw [q2.get (by decide) (by norm_num)]; exact h481
    have e453 : τ.nat 453 = loadCode d := by rw [q2.get (by decide) (by norm_num)]; exact h453
    have e19 : ∀ r : Fin k, τ.arr 19 r = Canon G w ρ d r := by
      intro r; rw [q2.arr hlj (by norm_num) (by decide)]; exact h19 r
    have e1 : τ.nat 1 = k := by rw [q2.get (by decide) (by norm_num)]; exact h1
    have e483 : τ.nat 483 = 0 := by rw [q2.get (by decide) (by norm_num)]; exact h483
    have hWτ : Frame W4 σI τ := Frame.W4_transG hW q2 LJ_W4 (by decide)
    have hskip : ∀ τ' : HState, (∀ a, a ≠ 476 → τ'.nat a = τ.nat a) → τ'.out = τ.out →
        τ'.clk ≤ τ.clk + 4 → ¬ inJ d l →
        (τ'.nat 456 = t ∧ τ'.nat 2 = m ∧
        (∀ j : Fin m, (j : ℕ) < t + 1 → inJ d j → (τ'.setN 456 (t + 1)).tick.arr 20 j =
          par (Canon G w ρ) d j) ∧
        FrA LJ [15, 20] σ₀ (τ'.setN 456 (t + 1)).tick ∧
        (τ'.setN 456 (t + 1)).tick.clk ≤ σ₀.clk + 1 + (t + 1) * (btCost n + 19 * n + 20) ∧
        (τ'.setN 456 (t + 1)).tick.out = σ₀.out) := by
      intro τ' hn ho hc hJ
      refine ⟨(hn 456 (by norm_num)).trans hτi, (hn 2 (by norm_num)).trans hτe, ?_, ?_, ?_, ?_⟩
      · intro j hj hJj
        have hjt : (j : ℕ) ≠ t := fun h => hJ (by have : j = l := Fin.ext h; rw [← this]; exact hJj)
        have := q1 j (by omega) hJj
        simp only [arr_def] at this ⊢
        simp only [tick_nat, setN_nat, arrAddr_eq_small (show 456 < 1024 by norm_num), if_false]
        rw [hn _ (by simp)]; exact this
      · intro a ha hb
        simp only [tick_nat, setN_nat]
        rw [if_neg (fun h => ha (by simp [LJ, h])), hn a (fun h => ha (by simp [LJ, h]))]
        exact q2 a ha hb
      · have hx : (t + 1) * (btCost n + 19 * n + 20) =
            t * (btCost n + 19 * n + 20) + (btCost n + 19 * n + 20) := by ring
        simp; omega
      · simp [ho, q4]
    by_cases c1 : firstPositive d < l
    · have ev1 : (nlt 455 456).eval τ.tick := by
        simp only [Cond.eval, tick_nat, e455, hτi]; exact c1
      set σa := (τ.tick.tick.setN 476 (τ.tick.tick.arr 18 (τ.tick.tick.nat 456))).tick with hσa
      have ea : σa.nat 476 = d l := by simp [σa, hτi]; simpa using e18
      have fa : ∀ a, a ≠ 476 → σa.nat a = τ.nat a := by intro a ha; simp [σa, ha]
      by_cases c2 : d l ≤ 1
      · have hJ : inJ d l := ⟨c1, c2⟩
        have ev2 : (nle 476 481).eval σa := by
          simp only [Cond.eval]; rw [ea, fa 481 (by norm_num), e481]; exact c2
        have hWa : Frame W4 σI σa.tick := Frame.W4_transG hWτ
          (ls := [476]) (As := []) (fun a ha _ => by simp at ha; exact fa a ha)
          (by intro a h; simp at h; subst h; exact W4_of_range (by norm_num)) (by decide)
        obtain ⟨σb, eb, b1, b2, b3, b4⟩ := jbody_spec bt G w ρ σI hP3 hmn hkn σa.tick d hd l hJ hWa
          (by simp; rw [fa 455 (by norm_num), e455]) (by simp; rw [fa 456 (by norm_num), hτi])
          (by simp; rw [fa 453 (by norm_num), e453])
          (fun r => by simp only [arr_def, tick_nat]; rw [fa _ (by simp)]; simpa using e19 r)
          (by simp; rw [fa 1 (by norm_num), e1]) (by simp; rw [fa 483 (by norm_num), e483])
          σa.tick rfl
        have hlist : ∀ a ∈ List.range' 400 50 ++ [459, 461, 462, 460, 473, 457, 476, arrAddr 20 l],
            a ∉ LJ → a = arrAddr 20 t := by
          intro a h h'; simp at h; simp [LJ] at h'
          rcases h with h | h | h | h | h | h | h | h | h
          · omega
          all_goals first | (subst h; simp_all) | exact h
        refine ⟨σb, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1 (.seq _ _ _ _ _
          (.nget _ 476 18 456 (by norm_num) (by norm_num) (by norm_num))
          (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev2 eb)), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [b2.get (by simp) (by norm_num)]; simp; rw [fa 456 (by norm_num), hτi]
        · rw [b2.get (by simp) (by norm_num)]; simp; rw [fa 2 (by norm_num), hτe]
        · intro j hj hJj
          simp only [arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 456 < 1024 by norm_num),
            if_false]
          by_cases hjt : (j : ℕ) = t
          · have : j = l := Fin.ext hjt
            subst this; simpa using b1
          · rw [b2 _ (by
              intro h
              simp only [List.mem_append, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
                or_false] at h
              unfold arrAddr at h; simp only [hl] at h; omega) (by simp)]
            simp only [tick_nat]; rw [fa _ (by simp)]
            have := q1 j (by omega) hJj; simpa using this
        · intro a ha hb
          simp only [tick_nat, setN_nat]
          rw [if_neg (fun h => ha (by simp [LJ, h]))]
          have hnot20 : a ≠ arrAddr 20 t := fun h => hb 20 (by simp) t h
          rw [b2 a (fun h => hnot20 (hlist a h ha))
            (fun A hA i => by simp at hA; subst hA; exact hb 15 (by simp) i), tick_nat,
            fa a (fun h => ha (by simp [LJ, h]))]
          exact q2 a ha hb
        · have hx : (t + 1) * (btCost n + 19 * n + 20) =
              t * (btCost n + 19 * n + 20) + (btCost n + 19 * n + 20) := by ring
          simp [σa] at b3 ⊢; omega
        · simp [b4, σa, q4]
      · have hJ : ¬ inJ d l := fun h => c2 h.2
        have ev2 : ¬ (nle 476 481).eval σa := by
          simp only [Cond.eval]; rw [ea, fa 481 (by norm_num), e481]; omega
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hskip σa.tick (by intro a ha; simp; exact fa a ha)
          (by simp [σa]) (by simp [σa]) hJ
        exact ⟨_, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1 (.seq _ _ _ _ _
          (.nget _ 476 18 456 (by norm_num) (by norm_num) (by norm_num))
          (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev2 (.skip _))), r1, r2, r3, r4, r5, r6⟩
    · have hJ : ¬ inJ d l := fun h => c1 h.1
      have ev1 : ¬ (nlt 455 456).eval τ.tick := by
        simp only [Cond.eval, tick_nat, e455, hτi]; exact c1
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hskip τ.tick.tick (fun a _ => rfl) rfl (by simp) hJ
      exact ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1 (.skip _), r1, r2, r3, r4, r5, r6⟩
  · rintro τ ⟨q1, q2, q3, q4⟩ _ _
    exact ⟨fun j hJ => q1 j j.isLt hJ, q2, by simp; omega, q4⟩
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
def Rd (ρ : Vertex m k ≃ Fin n) (d : Load m) (S : Finset ℕ) (σ : HState) : Prop :=
  σ.nat 1 = k ∧ σ.nat 2 = m ∧ σ.nat 481 = 1 ∧ σ.nat 483 = 0 ∧ (∀ l : Fin m, σ.arr 18 l = d l) ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l)) ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r)) ∧
  σ.nat 453 = loadCode d ∧ Mk S σ
theorem Rd.frA {ρ : Vertex m k ≃ Fin n} {d : Load m} {S : Finset ℕ} {σ σ' : HState}
    {ls As : List ℕ} (h : Rd ρ d S σ) (hf : FrA ls As σ σ')
    (hls : ∀ a ∈ ls, a < 1024 ∧ a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 481 ∧ a ≠ 483 ∧ a ≠ 453 ∧ a ≠ 450)
    (hAs : ∀ A ∈ As, A < 64 ∧ A ≠ 18 ∧ A ≠ 3 ∧ A ≠ 2 ∧ A ≠ 16 ∧ A ≠ 17) : Rd ρ d S σ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hl : ∀ a ∈ ls, a < 1024 := fun a ha => (hls a ha).1
  refine ⟨?_, ?_, ?_, ?_, fun l => ?_, fun l => ?_, fun r => ?_, ?_, ?_⟩
  · rw [hf.get (fun hm => (hls _ hm).2.1 rfl) (by norm_num)]; exact h1
  · rw [hf.get (fun hm => (hls _ hm).2.2.1 rfl) (by norm_num)]; exact h2
  · rw [hf.get (fun hm => (hls _ hm).2.2.2.1 rfl) (by norm_num)]; exact h3
  · rw [hf.get (fun hm => (hls _ hm).2.2.2.2.1 rfl) (by norm_num)]; exact h4
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.1⟩)]; exact h5 l
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.1⟩)]; exact h6 l
  · rw [hf.arr hl (by norm_num) (fun B hB => ⟨(hAs B hB).1, (hAs B hB).2.2.2.1⟩)]; exact h7 r
  · rw [hf.get (fun hm => (hls _ hm).2.2.2.2.2.1 rfl) (by norm_num)]; exact h8
  · exact h9.frA hf (fun a ha => ⟨(hls a ha).1, (hls a ha).2.2.2.2.2.2⟩)
      (fun A hA => ⟨(hAs A hA).1, (hAs A hA).2.2.2.2⟩)
def LP : List ℕ := List.range' 400 50 ++ [450, 455, 456, 457, 458, 459, 460, 461, 462, 465, 466,
  467, 468, 469, 470, 471, 472, 473, 476, 477, 478, 480]
def AP : List ℕ := [15, 16, 17, 19, 20, 21, 22]
theorem proc_cost (n m k b B : ℕ) (hmn : m ≤ n) (hkn : k ≤ n) :
    7 * m + 4 + (1 + b) + (4 * k + 2) + (2 + m * (b + 19 * n + 20)) + (7 * m + 3) + (3 * m + 5) ≤
      (n + 1) * b + 64 * (n + 1) ^ 2 := by
  have h1 : m * (b + 19 * n + 20) ≤ n * (b + 19 * n + 20) := Nat.mul_le_mul_right _ hmn
  nlinarith
theorem proc_spec (bt : Stmt) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σI : HState) (hP3 : Post3 (ctxOf G w) bt G w ρ σI)
    (hmn : m ≤ n) (hkn : k ≤ n)
    (σ₀ : HState) (d : Load m) (hd : FeasBal k d) (S : Finset ℕ) (hS : ∀ c ∈ S, c < 2 ^ n)
    (hW : Frame W4 σI σ₀) (hrd : Rd ρ d S σ₀) :
    HT (ctxOf G w) (fun σ => σ = σ₀) (proc bt) (fun σ =>
      Mk (S ∪ (Finset.range (2 ^ (rootList d).length)).image (gcode ρ (Canon G w ρ) d)) σ ∧
      FrA LP AP σ₀ σ ∧
      σ.clk ≤ σ₀.clk + (n + 1) * btCost n + 64 * (n + 1) ^ 2 +
        2 ^ (rootList d).length * (64 * (n + 1) ^ 2 + 2) ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  set ctx := ctxOf G w
  have hMM : ctx.M = Mb n := rfl
  have hmM : m ≤ ctx.M := le_Mb (by omega)
  have hkM : k ≤ ctx.M := le_Mb (by omega)
  have hrd0 := hrd
  obtain ⟨r1, r2, r481, r483, r18, -, -, r453, -⟩ := hrd0
  obtain ⟨σ1, e1, a1, a2, a3, a4⟩ := findP_spec (ctx := ctx) σ d r18 r481 r483 r2 (feas_pos hd) hmM
    σ rfl
  have f1 : FrA [455, 473, 458, 476] [] σ σ1 := FrL.toFrA a2 (fun a h => Or.inl h)
  have hrd1 := hrd.frA f1 (by decide) (by decide)
  have hW1 := Frame.W4_trans hW f1 (by decide) (by decide)
  obtain ⟨σ2, e2, b1, b2, b3, b4⟩ := callBT_spec bt G w ρ σI hP3 σ1 453 (by norm_num) d hd hW1
    hrd1.2.2.2.2.2.2.2.1 σ1 rfl
  have hrd2 := hrd1.frA b2 (by decide) (by decide)
  have hW2 := Frame.W4_trans hW1 b2 (by intro a h; simp at h; omega) (by decide)
  have h455_2 : σ2.nat 455 = firstPositive d := by rw [b2.get (by simp) (by norm_num)]; exact a1
  obtain ⟨σ3, e3, c1, c2, c3, c4⟩ := copyA_spec (ctx := ctx) σ2 hrd2.1 hkM σ2 rfl
  have hrd3 := hrd2.frA c2 (by decide) (by decide)
  have hW3 := Frame.W4_trans hW2 c2 (by decide) (by decide)
  have h455_3 : σ3.nat 455 = firstPositive d := by rw [c2.get (by simp) (by norm_num)]; exact h455_2
  have h19_3 : ∀ r : Fin k, σ3.arr 19 r = Canon G w ρ d r := fun r => (c1 r).trans (b1 r)
  obtain ⟨σ4, e4, d1, d2, d3, d4⟩ := jloop_spec bt G w ρ σI hP3 hmn hkn σ3 d hd hW3 h455_3
    hrd3.2.2.2.2.1 hrd3.2.2.1 hrd3.2.1 hrd3.2.2.2.2.2.2.2.1 h19_3 hrd3.1 hrd3.2.2.2.1 σ3 rfl
  have hlj : ∀ a ∈ LJ, a < 1024 := by intro a h; simp [LJ] at h; omega
  have hrd4 := hrd3.frA d2 (by decide) (by decide)
  have h455_4 : σ4.nat 455 = firstPositive d := by rw [d2.get (by decide) (by norm_num)]; exact h455_3
  have h19_4 : ∀ r : Fin k, σ4.arr 19 r = Canon G w ρ d r := by
    intro r; rw [d2.arr hlj (by norm_num) (by decide)]; exact h19_3 r
  obtain ⟨σ5, e5, g1, g2, g3, g4, g5⟩ := roots_spec (ctx := ctx) σ4 d h455_4 hrd4.2.2.2.2.1
    hrd4.2.2.1 hrd4.2.1 (le_Mb (by omega)) σ4 rfl
  have hrd5 := hrd4.frA g3 (by decide) (by decide)
  have h455_5 : σ5.nat 455 = firstPositive d := by rw [g3.get (by decide) (by norm_num)]; exact h455_4
  have h19_5 : ∀ r : Fin k, σ5.arr 19 r = Canon G w ρ d r := by
    intro r; rw [g3.arr (by decide) (by norm_num) (by decide)]; exact h19_4 r
  have h20_5 : ∀ j, inJ d j → σ5.arr 20 j = par (Canon G w ρ) d j := by
    intro j hj; rw [g3.arr (by decide) (by norm_num) (by decide)]; exact d1 j hj
  have hci : CI0 (Canon G w ρ) d σ5 := ⟨h455_5, hrd5.2.2.2.2.1, h20_5, g2, hrd5.2.2.1, hrd5.2.1⟩
  have hei : EI ρ (Canon G w ρ) d σ5 :=
    ⟨hrd5.1, hrd5.2.2.2.1, h19_5, hrd5.2.2.2.2.2.1, hrd5.2.2.2.2.2.2.1⟩
  obtain ⟨σ6, e6, k1, k2, k3, k4⟩ := maskLoop_spec (ctx := ctx) ρ (Canon G w ρ) d S σ5 hci hei
    hrd5.2.2.2.2.2.2.2.2 hS g1 hmn hkn (by rw [hMM]; exact four_le_Mb le_rfl) σ5 rfl
  refine ⟨σ6, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 (.seq _ _ _ _ _ e3 (.seq _ _ _ _ _ e4
    (.seq _ _ _ _ _ e5 e6)))), k1, ?_, ?_, ?_⟩
  · have F1 := f1.mono (ls' := LP) (As' := AP) (by decide) (by decide)
    have F2 := b2.mono (ls' := LP) (As' := AP) (by intro a h; simp [LP] at h ⊢; omega) (by decide)
    have F3 := c2.mono (ls' := LP) (As' := AP) (by decide) (by decide)
    have F4 := d2.mono (ls' := LP) (As' := AP) (by intro a h; simp [LJ] at h; simp [LP]; omega)
      (by decide)
    have F5 := g3.mono (ls' := LP) (As' := AP) (by decide) (by decide)
    have F6 := k2.mono (ls' := LP) (As' := AP) (by decide) (by decide)
    exact ((((F1.trans F2).trans F3).trans F4).trans F5).trans F6
  · have hc := proc_cost n m k (btCost n) (2 ^ (rootList d).length * (64 * (n + 1) ^ 2 + 2)) hmn hkn
    have := rootList_length_le d
    omega
  · rw [k4, g5, d4, c4, b4, a4]
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m : ℕ} [NeZero m]
noncomputable def ddig (d : Load m) (i : ℕ) : ℕ := if h : i < m then d ⟨i, h⟩ else 0
theorem sum_ddig (d : Load m) (f : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range m, f (ddig d i) i = ∑ l : Fin m, f (d l) l := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (ddig d i) i)]
  apply Finset.sum_congr rfl; intro l _; simp [ddig, l.isLt]
theorem computeCS_spec {ctx : Ctx} (σ₀ : HState) (d : Load m) (hd : ∀ l, d l ≤ 2)
    (h18 : ∀ l : Fin m, σ₀.arr 18 l = d l) (h481 : σ₀.nat 481 = 1) (h482 : σ₀.nat 482 = 2)
    (h2 : σ₀.nat 2 = m) (hmn : m ≤ n) (hM : 4 ^ (n + 1) ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) computeCS (fun σ => σ.nat 453 = loadCode d ∧
      σ.nat 454 = ∑ l, d l ∧ FrL [453, 454, 458, 476, 461, 462] σ₀ σ ∧
      σ.clk ≤ σ₀.clk + 4 + m * (4 * m + 12) ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  have h4m : 4 ^ m ≤ ctx.M := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hM
  have hmM : m ≤ ctx.M := le_trans (le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by norm_num) m))) h4m
  have h2m : 2 * m ≤ ctx.M := by
    have : 2 * m < 4 ^ m := by
      have := @Nat.lt_two_pow_self (2 * m); rw [pow_mul] at this; simpa using this
    omega
  have hLlt := loadCode_lt d (fun l => by have := hd l; omega)
  have hS : ∑ l, d l ≤ 2 * m := by
    calc ∑ l, d l ≤ ∑ _l : Fin m, 2 := Finset.sum_le_sum (fun l _ => hd l)
      _ = 2 * m := by simp; ring
  have hL : loadCode d = ∑ i ∈ Finset.range m, ddig d i * 4 ^ i := by
    unfold loadCode; rw [sum_ddig d (fun a i => a * 4 ^ i)]
  have hSd : ∑ l, d l = ∑ i ∈ Finset.range m, ddig d i := by
    rw [sum_ddig d (fun a _ => a)]
  set σ1 := ((σ.setN 453 0).tick.setN 454 0).tick with hσ1
  have hloop : HT ctx (fun τ => τ = σ1) (forUp 458 2 csBody) (fun τ => τ.nat 453 = loadCode d ∧
      τ.nat 454 = ∑ l, d l ∧ FrL [453, 454, 458, 476, 461, 462] σ τ ∧
      τ.clk ≤ σ.clk + 4 + m * (4 * m + 12) ∧ τ.out = σ.out) := by
    refine ht_forUp m (fun j τ => τ.nat 453 = ∑ i ∈ Finset.range j, ddig d i * 4 ^ i ∧
        τ.nat 454 = ∑ i ∈ Finset.range j, ddig d i ∧ FrL [453, 454, 458, 476, 461, 462] σ τ ∧
        τ.clk ≤ σ.clk + 3 + j * (4 * m + 12) ∧ τ.out = σ.out)
      (by norm_num) (by norm_num) (by norm_num) hmM ?_ ?_ ?_
    · rintro τ rfl
      refine ⟨by simp [σ1, h2], by simp [σ1], by simp [σ1], ?_, by simp [σ1], by simp [σ1]⟩
      intro a ha; simp at ha; simp [σ1, ha.1, ha.2.1, ha.2.2.1]
    · intro j hj σ' ⟨τ, ⟨q1, q2, q3, q4, q5⟩, hτi, hτe, hσ⟩
      subst hσ
      set l : Fin m := ⟨j, hj⟩ with hl
      have hdd : ddig d j = d l := by simp [ddig, hj, l]
      have e18 : τ.arr 18 j = d l := by rw [arr_def, q3.get (by simp), ← arr_def]; exact h18 l
      have e481 : τ.nat 481 = 1 := by rw [q3.get (by simp)]; exact h481
      have e482 : τ.nat 482 = 2 := by rw [q3.get (by simp)]; exact h482
      have hle1 : ∑ i ∈ Finset.range (j + 1), ddig d i * 4 ^ i ≤ loadCode d := by
        rw [hL]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
      have hle2 : ∑ i ∈ Finset.range (j + 1), ddig d i ≤ ∑ l, d l := by
        rw [hSd]; exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
      rw [Finset.sum_range_succ, hdd] at hle1 hle2
      set σa := (τ.tick.setN 476 (τ.tick.arr 18 (τ.tick.nat 458))).tick with hσa
      have ea476 : σa.nat 476 = d l := by simp [σa, hτi]; simpa using e18
      have hb1 : σa.nat 454 + σa.nat 476 ≤ ctx.M := by
        rw [ea476]; simp [σa, q2]; omega
      set σb := (σa.setN 454 (σa.nat 454 + σa.nat 476)).tick with hσb
      obtain ⟨σc, ec, c1, c2, c3, c4⟩ := pow4_spec (ctx := ctx) (x := 461) (e := 458) (t := 462)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σb
        (by simp [σb, σa, hτi]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h4m)
        σb rfl
      have hcj : σb.nat 458 = j := by simp [σb, σa, hτi]
      rw [hcj] at c1 c3
      have fc : ∀ a, a ≠ 461 → a ≠ 462 → σc.nat a = σb.nat a := fun a h1 h2 =>
        c2 a (by simp [h1, h2])
      have ec453 : σc.nat 453 = ∑ i ∈ Finset.range j, ddig d i * 4 ^ i := by
        rw [fc 453 (by norm_num) (by norm_num)]; simp [σb, σa, q1]
      have ec454 : σc.nat 454 = ∑ i ∈ Finset.range (j + 1), ddig d i := by
        rw [fc 454 (by norm_num) (by norm_num), show σb.nat 454 = σa.nat 454 + σa.nat 476 by
          simp [σb], ea476, show σa.nat 454 = τ.nat 454 by simp [σa], q2, Finset.sum_range_succ, hdd]
      have ec476 : σc.nat 476 = d l := by rw [fc 476 (by norm_num) (by norm_num)]; simp [σb, ea476]
      have ec481 : σc.nat 481 = 1 := by rw [fc 481 (by norm_num) (by norm_num)]; simp [σb, σa, e481]
      have ec482 : σc.nat 482 = 2 := by rw [fc 482 (by norm_num) (by norm_num)]; simp [σb, σa, e482]
      have ec458 : σc.nat 458 = j := by rw [fc 458 (by norm_num) (by norm_num)]; exact hcj
      have ec2 : σc.nat 2 = m := by rw [fc 2 (by norm_num) (by norm_num)]; simp [σb, σa, hτe]
      have fcσ : ∀ a, a ∉ [453, 454, 458, 476, 461, 462] → σc.nat a = σ.nat a := by
        intro a ha; simp at ha
        rw [fc a ha.2.2.2.2.1 ha.2.2.2.2.2]; simp [σb, σa, ha.2.1, ha.2.2.2.1]
        exact q3 a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2])
      have hdl := hd l
      have key : ∃ σd, Exec ctx (seq (ite (nle 481 476) (nadd 453 453 461) skip)
          (ite (nle 482 476) (nadd 453 453 461) skip)) σc σd ∧
          σd.nat 453 = σc.nat 453 + d l * 4 ^ j ∧ FrL [453] σc σd ∧ σd.clk ≤ σc.clk + 4 ∧
          σd.out = σc.out := by
        have hb : ∀ τ' : HState, τ'.nat 461 = 4 ^ j →
            τ'.nat 453 + 4 ^ j ≤ σc.nat 453 + d l * 4 ^ j →
            τ'.nat 453 + τ'.nat 461 ≤ ctx.M := by
          intro τ' h2 h1; rw [h2]; rw [ec453] at h1
          omega
        rcases (show d l = 0 ∨ d l = 1 ∨ d l = 2 by omega) with h0 | h1 | h2'
        · have n1 : ¬ (nle 481 476).eval σc := by simp [Cond.eval, ec481, ec476, h0]
          have n2 : ¬ (nle 482 476).eval σc.tick := by simp [Cond.eval, ec482, ec476, h0]
          exact ⟨_, .seq _ _ _ _ _ (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n1 (.skip _))
            (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n2 (.skip _)), by simp [h0],
            fun a _ => rfl, by simp, by simp⟩
        · have n1 : (nle 481 476).eval σc := by simp [Cond.eval, ec481, ec476, h1]
          have hb' := hb σc.tick (by simpa using c1) (by simp [h1])
          set σd := (σc.tick.setN 453 (σc.tick.nat 453 + σc.tick.nat 461)).tick
          have n2 : ¬ (nle 482 476).eval σd := by simp [σd, Cond.eval, ec482, ec476, h1]
          exact ⟨_, .seq _ _ _ _ _ (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n1
            (.nadd _ 453 453 461 (by norm_num) (by norm_num) (by norm_num) hb'))
            (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n2 (.skip _)),
            by simp [σd, h1, c1], fun a ha => by simp at ha; simp [σd, ha], by simp [σd],
            by simp [σd]⟩
        · have n1 : (nle 481 476).eval σc := by simp [Cond.eval, ec481, ec476, h2']
          have hb' := hb σc.tick (by simpa using c1) (by simp [h2']; try omega)
          set σd := (σc.tick.setN 453 (σc.tick.nat 453 + σc.tick.nat 461)).tick
          have n2 : (nle 482 476).eval σd := by simp [σd, Cond.eval, ec482, ec476, h2']
          have hb'' := hb σd.tick (by simp [σd, c1]) (by simp [σd, c1, h2']; omega)
          exact ⟨_, .seq _ _ _ _ _ (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n1
            (.nadd _ 453 453 461 (by norm_num) (by norm_num) (by norm_num) hb'))
            (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ n2
            (.nadd _ 453 453 461 (by norm_num) (by norm_num) (by norm_num) hb'')),
            by simp [σd, h2', c1]; ring, fun a ha => by simp at ha; simp [σd, ha], by simp [σd],
            by simp [σd]⟩
      obtain ⟨σd, ed, r1, r2, r3, r4⟩ := key
      refine ⟨σd, .seq _ _ _ _ _ (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
        (.seq _ _ _ _ _ (.nadd _ 454 454 476 (by norm_num) (by norm_num) (by norm_num) hb1)
        (.seq _ _ _ _ _ ec ed)), ?_, ?_, ?_⟩
      · rw [r2.get (by simp)]; exact ec458
      · rw [r2.get (by simp)]; exact ec2
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [r1, ec453, Finset.sum_range_succ, hdd]
        · simp; rw [r2.get (by simp), ec454]
        · intro a ha; simp at ha
          simp [ha.2.2.1]
          rw [r2.get (by simp [ha.1])]
          exact fcσ a (by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2])
        · simp
          have : 4 * j + 3 ≤ 4 * m := by omega
          simp [σb, σa] at c3
          have hx : (j + 1) * (4 * m + 12) = j * (4 * m + 12) + (4 * m + 12) := by ring
          omega
        · simp [r4, c4, σb, σa, q5]
    · rintro τ ⟨q1, q2, q3, q4, q5⟩ _ _
      refine ⟨by simp [q1, hL], by simp [q2, hSd], q3, by simp; omega, q5⟩
  obtain ⟨σ2, e2, b⟩ := hloop σ1 rfl
  exact ⟨σ2, .seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) e2), b⟩
theorem sum_update (f g : Fin m → ℕ) (l : Fin m) (h : ∀ i, i ≠ l → f i = g i) (w : Fin m → ℕ) :
    ∑ i, f i * w i + g l * w l = ∑ i, g i * w i + f l * w l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.add_sum_erase _ _ (Finset.mem_univ l)]
  have : ∑ i ∈ Finset.univ.erase l, f i * w i = ∑ i ∈ Finset.univ.erase l, g i * w i :=
    Finset.sum_congr rfl (fun i hi => by rw [h i (Finset.ne_of_mem_erase hi)])
  rw [this]; ring
noncomputable def dval (σ : HState) : ℕ := ∑ i : Fin m, σ.arr 18 i * 3 ^ (i : ℕ)
def IncInv (σ : HState) (V0 : ℕ) (τ : HState) : Prop :=
    (τ.nat 475 = 0 ∨ τ.nat 475 = 1) ∧ τ.nat 458 ≤ m ∧ (∀ i : Fin m, τ.arr 18 i ≤ 2) ∧
    (τ.nat 475 = 1 → dval (m := m) τ + 3 ^ τ.nat 458 = V0 + 1) ∧
    (τ.nat 475 = 0 → V0 + 1 < 3 ^ m → dval (m := m) τ = V0 + 1) ∧
    FrA [458, 475, 476] [18] σ τ ∧ τ.clk ≤ σ.clk + 2 + 7 * τ.nat 458 + 7 * (1 - τ.nat 475) ∧
    τ.out = σ.out
theorem incr_spec {ctx : Ctx} (σ₀ : HState) (h481 : σ₀.nat 481 = 1) (h482 : σ₀.nat 482 = 2)
    (h483 : σ₀.nat 483 = 0) (h2 : σ₀.nat 2 = m) (hdig : ∀ l : Fin m, σ₀.arr 18 l ≤ 2)
    (hmM : m + 3 ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) incr (fun σ => (∀ l : Fin m, σ.arr 18 l ≤ 2) ∧
      (dval (m := m) σ₀ + 1 < 3 ^ m → dval (m := m) σ = dval (m := m) σ₀ + 1) ∧
      FrA [458, 475, 476] [18] σ₀ σ ∧ σ.clk ≤ σ₀.clk + 7 * m + 12 ∧ σ.out = σ₀.out) := by
  rintro σ rfl
  set V0 := dval (m := m) σ
  set σ1 := ((σ.setN 458 0).tick.setN 475 1).tick with hσ1
  have hlp := HT.loop (ctx := ctx) (Inv := IncInv (m := m) σ V0) (c := nle 481 475) (s := incBody)
    (fun τ => 2 * (m + 1 - τ.nat 458) + τ.nat 475) ⟨by norm_num, by norm_num⟩ (by
      intro τ hI hc
      unfold IncInv at hI
      obtain ⟨g01, gl, gd, gv1, gv0, gf, gc, go⟩ := hI
      have e481 : τ.nat 481 = 1 := by rw [gf.get (by decide) (by norm_num)]; exact h481
      have e482 : τ.nat 482 = 2 := by rw [gf.get (by decide) (by norm_num)]; exact h482
      have e483 : τ.nat 483 = 0 := by rw [gf.get (by decide) (by norm_num)]; exact h483
      have e2 : τ.nat 2 = m := by rw [gf.get (by decide) (by norm_num)]; exact h2
      have g1 : τ.nat 475 = 1 := by simp only [Cond.eval, e481] at hc; omega
      have hv := gv1 g1
      rintro σ' rfl
      set l := τ.nat 458 with hl
      by_cases cl : l < m
      · have ev1 : (nlt 458 2).eval τ.tick := by simp only [Cond.eval, tick_nat, e2]; exact cl
        set L : Fin m := ⟨l, cl⟩ with hL
        set σa := (τ.tick.tick.setN 476 (τ.tick.tick.arr 18 (τ.tick.tick.nat 458))).tick with hσa
        have ea : σa.nat 476 = τ.arr 18 L := by simp [σa]; rfl
        have fa : ∀ a, a ≠ 476 → σa.nat a = τ.nat a := by intro a ha; simp [σa, ha]
        have hdL := gd L
        by_cases c2 : 2 ≤ τ.arr 18 L
        · have ev2 : (nle 482 476).eval σa := by
            simp only [Cond.eval]; rw [ea, fa 482 (by norm_num), e482]; exact c2
          set σb := (σa.tick.setN (arrAddr 18 (σa.tick.nat 458)) (σa.tick.nat 483)).tick with hσb
          have hbM : σb.nat 458 + 1 ≤ ctx.M := by
            simp [σb]; rw [fa 458 (by norm_num)]; omega
          refine ⟨(σb.setN 458 (σb.nat 458 + 1)).tick, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev2 (.seq _ _ _ _ _
              (.nset _ 18 458 483 (by norm_num) (by norm_num) (by norm_num))
              (.naddi _ 458 458 1 (by norm_num) (by norm_num) hbM)))), ?_, ?_⟩
          · have e458b : σa.nat 458 = l := by rw [fa 458 (by norm_num)]
            have e475b : σa.nat 475 = 1 := by rw [fa 475 (by norm_num), g1]
            have e483b : σa.nat 483 = 0 := by rw [fa 483 (by norm_num), e483]
            have harr : ∀ i : Fin m, ((σb.setN 458 (σb.nat 458 + 1)).tick).arr 18 i =
                if i = L then 0 else τ.arr 18 i := by
              intro i
              simp only [σb, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 458 < 1024 by norm_num),
                if_false, e458b, e483b]
              by_cases hi : i = L
              · subst hi; simp [L]
              · have hne : arrAddr 18 i ≠ arrAddr 18 l := by rw [Ne, arrAddr_eq_arrAddr (by norm_num) (by norm_num)]; exact fun h => hi (Fin.ext h.2)
                rw [if_neg hne, if_neg hi, fa _ (by simp)]
            have hdv : dval (m := m) ((σb.setN 458 (σb.nat 458 + 1)).tick) + 2 * 3 ^ l =
                dval (m := m) τ := by
              unfold dval
              have := sum_update (fun i => ((σb.setN 458 (σb.nat 458 + 1)).tick).arr 18 i)
                (fun i => τ.arr 18 i) L (fun i hi => by rw [harr i, if_neg hi])
                (fun i => 3 ^ (i : ℕ))
              simp only [harr L, ↓reduceIte, zero_mul, add_zero] at this
              have h2' : τ.arr 18 L = 2 := by omega
              have hLl : (L : ℕ) = l := rfl
              rw [h2', hLl] at this
              omega
            have e458 : (σb.setN 458 (σb.nat 458 + 1)).tick.nat 458 = l + 1 := by
              simp [σb, e458b]
            have e475 : (σb.setN 458 (σb.nat 458 + 1)).tick.nat 475 = 1 := by
              simp [σb, e475b]
            unfold IncInv
            refine ⟨Or.inr e475, by rw [e458]; omega, fun i => by rw [harr i]; split_ifs; exacts [by norm_num, gd i],
              fun _ => ?_, fun h => absurd h (by rw [e475]; norm_num), ?_, ?_, ?_⟩
            · rw [e458, pow_succ]; omega
            · intro a ha hb
              simp only [σb, tick_nat, setN_nat]
              rw [if_neg (fun h => ha (by simp [h])), if_neg (fun h => hb 18 (by simp) _ h),
                fa a (fun h => ha (by simp [h]))]
              exact gf a ha hb
            · rw [e458, e475]; simp [σb, σa]; omega
            · simp [σb, σa, go]
          · have e458 : (σb.setN 458 (σb.nat 458 + 1)).tick.nat 458 = l + 1 := by
              simp [σb]; rw [fa 458 (by norm_num)]
            have e475 : (σb.setN 458 (σb.nat 458 + 1)).tick.nat 475 = 1 := by
              simp [σb]; rw [fa 475 (by norm_num), g1]
            rw [e458, e475]; omega
        · have ev2 : ¬ (nle 482 476).eval σa := by
            simp only [Cond.eval]; rw [ea, fa 482 (by norm_num), e482]; exact c2
          have hbM : σa.tick.nat 476 + 1 ≤ ctx.M := by simp; rw [ea]; omega
          set σb := (σa.tick.setN 476 (σa.tick.nat 476 + 1)).tick with hσb
          set σc := (σb.setN (arrAddr 18 (σb.nat 458)) (σb.nat 476)).tick with hσc
          have hM1 : 1 ≤ ctx.M := by omega
          refine ⟨(σc.setN 475 0).tick, .iteT _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1 (.seq _ _ _ _ _
            (.nget _ 476 18 458 (by norm_num) (by norm_num) (by norm_num))
            (.iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev2 (.seq _ _ _ _ _
              (.naddi _ 476 476 1 (by norm_num) (by norm_num) hbM)
              (.seq _ _ _ _ _ (.nset _ 18 458 476 (by norm_num) (by norm_num) (by norm_num))
                (.nconst _ 475 0 (by norm_num) (Nat.zero_le _)))))), ?_, ?_⟩
          · have e458b : σb.nat 458 = l := by simp [σb]; rw [fa 458 (by norm_num)]
            have e476b : σb.nat 476 = τ.arr 18 L + 1 := by simp [σb]; rw [ea]; rfl
            have harr : ∀ i : Fin m, ((σc.setN 475 0).tick).arr 18 i =
                if i = L then τ.arr 18 L + 1 else τ.arr 18 i := by
              intro i
              simp only [σc, arr_def, tick_nat, setN_nat, arrAddr_eq_small (show 475 < 1024 by norm_num),
                if_false, e458b, e476b]
              by_cases hi : i = L
              · subst hi; simp [L]
              · have hne : arrAddr 18 i ≠ arrAddr 18 l := by rw [Ne, arrAddr_eq_arrAddr (by norm_num) (by norm_num)]; exact fun h => hi (Fin.ext h.2)
                rw [if_neg hne, if_neg hi]
                simp [σb, σa]
            have hdv : dval (m := m) ((σc.setN 475 0).tick) = dval (m := m) τ + 3 ^ l := by
              unfold dval
              have := sum_update (fun i => ((σc.setN 475 0).tick).arr 18 i)
                (fun i => τ.arr 18 i) L (fun i hi => by rw [harr i, if_neg hi])
                (fun i => 3 ^ (i : ℕ))
              simp only [harr L, ↓reduceIte] at this
              have h3 : (τ.arr 18 L + 1) * 3 ^ (L : ℕ) = τ.arr 18 L * 3 ^ (L : ℕ) + 3 ^ l := by
                simp [L]; ring
              rw [h3] at this; omega
            have e458 : (σc.setN 475 0).tick.nat 458 = l := by simp [σc, e458b]
            have e475 : (σc.setN 475 0).tick.nat 475 = 0 := by simp
            unfold IncInv
            refine ⟨Or.inl e475, by rw [e458]; omega, fun i => ?_,
              fun h => absurd h (by rw [e475]; norm_num), fun _ _ => by rw [hdv]; omega, ?_, ?_, ?_⟩
            · rw [harr i]; split_ifs with hi
              · omega
              · exact gd i
            · intro a ha hb
              simp only [σc, σb, tick_nat, setN_nat]
              rw [if_neg (fun h => ha (by simp [h])), if_neg (fun h => hb 18 (by simp) _ h),
                if_neg (fun h => ha (by simp [h])), fa a (fun h => ha (by simp [h]))]
              exact gf a ha hb
            · rw [e458, e475]; simp [σc, σb, σa]; omega
            · simp [σc, σb, σa, go]
          · have e458b : σb.nat 458 = l := by simp [σb]; rw [fa 458 (by norm_num)]
            have e458 : (σc.setN 475 0).tick.nat 458 = l := by simp [σc, e458b]
            have e475 : (σc.setN 475 0).tick.nat 475 = 0 := by simp
            rw [e475, e458, g1]; omega
      · have ev1 : ¬ (nlt 458 2).eval τ.tick := by simp only [Cond.eval, tick_nat, e2]; exact cl
        have hM1 : 1 ≤ ctx.M := by omega
        refine ⟨_, .iteF _ _ _ _ _ ⟨by norm_num, by norm_num⟩ ev1
          (.nconst _ 475 0 (by norm_num) (Nat.zero_le _)), ?_, ?_⟩
        · unfold IncInv
          refine ⟨Or.inl (by simp), by simp; omega, fun i => by simpa using gd i,
            fun h => absurd h (by simp), fun _ h => ?_, ?_, ?_, by simp [go]⟩
          · have hlm : l = m := by omega
            rw [hlm] at hv
            have : dval (m := m) (τ.tick.tick.setN 475 0).tick = dval (m := m) τ := by
              unfold dval; simp
            omega
          · intro a ha hb
            simp only [tick_nat, setN_nat]
            rw [if_neg (fun h => ha (by simp [h]))]; exact gf a ha hb
          · simp; rw [g1] at gc; omega
        · simp; rw [g1]; omega)
  have hI1 : IncInv (m := m) σ V0 σ1 := by
    unfold IncInv
    refine ⟨Or.inr (by simp [σ1]), by simp [σ1], fun i => by simpa [σ1] using hdig i,
      fun _ => ?_, fun h => absurd h (by simp [σ1]), ?_, by simp [σ1], by simp [σ1]⟩
    · have : dval (m := m) σ1 = V0 := by unfold V0 dval; simp [σ1]
      simp [σ1, this]
    · intro a ha _; simp at ha; simp [σ1, ha.1, ha.2.1]
  obtain ⟨σ2, e2, τ, hI, hnc, rfl⟩ := hlp σ1 hI1
  unfold IncInv at hI
  obtain ⟨g01, gl, gd, gv1, gv0, gf, gc, go⟩ := hI
  have hτ475 : τ.nat 475 = 0 := by
    have e481 : τ.nat 481 = 1 := by rw [gf.get (by decide) (by norm_num)]; exact h481
    simp only [Cond.eval, e481] at hnc; omega
  refine ⟨_, .seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (by omega)) e2), fun i => by simpa using gd i,
    fun h => by have := gv0 hτ475 h; unfold dval at this ⊢; simpa using this, gf, ?_, by simp [go]⟩
  simp; rw [hτ475] at gc; omega
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
noncomputable def GC (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (e : Fin m → Fin 3) :
    Finset ℕ :=
  (Finset.range (2 ^ (rootList (toLoad e)).length)).image (gcode ρ Ad (toLoad e))
noncomputable def Proc (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (i : ℕ) :
    Finset ℕ :=
  ((balLoads m k).filter (fun e => (finFunctionFinEquiv e : ℕ) < i)).biUnion (GC ρ Ad)
noncomputable def ClkSum (m k : ℕ) [NeZero m] (i : ℕ) : ℕ :=
  ∑ e ∈ (balLoads m k).filter (fun e => (finFunctionFinEquiv e : ℕ) < i),
    2 ^ (rootList (toLoad e)).length
theorem filter_succ (s : Finset (Fin m → Fin 3)) (i : ℕ) (hi : i < 3 ^ m) :
    s.filter (fun e => (finFunctionFinEquiv e : ℕ) < i + 1) =
      s.filter (fun e => (finFunctionFinEquiv e : ℕ) < i) ∪
        (if finFunctionFinEquiv.symm ⟨i, hi⟩ ∈ s then {finFunctionFinEquiv.symm ⟨i, hi⟩} else ∅) := by
  ext e
  have key : (finFunctionFinEquiv e : ℕ) = i ↔ e = finFunctionFinEquiv.symm ⟨i, hi⟩ := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff]
  constructor
  · intro h
    rw [Finset.mem_filter] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 h.2 with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h.1, h'⟩)
    · apply Finset.mem_union_right
      have he := key.1 h'
      subst he
      simp [h.1]
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · rw [Finset.mem_filter] at h ⊢; exact ⟨h.1, by omega⟩
    · split_ifs at h with hs
      · rw [Finset.mem_singleton] at h
        have := key.2 h
        rw [Finset.mem_filter]; subst h; exact ⟨hs, by omega⟩
      · simp at h
theorem not_mem_filter_lt (s : Finset (Fin m → Fin 3)) (i : ℕ) (hi : i < 3 ^ m) :
    finFunctionFinEquiv.symm ⟨i, hi⟩ ∉ s.filter (fun e => (finFunctionFinEquiv e : ℕ) < i) := by
  intro h
  have := (Finset.mem_filter.1 h).2
  rw [Equiv.apply_symm_apply] at this
  exact lt_irrefl _ this
theorem Proc_succ (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (i : ℕ) (hi : i < 3 ^ m) :
    Proc ρ Ad (i + 1) = Proc ρ Ad i ∪
      (if finFunctionFinEquiv.symm ⟨i, hi⟩ ∈ balLoads m k then GC ρ Ad (finFunctionFinEquiv.symm ⟨i, hi⟩)
        else ∅) := by
  unfold Proc; rw [filter_succ _ i hi, Finset.union_biUnion]
  split_ifs <;> simp
theorem ClkSum_succ (i : ℕ) (hi : i < 3 ^ m) :
    ClkSum m k (i + 1) = ClkSum m k i +
      (if finFunctionFinEquiv.symm ⟨i, hi⟩ ∈ balLoads m k then
        2 ^ (rootList (toLoad (finFunctionFinEquiv.symm ⟨i, hi⟩))).length else 0) := by
  unfold ClkSum; rw [filter_succ _ i hi]
  split_ifs with h
  · rw [Finset.sum_union (Finset.disjoint_singleton_right.2 (not_mem_filter_lt _ i hi)),
      Finset.sum_singleton]
  · simp
theorem Proc_zero (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) : Proc ρ Ad 0 = ∅ := by
  unfold Proc; simp
theorem ClkSum_zero : ClkSum m k 0 = 0 := by unfold ClkSum; simp
theorem filter_all (s : Finset (Fin m → Fin 3)) :
    s.filter (fun e => (finFunctionFinEquiv e : ℕ) < 3 ^ m) = s := by
  apply Finset.filter_true_of_mem; intro e _; exact (finFunctionFinEquiv e).isLt
theorem ClkSum_all : ClkSum m k (3 ^ m) = famBound m k := by
  unfold ClkSum famBound; rw [filter_all]
theorem Proc_all (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) :
    Proc ρ Ad (3 ^ m) = (family Ad).image (fun U => code (U.map ρ.toEmbedding)) := by
  ext c
  simp only [Proc, family, GC, filter_all, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨e, he, x, hx, rfl⟩; exact ⟨genSet Ad (toLoad e) x, ⟨e, he, x, hx, rfl⟩, rfl⟩
  · rintro ⟨U, ⟨e, he, x, hx, rfl⟩, rfl⟩; exact ⟨e, he, x, hx, rfl⟩
theorem Proc_lt (ρ : Vertex m k ≃ Fin n) (Ad : Load m → Assignment m k) (i : ℕ) :
    ∀ c ∈ Proc ρ Ad i, c < 2 ^ n := by
  intro c hc
  unfold Proc GC at hc
  simp only [Finset.mem_biUnion, Finset.mem_image] at hc
  obtain ⟨e, -, x, -, rfl⟩ := hc
  exact code_lt _
theorem digits_eq (σ : HState) (hd : ∀ l : Fin m, σ.arr 18 l ≤ 2) (i : ℕ) (hi : i < 3 ^ m)
    (hv : dval (m := m) σ = i) :
    (fun l : Fin m => (⟨σ.arr 18 l, by have := hd l; omega⟩ : Fin 3)) =
      finFunctionFinEquiv.symm ⟨i, hi⟩ := by
  rw [Equiv.eq_symm_apply, Fin.ext_iff, finFunctionFinEquiv_apply]
  simp only [Fin.val_mk]
  exact hv
theorem pf_bound1 (n : ℕ) : 64 * (n + 1) ^ 2 + 4 * n + 11 ≤ pf n := by
  unfold pf
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith
theorem pf_bound2 (n : ℕ) : (n + 1) * btCost n + 128 * (n + 1) ^ 2 + 2 ≤ pf n := by
  unfold pf btCost
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (n + 1) ^ 9 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : (n + 1) * (2 ^ 20 * (n + 1) ^ 8) = 2 ^ 20 * (n + 1) ^ 9 := by ring
  have h4 : 1 ≤ (n + 1) ^ 12 := Nat.one_le_pow _ _ (by omega)
  nlinarith
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
theorem notW4_small {a : ℕ} (ha : a < 400) : ¬ W4 a := by
  unfold W4 Writes InArr
  rintro (h | ⟨A, _, i, h⟩)
  · omega
  · unfold arrAddr at h; omega
theorem notW4_arr {A i : ℕ} (hA : A < 15) : ¬ W4 (arrAddr A i) := by
  rw [W4_arr_iff (by omega)]; omega
theorem enc_frame {σ₀ τ : HState} {ρ : Vertex m k ≃ Fin n} (he : Enc σ₀ ρ) (hW : Frame W4 σ₀ τ) :
    τ.nat 1 = k ∧ τ.nat 2 = m ∧ (∀ l : Fin m, τ.arr 3 l = ρ (.inl l)) ∧
    (∀ r : Fin k, τ.arr 2 r = ρ (.inr r)) := by
  obtain ⟨-, h1, h2, h3, h4, -, -⟩ := he
  refine ⟨?_, ?_, fun l => ?_, fun r => ?_⟩
  · rw [hW 1 (notW4_small (by norm_num))]; exact h1
  · rw [hW 2 (notW4_small (by norm_num))]; exact h2
  · rw [arr_def, hW _ (notW4_arr (by norm_num)), ← arr_def]; exact h3 l
  · rw [arr_def, hW _ (notW4_arr (by norm_num)), ← arr_def]; exact h4 r
def Kp (n : ℕ) : ℕ := (n + 1) * btCost n + 128 * (n + 1) ^ 2 + 2
theorem proc_le (b P Q : ℕ) : P + 2 ^ b * Q ≤ 2 ^ b * (P + Q) := by
  rw [mul_add]
  have : P ≤ 2 ^ b * P := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)
  omega
theorem iter_cost (m n : ℕ) (h : m ≤ n) :
    1 + 4 + m * (4 * m + 12) + 2 + (7 * m + 12) + 1 ≤ 64 * (n + 1) ^ 2 + 2 := by
  have : m * (4 * m + 12) ≤ n * (4 * n + 12) := Nat.mul_le_mul h (by omega)
  nlinarith
def LQ : List ℕ := LP ++ [453, 454]
def OInv (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
    (σ₀ σs : HState) (i : ℕ) (τ : HState) : Prop :=
  (∀ l : Fin m, τ.arr 18 l ≤ 2) ∧ (i < 3 ^ m → dval (m := m) τ = i) ∧
  Mk (Proc ρ (Canon G w ρ) i) τ ∧ Frame W4 σ₀ τ ∧
  τ.nat 481 = 1 ∧ τ.nat 482 = 2 ∧ τ.nat 483 = 0 ∧
  τ.clk ≤ σs.clk + 1 + i * (64 * (n + 1) ^ 2 + 2) + ClkSum m k i * Kp n ∧ τ.out = σ₀.out
theorem outer_body (bt : Stmt) (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σ₀ σs : HState) (henc : Enc σ₀ ρ)
    (hP3 : Post3 (ctxOf G w) bt G w ρ σ₀) (hmn : m ≤ n) (hkn : k ≤ n)
    (j : ℕ) (hj : j < 3 ^ m) :
    HT (ctxOf G w) (fun σ => ∃ τ, OInv G w ρ σ₀ σs j τ ∧ τ.nat 452 = j ∧ τ.nat 451 = 3 ^ m ∧
      σ = τ.tick) (seq computeCS (seq (eqk (proc bt)) incr))
      (fun σ => σ.nat 452 = j ∧ σ.nat 451 = 3 ^ m ∧
        OInv G w ρ σ₀ σs (j + 1) (σ.setN 452 (j + 1)).tick) := by
  rintro σ' ⟨τ, hI, hτi, hτe, rfl⟩
  set ctx := ctxOf G w
  have hMM : ctx.M = Mb n := rfl
  have hM : 4 ^ (n + 1) ≤ ctx.M := by rw [hMM]; exact four_le_Mb le_rfl
  obtain ⟨hA, hB, hC, hD, hE1, hE2, hE3, hG, hH⟩ := hI
  obtain ⟨k1, k2, -, -⟩ := enc_frame henc hD
  set Ad := Canon G w ρ
  have hf := digits_eq τ hA j hj (hB hj)
  set f := finFunctionFinEquiv.symm (⟨j, hj⟩ : Fin (3 ^ m)) with hfdef
  set d : Load m := toLoad f with hddef
  have hd18 : ∀ l : Fin m, τ.arr 18 l = d l := by
    intro l; show τ.arr 18 l = ((f l : Fin 3) : ℕ); rw [← hf]
  have hd2 : ∀ l, d l ≤ 2 := fun l => by show ((f l : Fin 3) : ℕ) ≤ 2; omega
  obtain ⟨σ1, e1, c1, c2, c3, c4, c5⟩ := computeCS_spec (ctx := ctx) (n := n) τ.tick d hd2 hd18
    hE1 hE2 k2 hmn hM τ.tick rfl
  have f1 : FrA [453, 454, 458, 476, 461, 462] [] τ σ1 := FrL.toFrA c3 (fun a h => Or.inl h)
  have h1_1 : σ1.nat 1 = k := by rw [c3.get (by simp)]; exact k1
  have hbal_iff : f ∈ balLoads m k ↔ ∑ l, d l = k := by
    simp [balLoads, d, toLoad]
  obtain ⟨σ2, e2, R1, R2, R3, R4⟩ : ∃ σ2, Exec ctx (eqk (proc bt)) σ1 σ2 ∧
      (Mk (Proc ρ Ad (j + 1)) σ2 ∧ FrA LQ AP τ σ2 ∧
      σ2.clk ≤ σ1.clk + 2 + (if f ∈ balLoads m k then 2 ^ (rootList d).length * Kp n else 0) ∧
      σ2.out = σ1.out) := by
    unfold eqk
    apply eqt_exec (by norm_num) (by norm_num)
    · intro heq
      rw [c2, h1_1] at heq
      have hbal : f ∈ balLoads m k := hbal_iff.2 heq
      have hfe : FeasBal k d := ⟨heq, hd2⟩
      have f1' : FrA [453, 454, 458, 476, 461, 462] [] τ σ1.tick.tick := f1
      have hW1 : Frame W4 σ₀ σ1.tick.tick := Frame.W4_trans hD f1' (by decide) (by decide)
      obtain ⟨-, -, k3, k4⟩ := enc_frame henc hW1
      have hrd : Rd ρ d (Proc ρ Ad j) σ1.tick.tick :=
        ⟨by simpa using h1_1, by simp only [tick_nat]; rw [c3.get (by simp)]; exact k2,
         by simp; rw [c3.get (by simp)]; exact hE1, by simp; rw [c3.get (by simp)]; exact hE3,
         fun l => by simp only [arr_def, tick_nat]; rw [c3.get (by simp)]; simpa using hd18 l,
         k3, k4, by simpa using c1,
         hC.frA f1' (by decide) (by decide)⟩
      obtain ⟨σ2, e2, p1, p2, p3, p4⟩ := proc_spec bt G w ρ σ₀ hP3 hmn hkn σ1.tick.tick d hfe
        (Proc ρ Ad j) (Proc_lt ρ Ad j) hW1 hrd σ1.tick.tick rfl
      refine ⟨σ2, e2, ?_, ?_, ?_, ?_⟩
      · rw [Proc_succ ρ Ad j hj, if_pos hbal]; exact p1
      · exact (f1'.mono (ls' := LQ) (As' := AP) (by decide) (by decide)).trans
          (p2.mono (fun a h => List.mem_append_left _ h) (fun A h => h))
      · rw [if_pos hbal]
        have := proc_le (rootList d).length ((n + 1) * btCost n + 64 * (n + 1) ^ 2)
          (64 * (n + 1) ^ 2 + 2)
        have hK : (n + 1) * btCost n + 64 * (n + 1) ^ 2 + (64 * (n + 1) ^ 2 + 2) = Kp n := by
          unfold Kp; ring
        rw [hK] at this
        have ht : σ1.tick.tick.clk = σ1.clk + 2 := rfl
        omega
      · rw [p4]; simp
    · intro hne τ' hn ho hc
      rw [c2, h1_1] at hne
      have hbal : f ∉ balLoads m k := fun h => hne (hbal_iff.1 h)
      refine ⟨τ', .skip _, ?_, ?_, ?_, ?_⟩
      · rw [Proc_succ ρ Ad j hj, if_neg hbal, Finset.union_empty]
        refine (hC.frA f1 (by decide) (by decide)).congr ?_ ?_ ?_
        · rw [hn]
        · intro c; simp only [arr_def]; rw [hn]
        · intro c; simp only [arr_def]; rw [hn]
      · intro a ha hb; rw [hn]
        exact (f1.mono (ls' := LQ) (As' := AP) (by decide) (by decide)) a ha hb
      · rw [if_neg hbal]; omega
      · exact ho
  have hlq : ∀ a ∈ LQ, a < 1024 := by intro a h; simp [LQ, LP] at h; omega
  have g18 : ∀ l : Fin m, σ2.arr 18 l = τ.arr 18 l := fun l =>
    R2.arr hlq (by norm_num) (by decide) l
  have g481 : σ2.nat 481 = 1 := by rw [R2.get (by decide) (by norm_num)]; exact hE1
  have g482 : σ2.nat 482 = 2 := by rw [R2.get (by decide) (by norm_num)]; exact hE2
  have g483 : σ2.nat 483 = 0 := by rw [R2.get (by decide) (by norm_num)]; exact hE3
  have g2 : σ2.nat 2 = m := by rw [R2.get (by decide) (by norm_num)]; exact k2
  have gdv : dval (m := m) σ2 = j := by
    rw [← hB hj]; unfold dval; simp only [g18]
  obtain ⟨σ3, e3, i1, i2, i3, i4, i5⟩ := incr_spec (ctx := ctx) σ2 g481 g482 g483 g2
    (fun l => by rw [g18]; exact hA l) (by
      have hm0 : m ≠ 0 := NeZero.ne m
      rw [hMM]; exact le_Mb (by omega)) σ2 rfl
  refine ⟨σ3, .seq _ _ _ _ _ e1 (.seq _ _ _ _ _ e2 e3), ?_, ?_, ?_⟩
  · rw [i3.get (by decide) (by norm_num), R2.get (by decide) (by norm_num)]; exact hτi
  · rw [i3.get (by decide) (by norm_num), R2.get (by decide) (by norm_num)]; exact hτe
  · refine ⟨fun l => by simpa using i1 l, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [i5, R4, c5, hH]⟩
    · have := i2 (by rw [gdv]; exact h)
      rw [gdv] at this
      unfold dval at this ⊢; simpa using this
    · exact (R1.frA i3 (by decide) (by decide)).frA (ls := [452]) (As := [])
        (fun a ha _ => by simp at ha; simp [ha]) (by decide) (by decide)
    · have F2 := Frame.W4_transG hD R2 (by
        intro a h; apply W4_of_range; simp [LQ, LP] at h; omega) (by decide)
      have F3 := Frame.W4_trans F2 i3 (by decide) (by decide)
      exact Frame.W4_trans F3 (ls := [452]) (As := []) (fun a ha _ => by simp at ha; simp [ha])
        (by decide) (by decide)
    · simp; rw [i3.get (by decide) (by norm_num)]; exact g481
    · simp; rw [i3.get (by decide) (by norm_num)]; exact g482
    · simp; rw [i3.get (by decide) (by norm_num)]; exact g483
    · simp
      rw [ClkSum_succ j hj, ← hfdef, ← hddef]
      have hc := iter_cost m n hmn
      have hx : (j + 1) * (64 * (n + 1) ^ 2 + 2) = j * (64 * (n + 1) ^ 2 + 2) +
          (64 * (n + 1) ^ 2 + 2) := by ring
      simp at c4
      split_ifs at R3 ⊢ with hb
      · rw [show (ClkSum m k j + 2 ^ (rootList d).length) * Kp n =
          ClkSum m k j * Kp n + 2 ^ (rootList d).length * Kp n by ring]; omega
      · rw [add_zero]; omega
end PTSP.P4

end
section
namespace PTSP.P4
open ProportionalTSP.Exact PTSP HState Stmt Cond
open scoped Classical
variable {n m k : ℕ} [NeZero m] [NeZero k]
theorem famN_image_code (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) :
    (famN G w ρ).image code = Proc ρ (Canon G w ρ) (3 ^ m) := by
  rw [Proc_all]; unfold famN; rw [Finset.image_image]; rfl
theorem post4_of_Mk (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
    (σ : HState) (h : Mk ((famN G w ρ).image code) σ) : Post4 G w ρ σ := by
  obtain ⟨m450, m16, mnd, m17⟩ := h
  have hc : ((famN G w ρ).image code).card = (famN G w ρ).card :=
    Finset.card_image_of_injective _ code_inj
  rw [hc] at m450 mnd m17
  refine ⟨fun c => ?_, fun U => ?_, fun c hc' => ?_, m450, mnd, fun i hi => ?_⟩
  · rw [m16]; split_ifs <;> omega
  · rw [m16]
    by_cases h : U ∈ famN G w ρ
    · rw [if_pos (Finset.mem_image_of_mem _ h)]; simp [h]
    · rw [if_neg (fun h' => h (code_inj.mem_finset_image.1 h'))]; simp [h]
  · rw [m16, if_neg]
    intro hm
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.1 hm
    exact absurd (code_lt U) (by omega)
  · obtain ⟨U, hU, he⟩ := Finset.mem_image.1 (m17 i hi)
    exact ⟨U, hU, he.symm⟩
theorem final_cost (n m b fB : ℕ) (hmn : m ≤ n) (σ0 : ℕ) :
    σ0 + 4 * m + 7 + 1 + 3 ^ m * (64 * (n + 1) ^ 2 + 2) + fB * Kp n + 1 ≤
      σ0 + pf n * (3 ^ m + fB) := by
  have h1 := pf_bound1 n
  have h2 := pf_bound2 n
  have h3 : 4 * n + 9 ≤ 3 ^ m * (4 * n + 9) := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
  have h4 : 3 ^ m * (64 * (n + 1) ^ 2 + 2) + 3 ^ m * (4 * n + 9) ≤ 3 ^ m * pf n := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have h5 : fB * Kp n ≤ fB * pf n := Nat.mul_le_mul_left _ (by unfold Kp; omega)
  have h6 : pf n * (3 ^ m + fB) = 3 ^ m * pf n + fB * pf n := by ring
  omega
end PTSP.P4
namespace PTSP
open ProportionalTSP.Exact HState P4 Stmt
open scoped Classical
theorem phase4_pf : Phase4Spec phase4 := by
  intro bt n m k _ _ G w ρ hkm σ₀ henc hP3 hzero
  rintro σ rfl
  set ctx := ctxOf G w
  have hMM : ctx.M = Mb n := rfl
  have hcard : m + k = n := by
    have := Fintype.card_congr ρ; simpa [Fintype.card_sum] using this
  have hmn : m ≤ n := by omega
  have hkn : k ≤ n := by omega
  have henc' := henc
  obtain ⟨-, -, h2, -, -, -, -⟩ := henc'
  have hM1 : 2 ≤ ctx.M := by rw [hMM]; exact le_Mb (by omega)
  set σd := ((((σ.setN 481 1).tick.setN 482 2).tick.setN 483 0).tick.setN 450 0).tick with hσd
  have hd2 : σd.nat 2 = m := by simp [σd, h2]
  obtain ⟨σs, es, s1, s2, s3, s4⟩ := pow3_spec (ctx := ctx) (x := 451) (e := 2) (t := 462) (y := 463)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) σd
    (by rw [hd2, hMM]; exact pow_le_Mb (by norm_num) (by omega)) σd rfl
  rw [hd2] at s1 s3
  have fs : FrL [481, 482, 483, 450, 451, 462, 463] σ σs := by
    intro a ha; simp at ha
    rw [s2 a (by simp [ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2])]
    simp [σd, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1]
  have hWs : Frame W4 σ σs := Frame.W4_trans' (fun a _ => rfl) fs
    (by intro a h; simp at h; apply W4_of_range; omega)
  have es481 : σs.nat 481 = 1 := by rw [s2.get (by simp)]; simp [σd]
  have es482 : σs.nat 482 = 2 := by rw [s2.get (by simp)]; simp [σd]
  have es483 : σs.nat 483 = 0 := by rw [s2.get (by simp)]; simp [σd]
  have es450 : σs.nat 450 = 0 := by rw [s2.get (by simp)]; simp [σd]
  have es16 : ∀ c, σs.arr 16 c = 0 := by
    intro c; rw [arr_def, fs.get (by simp), ← arr_def]; exact hzero 16 (by norm_num) (by norm_num) c
  have es18 : ∀ c, σs.arr 18 c = 0 := by
    intro c; rw [arr_def, fs.get (by simp), ← arr_def]; exact hzero 18 (by norm_num) (by norm_num) c
  have es18n : ∀ c, σs.nat (arrAddr 18 c) = 0 := es18
  have h3M : 3 ^ m ≤ ctx.M := by rw [hMM]; exact pow_le_Mb (by norm_num) (by omega)
  have hloop : HT ctx (fun τ => τ = σs) (outer bt) (fun τ =>
      Post4 G w ρ τ ∧ Frame (Writes 400 600 (List.range' 15 15)) σ τ ∧ τ.out = σ.out ∧
      τ.clk ≤ σs.clk + 1 + 3 ^ m * (64 * (n + 1) ^ 2 + 2) + famBound m k * Kp n + 1) := by
    refine ht_forUp (3 ^ m) (fun i τ => OInv G w ρ σ σs i τ) (by norm_num) (by norm_num)
      (by norm_num) h3M ?_ ?_ ?_
    · rintro τ rfl
      refine ⟨s1, fun l => by simp [es18n], fun _ => ?_, ?_, ?_, by simp [es481], by simp [es482],
        by simp [es483], ?_, by simp [s4, σd]⟩
      · unfold dval; simp [es18n]
      · rw [Proc_zero]
        exact Mk.empty (by simp [es450]) (fun c => by simpa using es16 c)
      · exact Frame.W4_trans' hWs (l := [452]) (fun a ha => by simp at ha; simp [ha])
          (by intro a h; simp at h; subst h; exact W4_of_range (by norm_num))
      · simp [ClkSum_zero]
    · intro j hj
      exact outer_body bt G w ρ σ σs henc hP3 hmn hkn j hj
    · rintro τ ⟨hA, -, hC, hD, -, -, -, hG, hH⟩ _ _
      refine ⟨post4_of_Mk G w ρ τ.tick ?_, hD, by simp [hH], ?_⟩
      · rw [famN_image_code]; exact hC
      · rw [ClkSum_all] at hG; simp; omega
  obtain ⟨σf, ef, f1, f2, f3, f4⟩ := hloop σs rfl
  refine ⟨σf, .seq _ _ _ _ _ (.seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (by omega))
    (.seq _ _ _ _ _ (.nconst _ _ _ (by norm_num) (by omega)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) (.seq _ _ _ _ _
    (.nconst _ _ _ (by norm_num) (Nat.zero_le _)) es)))) ef, f1, f2, f3, ?_⟩
  have hc := final_cost n m 0 (famBound m k) hmn σ.clk
  simp [σd] at s3
  omega
end PTSP

end


