-- Prove2me | Definitions.hex_7a.hex_bd.Def_CCT_SPC_U3
-- name    : CCT_SPC_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:28.035314+00:00
-- url     : https://prove2.me/theorems/7abd152d-f2e7-5ddb-8984-abe6b49629b7
-- title:
--   Schedule-and-packing word program, support unit 3
-- statement:
--   Support unit 3 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `TMLib`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def hfor (i c lim one : Fin NV) (body : HS) : HS :=
  seqs [.setc i 0, .setc c 0, .sub c c lim,
        .loop c (seqs [body, .add i i one, .add c c one])]

def ltI (x y r d : Fin NV) : HS := seqs [.sub d x y, .ite d (.setc r (-1)) (.setc r 0)]

def eqI (x y r d : Fin NV) : HS :=
  seqs [.sub d x y, .ite d (.setc r 0) (.seq (.sub d y x) (.ite d (.setc r 0) (.setc r (-1))))]

variable {K : ℕ}

theorem K_ge_one_of {c : ℤ} (h : |c| ≤ (K : ℤ)) (hc : c ≠ 0) : 1 ≤ K := by
  have : 0 < |c| := abs_pos.mpr hc
  omega

theorem ifor_runs (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : HS) (N : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      IRuns K body B (cost k)
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    IRuns K (hfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 10) (Inv N) := by
  unfold hfor
  let Inv' : ℕ → ISt → Prop := fun k B =>
    Inv k B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have hbody : ∀ k, k < N → ∀ B, Inv' k B →
      IRuns K (seqs [body, .add i i one, .add c c one]) B (cost k + 2) (Inv' (k + 1)) := by
    intro k hk B hB
    obtain ⟨hI, hi, hc, ho⟩ := hB
    refine IRuns.seqs_cons (c1 := cost k) (c2 := 2)
      (P1 := fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)
      (hstep k hk B hI hi hc ho) ?_
    intro B1 h1
    obtain ⟨h1I, h1i, h1c, h1o⟩ := h1
    have ha1 : |B1.v i + B1.v one| ≤ (K : ℤ) := by
      rw [h1i, h1o, abs_le]; constructor <;> omega
    refine IRuns.seqs_cons (c1 := 1) (c2 := 1) (P1 := (· = B1.setv i (B1.v i + B1.v one)))
      (IRuns.add i i one B1 ha1) ?_
    intro B2 e2
    subst e2
    have ha2 : |(B1.setv i (B1.v i + B1.v one)).v c + (B1.setv i (B1.v i + B1.v one)).v one|
        ≤ (K : ℤ) := by
      simp only [ISt.setv_v, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]
      rw [abs_le]; constructor <;> omega
    refine IRuns.seqs_cons (c1 := 1) (c2 := 0) (P1 := (· = _)) (IRuns.add c c one _ ha2) ?_
    intro B3 e3
    subst e3
    refine (IRuns.seqs_nil _).mono (le_refl _) (fun B4 e4 => ?_)
    subst e4
    refine ⟨(hInv _ _ _ (hInv _ _ _ h1I).1).2, ?_, ?_, ?_⟩
    · simp only [ISt.setv_v, if_neg hic, if_true, h1i, h1o]; push_cast; ring
    · simp only [ISt.setv_v, if_true, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]; push_cast; ring
    · simp only [ISt.setv_v, if_neg hoc, if_neg hoi, h1o]
  have hloop := iloop_count (K := K) c (seqs [body, .add i i one, .add c c one]) N
    (fun k => cost k + 2) Inv' (fun k B _ h => h.2.2.1) hbody
  have hK0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  let A1 := A.setv i 0
  let A2 := A1.setv c 0
  let A3 := A2.setv c (A2.v c - A2.v lim)
  have hI3 : Inv' 0 A3 := by
    refine ⟨(hInv _ _ _ (hInv _ _ _ (hInv _ _ _ h0).1).2).2, ?_, ?_, ?_⟩
    · simp [A3, A2, A1, ISt.setv_v, if_neg hic]
    · simp only [A3, A2, A1, ISt.setv_v, if_true, if_neg hlc, if_neg hli, hN]; simp
    · simp only [A3, A2, A1, ISt.setv_v, if_neg hoc, if_neg hoi, hone]
  have hs3 : |A2.v c - A2.v lim| ≤ (K : ℤ) := by
    simp only [A2, A1, ISt.setv_v, if_true, if_neg hlc, if_neg hli, hN]
    rw [abs_le]; constructor <;> omega
  have e : (∑ k ∈ Finset.range N, (cost k + 7)) + 10 =
      cC 0 + (cC 0 + (1 + (((∑ k ∈ Finset.range N, (cost k + 2 + 5)) + 5) + 0))) := by
    have hs : (∑ k ∈ Finset.range N, (cost k + 2 + 5)) = ∑ k ∈ Finset.range N, (cost k + 7) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [cC_0, hs]; omega
  rw [e]
  refine IRuns.seqs_cons (P1 := (· = A1)) (IRuns.setc i 0 A hK0) ?_
  intro B1 e1; subst e1
  refine IRuns.seqs_cons (P1 := (· = A2)) (IRuns.setc c 0 _ hK0) ?_
  intro B2 e2; subst e2
  refine IRuns.seqs_cons (P1 := (· = A3)) (IRuns.sub c c lim _ hs3) ?_
  intro B3 e3; subst e3
  refine IRuns.seqs_cons (P1 := Inv' N) (hloop _ hI3) ?_
  intro B4 h4
  exact (IRuns.seqs_nil _).mono (le_refl _) (fun B5 e5 => e5 ▸ h4.1)

theorem ifor_runs_le (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : HS) (N : ℕ) (cost : ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      IRuns K body B cost
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    IRuns K (hfor i c lim one body) A (N * (cost + 7) + 10) (Inv N) := by
  have := ifor_runs (K := K) i c lim one hic hli hlc body N (fun _ => cost) Inv A hN hone hoi hoc hK
    hInv h0 hstep
  simpa [Finset.sum_const, Finset.card_range] using this

def VOnly (ws : List (Fin NV)) (A B : ISt) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ ∀ z, z ∉ ws → B.v z = A.v z

theorem ltI_runs (x y r d : Fin NV) (A : ISt) (h : |A.v x - A.v y| ≤ (K : ℤ)) (hK : 6 ≤ K) :
    IRuns K (ltI x y r d) A 20
      (fun B => B.v r = (if A.v x < A.v y then -1 else 0) ∧ VOnly [r, d] A B) := by
  unfold ltI
  have h1 : |(-1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  have h0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  let A1 := A.setv d (A.v x - A.v y)
  refine IRuns.seqs_cons (c1 := 1) (c2 := 19) (P1 := (· = A1)) (IRuns.sub d x y A h) ?_
  intro B1 e1; subst e1
  have hd : A1.v d = A.v x - A.v y := by simp [A1]
  refine IRuns.seqs_cons (c1 := 19) (c2 := 0)
    (P1 := fun B => B.v r = (if A.v x < A.v y then -1 else 0) ∧ VOnly [r, d] A B) ?_ ?_
  · refine (IRuns.ite (ca := cC (-1)) (cb := cC 0)
      (fun hc => (IRuns.setc r (-1) _ h1).mono (le_refl _) (fun B e => ?_))
      (fun hc => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_))).mono
      (by rw [cC_m1, cC_0]; omega) (fun B hB => hB)
    · subst e; rw [hd] at hc
      refine ⟨by simp only [ISt.setv_v, if_true, if_pos (show A.v x < A.v y by omega)], rfl, rfl, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [A1, ISt.setv_v, hz.1, hz.2]
    · subst e; rw [hd] at hc
      refine ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x < A.v y by omega)], rfl, rfl, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [A1, ISt.setv_v, hz.1, hz.2]
  · intro B hB; exact (IRuns.seqs_nil _).mono (le_refl _) (fun B' e => e ▸ hB)

theorem eqI_runs (x y r d : Fin NV) (hxd : x ≠ d) (hyd : y ≠ d) (A : ISt)
    (h : |A.v x - A.v y| ≤ (K : ℤ)) (hK : 6 ≤ K) :
    IRuns K (eqI x y r d) A 40
      (fun B => B.v r = (if A.v x = A.v y then -1 else 0) ∧ VOnly [r, d] A B) := by
  unfold eqI
  have h1 : |(-1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  have h0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  have h' : |A.v y - A.v x| ≤ (K : ℤ) := by rw [abs_sub_comm]; exact h
  let A1 := A.setv d (A.v x - A.v y)
  refine IRuns.seqs_cons (c1 := 1) (c2 := 39) (P1 := (· = A1)) (IRuns.sub d x y A h) ?_
  intro B1 e1; subst e1
  have hd : A1.v d = A.v x - A.v y := by simp [A1]
  have fr : ∀ (B : ISt) (w1 w2 : ℤ), B = (A1.setv d w1).setv r w2 ∨ B = A1.setv r w2 →
      VOnly [r, d] A B := by
    intro B w1 w2 hB
    rcases hB with rfl | rfl <;> refine ⟨rfl, rfl, fun z hz => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz <;>
      simp [A1, ISt.setv_v, hz.1, hz.2]
  refine IRuns.seqs_cons (c1 := 39) (c2 := 0)
    (P1 := fun B => B.v r = (if A.v x = A.v y then -1 else 0) ∧ VOnly [r, d] A B) ?_ ?_
  · refine (IRuns.ite (ca := cC 0) (cb := 1 + (max (cC 0) (cC (-1)) + 5))
      (fun hc => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_)) (fun hc => ?_)).mono
      (by rw [cC_m1, cC_0]; omega) (fun B hB => hB)
    · subst e; rw [hd] at hc
      exact ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x = A.v y by omega)], fr _ 0 0 (Or.inr rfl)⟩
    · rw [hd] at hc
      let A2 := A1.setv d (A1.v y - A1.v x)
      refine IRuns.seq (c1 := 1) (P1 := (· = A2)) (IRuns.sub d y x A1 (by simpa [A1, hxd, hyd] using h')) ?_
      intro B2 e2; subst e2
      have hd2 : A2.v d = A.v y - A.v x := by simp [A2, A1, hxd, hyd]
      refine IRuns.ite (fun hc2 => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_))
        (fun hc2 => (IRuns.setc r (-1) _ h1).mono (le_refl _) (fun B e => ?_))
      · subst e; rw [hd2] at hc2
        exact ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x = A.v y by omega)], fr _ _ 0 (Or.inl rfl)⟩
      · subst e; rw [hd2] at hc2
        exact ⟨by simp only [ISt.setv_v, if_true, if_pos (show A.v x = A.v y by omega)], fr _ _ (-1) (Or.inl rfl)⟩
  · intro B hB; exact (IRuns.seqs_nil _).mono (le_refl _) (fun B' e => e ▸ hB)

end ChenCapacityTerminals.Exact.HV


end


