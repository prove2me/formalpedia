-- Prove2me | Definitions.hex_30.hex_b9.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_E
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:13:18.935455+00:00
-- url     : https://prove2.me/theorems/30b98f0d-820a-4a7b-9d33-46dedda5765a
-- title:
--   Attempt loop and output selection of the Theorem 2.2 algorithm
-- statement:
--   Library part E for the composition of Theorem 2.2.
--
--   Attempt $k<AB$ decodes a hash $(\alpha,\beta)$ from tape bits $2uk,\dots,2uk+2u-1$, writes the input `attWords z τ (k/B) α β`, and calls the attempt program. The loop remembers the last attempt whose output is not *no solution*. The output phase copies the chosen frame to a clean frame.
--
--   **Formalization Note** All statements are proved.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_00.hex_5a.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_D

namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

def Ag (σs σ : St) (E : List ℕ) (T : ℕ) : Prop :=
  (∀ x, x ∉ E → σ 1 x = σs 1 x) ∧ (∀ t i, t ≠ 1 → t ≠ T → σ t i = σs t i)

theorem Ag.refl (σ : St) (E : List ℕ) (T : ℕ) : Ag σ σ E T := ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem Ag.trans {σs σ σ' : St} {E : List ℕ} {T : ℕ} (h : Ag σs σ E T) (h' : Ag σ σ' E T) :
    Ag σs σ' E T := ⟨fun x hx => (h'.1 x hx).trans (h.1 x hx),
  fun t i ht hT => (h'.2 t i ht hT).trans (h.2 t i ht hT)⟩

theorem Ag.of_ragr {σ σ' : St} {E E' : List ℕ} {T : ℕ} (h : RAgr σ σ' E')
    (hE : ∀ x ∈ E', x ∈ E) (hf : ∀ t i, t ≠ 1 → t ≠ T → σ' t i = σ t i) : Ag σ σ' E T :=
  ⟨fun x hx => h x (fun h' => hx (hE x h')), hf⟩

theorem Ag.of_runOps (low : ℕ → ℤ) (os : List Op) (σ : St) {E : List ℕ} {T : ℕ}
    (hE : ∀ o ∈ os, o.isReg = true) (hr : ∀ x, x ∉ E → runOps low os σ 1 x = σ 1 x) :
    Ag σ (runOps low os σ) E T :=
  ⟨hr, fun t i ht _ => runOps_frame low os hE σ ht i⟩

theorem Kregs.updFr {L : ℕ} {σ : St} (h : Kregs L σ) {t : ℕ} (ht : t ≠ 1) (f : ℕ → ℤ) :
    Kregs L (Function.update σ t f) :=
  h.agr (E := []) (fun x _ => by rw [Function.update_of_ne (Ne.symm ht)]) (by decide)

theorem vupd_fr (σ : St) (t i t' : ℕ) (v : ℤ) (h : t' ≠ t) : vupd σ t i v t' = σ t' := by
  funext i'; exact vupd_ne_t σ t i t' i' v h

theorem Ag.weak {σs σ : St} {E : List ℕ} (h : Ag σs σ E 1) (T : ℕ) : Ag σs σ E T :=
  ⟨h.1, fun t i ht _ => h.2 t i ht ht⟩

def attE : List ℕ := [30, 31, 35, 36, 24, 38, 37, 32, 33, 21, 22, 23, 39, 20]
def attE0 : List ℕ := [30, 31, 35, 36, 24, 38, 37, 32, 33, 21, 22, 23, 39]

theorem Ag.mono {σs σ : St} {E E' : List ℕ} {T : ℕ} (h : Ag σs σ E T) (hE : ∀ x ∈ E, x ∈ E') :
    Ag σs σ E' T := ⟨fun x hx => h.1 x (fun h' => hx (hE x h')), h.2⟩

def alphaZ (ω : ℕ → Bool) (u j : ℕ) : ℤ := ∑ i ∈ Finset.range u, bitv (ω (2 * u * j + i)) * 2 ^ i
def betaZ (ω : ℕ → Bool) (u j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range u, bitv (ω (2 * u * j + u + i)) * 2 ^ i

def attIn (inp : List ℤ) (ω : ℕ → Bool) (u B j : ℕ) : List ℤ :=
  inp ++ [((j / B : ℕ) : ℤ), alphaZ ω u j, betaZ ω u j]

def at1 : List Op := [.add 30 28 43, .div 31 28 17, .mul 35 42 28, .add 36 16 44, .set 24 0,
  .set 38 1]
def at2 : List Op := [.add 32 24 44, .add 36 16 44, .set 24 0, .set 38 1]
def at3 : List Op := [.add 33 24 44, .set 21 1, .add 22 10 44]
def at4 : List Op := [.wr 30 48 31, .wr 30 49 32, .wr 30 41 33, .wr 30 44 41]
def at5 : List Op := [.rd 39 30 11]
def bitsL : Block := bitsLoop 14 35 36 37 24 38 11

def attBody (Q : Program) : Block :=
  ((((opsB at1).seq bitsL).seq ((opsB at2).seq bitsL)).seq
    (((opsB at3).seq (fcopy 12 30 21 22 23 11)).seq (opsB at4))).seq
    (((vCall Q 30).seq (opsB at5)).seq (vIte 39 (opsB [.add 20 30 44]) Block.skip))

theorem bitv_01 (b : Bool) : bitv b = 0 ∨ bitv b = 1 := by unfold bitv; split_ifs <;> simp

theorem bitsum_lt (ω : ℕ → Bool) (b u : ℕ) :
    0 ≤ ∑ i ∈ Finset.range u, bitv (ω (b + i)) * 2 ^ i ∧
    ∑ i ∈ Finset.range u, bitv (ω (b + i)) * 2 ^ i < 2 ^ u :=
  bitsum_bounds (fun i => bitv (ω (b + i))) (fun i => bitv_01 _) u

section Body
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

def attG (inp : List ℤ) (ω : ℕ → Bool) (u B M k : ℕ) (σ : St) : Prop :=
  Kregs inp.length σ ∧ σ 1 16 = u ∧ σ 1 17 = B ∧ σ 1 42 = 2 * (u : ℤ) ∧ σ 1 28 = k ∧
    (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧ (∀ i, σ 2 i = initMem inp i) ∧
    (∀ i, σ (7 + k) i = 0)

theorem VT_att_12 (inp : List ℤ) (u B M V Wb Pu k : ℕ) (hk : k < M) (hK : 7 + M < K)
    (hPu : 2 ^ u ≤ Pu) (hV : 2 * u * M + 2 * u + Pu + M + B + inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) (hWu : u + 3 ≤ Wb) :
    VT K low ω ((opsB at1).seq bitsL) (attG inp ω u B M k)
      (fun σs σ => Ag σs σ attE0 1 ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧
        σ 1 31 = ((k / B : ℕ) : ℤ) ∧ σ 1 24 = alphaZ ω u k ∧ σ 1 35 = ((2 * u * k + u : ℕ) : ℤ))
      (fun _ => 6 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hku : 2 * u * k + 2 * u ≤ 2 * u * M := by
    have := Nat.mul_le_mul_left (2 * u) (show k + 1 ≤ M by omega); linarith
  have h1 := (VT_ops (K := K) (low := low) (ω := ω) Wb at1 (by decide)).strengthen
    (attG inp ω u B M k) (fun σ ⟨hkr, h16, h17, h42, h28, _⟩ => by
      obtain ⟨-, -, -, -, -, -, -, k43, -, -, -, -, -, k44⟩ := hkr
      simp only [at1, okOps, Op.ok, Op.sem, vupd_reg_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, h16, h17, h42, h28, k43, k44]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, trivial⟩ <;>
        (apply hwl; norm_cast; omega))
  have h2 := VT_bitsLoop (K := K) (low := low) (ω := ω) (rT := 14) (rC := 35) (rR := 36) (rV := 37)
    (rA := 24) (rP := 38) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    4 (2 * u * k) u Wb (by norm_num) (by omega)
    ⟨by apply hwl; norm_cast; omega, by apply hwl; norm_cast; omega, hWu⟩
  have hs := VT_seq h1 h2 (fun σ σ' hP ⟨_, e⟩ => by
    subst e
    obtain ⟨hkr, h16, h17, h42, h28, h4, _⟩ := hP
    obtain ⟨-, k11, -, -, k14, -, -, k43, -, -, -, -, -, k44⟩ := hkr
    simp only [at1, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h16, h17, h42, h28, k43, k44, k11, k14]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> try first | rfl | (push_cast; ring) | norm_num
    simp only [vupd_ne_t _ _ _ _ _ _ (show (4 : ℕ) ≠ 1 by decide), h4]
    split_ifs <;> simp [bitv_01])
    (fun _ => 6 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [at1, List.length_cons, List.length_nil]; push_cast; linarith)
  refine hs.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hsum, hfr, hag, h35, -⟩
  subst e
  obtain ⟨hkr, h16, h17, h42, h28, h4, _⟩ := hP
  have hkr' := hkr
  obtain ⟨-, k11, -, -, k14, -, -, k43, -, -, -, -, -, k44⟩ := hkr'
  have r : ∀ x, x ∉ [30, 31, 35, 36, 24, 38] → runOps low at1 σ 1 x = σ 1 x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [at1, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.1, vupd_reg_ne _ _ _ _ hx.2.1,
      vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2.1,
      vupd_reg_ne _ _ _ _ hx.2.2.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2.2.2]
  have ag1 : Ag σ (runOps low at1 σ) attE0 1 :=
    Ag.of_runOps low at1 σ (by decide) (fun x hx => r x (fun h' => hx (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'; simp only [attE0, List.mem_cons,
        List.not_mem_nil, or_false]; omega)))
  have ag2 : Ag (runOps low at1 σ) σ'' attE0 1 :=
    Ag.of_ragr hag (by decide) (fun t i ht _ => hfr t i ht)
  have v : ∀ x : ℕ, x ∈ [30, 31] → σ'' 1 x = runOps low at1 σ 1 x := fun x hx =>
    hag x (by simp at hx; rcases hx with rfl | rfl <;> decide)
  refine ⟨ag1.trans ag2, ?_, ?_, ?_, ?_⟩
  · rw [v 30 (by simp)]
    simp only [at1, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h28, k43]
    push_cast; ring
  · rw [v 31 (by simp)]
    simp only [at1, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h28, h17]
    push_cast; rfl
  · rw [hsum]
    unfold alphaZ
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [runOps_frame low at1 (by decide) _ (by decide), h4,
      if_pos (lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by omega))]
  · rw [h35]; push_cast; ring

theorem alphaZ_bd (ω : ℕ → Bool) (u k : ℕ) : 0 ≤ alphaZ ω u k ∧ alphaZ ω u k < 2 ^ u :=
  bitsum_lt ω (2 * u * k) u

theorem betaZ_bd (ω : ℕ → Bool) (u k : ℕ) : 0 ≤ betaZ ω u k ∧ betaZ ω u k < 2 ^ u :=
  bitsum_lt ω (2 * u * k + u) u

theorem natAbs_le_of_bd {x : ℤ} {u Pu V : ℕ} (h0 : 0 ≤ x) (h1 : x < 2 ^ u) (hPu : 2 ^ u ≤ Pu)
    (hV : Pu ≤ V) : x.natAbs ≤ V := by
  have : ((2 ^ u : ℕ) : ℤ) = 2 ^ u := by push_cast; rfl
  omega

theorem VT_att_34 (L u M V Wb Pu k : ℕ) (hk : k < M) (hK : 7 + M < K)
    (hPu : 2 ^ u ≤ Pu) (hV : 2 * u * M + 2 * u + Pu + M + L + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) (hWu : u + 3 ≤ Wb) :
    VT K low ω ((opsB at2).seq bitsL)
      (fun σ => Kregs L σ ∧ σ 1 16 = u ∧ (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧
        σ 1 24 = alphaZ ω u k ∧ σ 1 35 = ((2 * u * k + u : ℕ) : ℤ))
      (fun σ σ' => RAgr σ σ' [32, 36, 24, 38, 35, 37] ∧ (∀ t i, t ≠ 1 → σ' t i = σ t i) ∧
        σ' 1 32 = alphaZ ω u k ∧ σ' 1 24 = betaZ ω u k)
      (fun _ => 4 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hku : 2 * u * k + 2 * u ≤ 2 * u * M := by
    have := Nat.mul_le_mul_left (2 * u) (show k + 1 ≤ M by omega); linarith
  obtain ⟨a0, a1⟩ := alphaZ_bd ω u k
  have h1 := (VT_ops (K := K) (low := low) (ω := ω) Wb at2 (by decide)).strengthen
    (fun σ => Kregs L σ ∧ σ 1 16 = u ∧ (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧
        σ 1 24 = alphaZ ω u k ∧ σ 1 35 = ((2 * u * k + u : ℕ) : ℤ))
    (fun σ ⟨hkr, h16, _, h24, _⟩ => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩ := hkr
      simp only [at2, okOps, Op.ok, Op.sem, vupd_reg_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, h16, h24, k44]
      refine ⟨⟨hwl _ (natAbs_le_of_bd a0 a1 hPu (by omega)), ?_⟩, ⟨?_, ?_⟩, ?_, ?_, trivial⟩ <;>
        (apply hwl; norm_cast; omega))
  have h2 := VT_bitsLoop (K := K) (low := low) (ω := ω) (rT := 14) (rC := 35) (rR := 36) (rV := 37)
    (rA := 24) (rP := 38) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    4 (2 * u * k + u) u Wb (by norm_num) (by omega)
    ⟨by apply hwl; norm_cast; omega, by apply hwl; norm_cast; omega, hWu⟩
  have hs := VT_seq h1 h2 (fun σ σ' hP ⟨_, e⟩ => by
    subst e
    obtain ⟨hkr, h16, h4, h24, h35⟩ := hP
    obtain ⟨-, k11, -, -, k14, -, -, -, -, -, -, -, -, k44⟩ := hkr
    simp only [at2, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h16, h35, k44, k11, k14]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> try first | rfl | (push_cast; ring) | norm_num
    simp only [vupd_ne_t _ _ _ _ _ _ (show (4 : ℕ) ≠ 1 by decide), h4]
    split_ifs <;> simp [bitv_01])
    (fun _ => 4 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [at2, List.length_cons, List.length_nil]; push_cast; linarith)
  refine hs.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hsum, hfr, hag, -, -⟩
  subst e
  obtain ⟨hkr, h16, h4, h24, h35⟩ := hP
  have r : RAgr σ (runOps low at2 σ) [32, 36, 24, 38, 35, 37] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    simp only [at2, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.1, vupd_reg_ne _ _ _ _ hx.2.1,
      vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2.1]
  refine ⟨r.trans (hag.mono (by decide)), fun t i ht => ?_, ?_, ?_⟩
  · rw [hfr t i ht, runOps_frame low at2 (by decide) _ ht]
  · rw [hag 32 (by decide)]
    simp only [at2, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h24, hkr.reg.2.2.2.2.2.2.2.2.2.2.2.2.2]
    ring
  · rw [hsum]
    unfold betaZ
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [runOps_frame low at2 (by decide) _ (by decide), h4,
      if_pos (lt_of_lt_of_le (Nat.add_lt_add_left hi _) (by omega))]

theorem initMem_app3 (inp : List ℤ) (w a b : ℤ) (i : ℕ) :
    initMem (inp ++ [w, a, b]) i = if i = 0 then ((inp.length + 3 : ℕ) : ℤ)
      else if i ≤ inp.length then initMem inp i else if i = inp.length + 1 then w
      else if i = inp.length + 2 then a else if i = inp.length + 3 then b else 0 := by
  rcases i with _ | j
  · simp [initMem]
  · simp only [initMem, List.getD_eq_getElem?_getD, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false]
    rw [List.getElem?_append]
    split_ifs with h1 h2 h3 h4 h5 <;> simp_all <;> (try omega)
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem VT_att_567 (inp : List ℤ) (V Wb k : ℕ) (w a b : ℤ) (hL : 2 ≤ inp.length)
    (hK : 8 * inp.length + 20 + k ≤ K) (hinp : ∀ i, (initMem inp i).natAbs ≤ V)
    (hw : w.natAbs ≤ V) (ha : a.natAbs ≤ V) (hb : b.natAbs ≤ V)
    (hV : 8 * inp.length + 20 + k ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω ((((opsB at3).seq (fcopy 12 30 21 22 23 11))).seq (opsB at4))
      (fun σ => Kregs inp.length σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ σ 1 31 = w ∧ σ 1 32 = a ∧
        σ 1 24 = b ∧ (∀ i, σ 2 i = initMem inp i) ∧ (∀ i, σ (7 + k) i = 0))
      (fun σ σ' => RAgr σ σ' [33, 21, 22, 23] ∧ (∀ t i, t ≠ 1 → t ≠ 7 + k → σ' t i = σ t i) ∧
        ∀ i, σ' (7 + k) i = initMem (inp ++ [w, a, b]) i)
      (fun _ => 3 * U K Wb + (inp.length * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        4 * U K Wb) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  let P0 : St → Prop := fun σ => Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ σ 1 31 = w ∧
    σ 1 32 = a ∧ σ 1 24 = b ∧ (∀ i, σ 2 i = initMem inp i) ∧ (∀ i, σ (7 + k) i = 0)
  have h1 := (VT_ops (K := K) (low := low) (ω := ω) Wb at3 (by decide)).strengthen P0
    (fun σ ⟨hkr, _, _, _, h24, _⟩ => by
      obtain ⟨k10, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩ := hkr
      simp only [at3, okOps, Op.ok, Op.sem, vupd_reg_ne, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, h24, k44, k10]
      exact ⟨⟨hwl _ hb, hwl _ (by simp)⟩, hwl _ (by simp; omega),
        ⟨hwl _ (by simp; omega), hwl _ (by simp)⟩, trivial⟩)
  have h2 := VT_fcopy (K := K) (low := low) (ω := ω) (rs := 12) (rd := 30) (rC := 21) (rR := 22)
    (rV := 23) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 2 (7 + k) 1 L Wb (by norm_num) (by omega) (by omega) (by omega) (by omega)
    ⟨hwl _ (by simp; omega), hwl _ (by simp; omega), hwl _ (by simp; omega)⟩
  have hs := VT_seq h1 h2 (fun σ σ' hP ⟨_, e⟩ => by
    subst e
    obtain ⟨hkr, h30, _, _, _, h2, _⟩ := hP
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, -, -, -, -, k44⟩ := hkr
    simp only [at3, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h30, k44, k11, k12, k10]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i _ _ => ?_⟩ <;> try first | rfl | (push_cast; ring) | norm_num
    simp only [vupd_ne_t _ _ _ _ _ _ (show (2 : ℕ) ≠ 1 by decide), h2]
    exact hwl _ (hinp i))
    (fun _ => 3 * U K Wb + (L * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [at3, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs' := hs.conseq (fun σ h => h) (Q' := fun σ σ' => P0 σ ∧ RAgr σ σ' [33, 21, 22, 23] ∧
      σ' 1 33 = b ∧ (∀ t i, t ≠ 1 → t ≠ 7 + k → σ' t i = σ t i) ∧
      (∀ i, 1 ≤ i → i < 1 + L → σ' (7 + k) i = initMem inp i) ∧
      (∀ i, ¬ (1 ≤ i ∧ i < 1 + L) → σ' (7 + k) i = 0)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr, hag, -, -⟩
    subst e
    have hP' := hP
    obtain ⟨hkr, _, _, _, h24, h2, h7⟩ := hP'
    have r : RAgr σ (runOps low at3 σ) [33, 21, 22, 23] := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp only [at3, runOps, Op.sem, vupd_reg_ne _ _ _ _ hx.1, vupd_reg_ne _ _ _ _ hx.2.1,
        vupd_reg_ne _ _ _ _ hx.2.2.1]
    have f : ∀ t i, t ≠ 1 → runOps low at3 σ t i = σ t i := fun t i ht =>
      runOps_frame low at3 (by decide) σ ht i
    refine ⟨hP, r.trans (hag.mono (by decide)), ?_, fun t i ht ht7 => ?_, fun i h1 h2' => ?_,
      fun i hi => ?_⟩
    · rw [hag 33 (by decide)]
      simp only [at3, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, h24, hkr.reg.2.2.2.2.2.2.2.2.2.2.2.2.2]
      ring
    · rw [hfr t i ht (by omega), f t i ht]
    · rw [hcp i h1 h2', f 2 i (by decide), h2]
    · rw [hfr _ i (by omega) (by omega), f _ i (by omega), h7])
    (fun _ _ => le_rfl)
  have h3 := VT_ops (K := K) (low := low) (ω := ω) Wb at4 (by decide)
  have hs2 := VT_seq hs' h3 (fun σ σ' hP ⟨⟨hkr, h30, h31, h32, _⟩, hag, h33, _⟩ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, k48, k49, k41, k44⟩ := hkr
    have g : ∀ x ∈ [30, 31, 32, 48, 49, 41, 44], σ' 1 x = σ 1 x := fun x hx => hag x (by
      simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    simp only [at4, okOps, Op.ok, Op.sem, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ 7 + k by omega),
      g 30 (by simp), g 31 (by simp), g 32 (by simp), g 48 (by simp), g 49 (by simp),
      g 41 (by simp), g 44 (by simp), h30, h31, h32, h33, k48, k49, k41, k44,
      Int.toNat_natCast, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ k + 7 by omega)]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, trivial⟩ <;>
      first | omega | exact hwl _ hw | exact hwl _ ha | exact hwl _ hb |
        (apply hwl; norm_cast; omega) | (apply hwl; simp))
    (fun _ => 3 * U K Wb + (L * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + 4 * U K Wb)
    (fun _ _ _ _ => by simp only [at4, List.length_cons, List.length_nil]; push_cast; linarith)
  refine hs2.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' _ ⟨σ', ⟨⟨hkr, h30, h31, h32, _⟩, hag, h33, hfr, hcp, hz⟩, rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, k48, k49, k41, k44⟩ := hkr
  have g : ∀ x ∈ [30, 31, 32, 48, 49, 41, 44], σ' 1 x = σ 1 x := fun x hx => hag x (by
    simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have e : runOps low at4 σ' = vupd (vupd (vupd (vupd σ' (k + 7) (L + 1) w) (k + 7) (L + 2) a)
      (k + 7) (L + 3) b) (k + 7) 0 ((L + 3 : ℕ) : ℤ) := by
    simp only [at4, runOps, Op.sem, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ 7 + k by omega),
      g 30 (by simp), g 31 (by simp), g 32 (by simp), g 48 (by simp), g 49 (by simp),
      g 41 (by simp), g 44 (by simp), h30, h31, h32, h33, k48, k49, k41, k44,
      Int.toNat_natCast, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ k + 7 by omega)]
    have e1 : ((L : ℤ) + 1).toNat = L + 1 := by omega
    have e2 : ((L : ℤ) + 2).toNat = L + 2 := by omega
    have e3 : ((L : ℤ) + 3).toNat = L + 3 := by omega
    rw [e1, e2, e3]; push_cast; rfl
  rw [e]
  refine ⟨fun x hx => ?_, fun t i ht ht7 => ?_, fun i => ?_⟩
  · simp only [vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ k + 7 by omega)]; exact hag x hx
  · simp only [vupd_ne_t _ _ _ _ _ _ (show t ≠ k + 7 by omega)]; exact hfr t i ht ht7
  · rw [initMem_app3, show 7 + k = k + 7 by ring]
    simp only [vupd_apply, true_and]
    have hcp' := hcp; have hz' := hz
    rw [show 7 + k = k + 7 by ring] at hcp' hz'
    split_ifs <;> first | omega | rfl | (rw [hcp' i (by omega) (by omega)]) | exact hz' i (by omega)

theorem VT_att_8910 (L V Wb k : ℕ) (hK : k + 8 ≤ K) (hV : k + 8 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hW : 10 ≤ Wb) {Q : Program} (hQ : Deterministic Q) {ai out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape ai out) (hct : CostWithin Q blankTape ai T)
    (hsh : out = [0] ∨ ∃ rest, out = 1 :: rest) :
    VT K low ω (((vCall Q 30).seq (opsB at5)).seq (vIte 39 (opsB [.add 20 30 44]) Block.skip))
      (fun σ => Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ ∀ i, σ (7 + k) i = initMem ai i)
      (fun σ σ' => RAgr σ σ' [39, 20] ∧ (∀ t i, t ≠ 1 → t ≠ 7 + k → σ' t i = σ t i) ∧
        outputOf ⟨0, σ' (7 + k), 0, 0⟩ = out ∧ (0 < σ' (7 + k) 1 → σ' 1 20 = ((k + 7 : ℕ) : ℤ)) ∧
        (σ' (7 + k) 1 ≤ 0 → σ' 1 20 = σ 1 20))
      (fun _ => (3 * Pc K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T) + U K Wb +
        (5 * Pc K Wb + U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hT := costWithin_nonneg hct
  have hne : out ≠ [] := by rcases hsh with h | ⟨r, h⟩ <;> rw [h] <;> simp
  have hm : ∀ f : ℕ → ℤ, outputOf ⟨0, f, 0, 0⟩ = out → (f 1 = 0 ∨ f 1 = 1) ∧
      (0 < f 1 ↔ out ≠ [0]) := fun f hf => by
    obtain ⟨-, hi⟩ := outputOf_frame hf hne
    have := hi 0 (List.length_pos_iff.mpr hne)
    rcases hsh with h | ⟨r, h⟩ <;> subst h <;> simp at this <;> rw [this] <;> simp
  have hc := (VT_call (K := K) (low := low) (ω := ω) hQ ho hct (rg := 30) (by norm_num)).conseq
    (P' := fun σ => Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ ∀ i, σ (7 + k) i = initMem ai i)
    (Q' := fun σ σ' => Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ ∃ qm, σ' = Function.update σ (7 + k) qm ∧
      outputOf ⟨0, qm, 0, 0⟩ = out)
    (C' := fun _ => 3 * Pc K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T)
    (fun σ ⟨_, h30, h7⟩ => by
      rw [h30]; refine ⟨by push_cast; omega, by push_cast; omega, fun i => ?_⟩
      rw [Int.toNat_natCast, show k + 7 = 7 + k by ring]; exact h7 i)
    (fun σ σ' ⟨hk, h30, _⟩ ⟨qm, e, ho⟩ => by
      rw [h30, Int.toNat_natCast, show k + 7 = 7 + k by ring] at e
      exact ⟨hk, h30, qm, e, ho⟩)
    (fun σ ⟨_, h30, _⟩ => by
      rw [h30]
      have : wordLen (((k + 7 : ℕ) : ℤ)) ≤ Wb := hwl _ (by simp; omega)
      have := Nat.cast_le (α := ℝ) |>.mpr (Pc_mono (K := K) this); linarith)
  have h5 := VT_ops (K := K) (low := low) (ω := ω) Wb at5 (by decide)
  have hs := VT_seq hc h5 (fun σ σ' _ ⟨hk, h30, qm, e, hq⟩ => by
    subst e
    obtain ⟨-, k11, -⟩ := hk
    simp only [at5, okOps, Op.ok, Function.update_of_ne (show (1 : ℕ) ≠ 7 + k by omega), h30,
      k11, Int.toNat_natCast, show k + 7 = 7 + k by ring, Function.update_self, Int.reduceToNat]
    have := (hm qm hq).1
    refine ⟨⟨by omega, by push_cast; omega, by norm_num, hwl _ (by simp; omega), hwl _ (by simp; omega),
      hwl _ (by omega)⟩, trivial⟩)
    (fun _ => (3 * Pc K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T) + U K Wb)
    (fun _ _ _ _ => by simp only [at5, List.length_cons, List.length_nil]; push_cast; linarith)
  have hb1 := (VT_ops (K := K) (low := low) (ω := ω) Wb [.add 20 30 44] (by decide)).strengthen
    (fun σ => (Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ (σ 1 39 = 0 ∨ σ 1 39 = 1)) ∧ 0 < σ 1 39)
    (fun σ ⟨⟨hk, h30, _⟩, _⟩ => by
      simp only [okOps, Op.ok, h30, hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact ⟨⟨hwl _ (by simp; omega), hwl _ (by simp)⟩, trivial⟩)
  have hb2 := (VT_skip (K := K) (low := low) (ω := ω)).strengthen
    (fun σ => (Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ (σ 1 39 = 0 ∨ σ 1 39 = 1)) ∧ σ 1 39 ≤ 0)
    (fun _ _ => trivial)
  have hite := VT_ite (K := K) (low := low) (ω := ω) (r := 39) (by norm_num) hb1 hb2
    (P := fun σ => Kregs L σ ∧ σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ (σ 1 39 = 0 ∨ σ 1 39 = 1))
    (fun σ h h' => ⟨h, h'⟩) (fun σ h h' => ⟨h, h'⟩)
  have key : ∀ σ qm, Kregs L σ → σ 1 30 = ((k + 7 : ℕ) : ℤ) →
      runOps low at5 (Function.update σ (7 + k) qm) =
        vupd (Function.update σ (7 + k) qm) 1 39 (qm 1) := fun σ qm hk h30 => by
    simp only [at5, runOps, Op.sem, Function.update_of_ne (show (1 : ℕ) ≠ 7 + k by omega), h30,
      hk.reg.2.1, Int.toNat_natCast, show k + 7 = 7 + k by ring, Function.update_self,
      Int.reduceToNat]
  have hs2 := VT_seq hs hite (fun σ σ' _ ⟨σ1, ⟨hk, h30, qm, e1, hq⟩, e2⟩ => by
    subst e1; rw [e2, key σ qm hk h30]
    have hq1 := (hm qm hq).1
    refine ⟨(hk.updFr (by omega) qm).upd (by decide) _, ?_, ?_⟩
    · rw [vupd_reg_ne _ _ _ _ (by decide), Function.update_of_ne (by omega), h30]
    · rw [vupd_same]; exact hq1)
    (fun _ => (3 * Pc K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T) + U K Wb +
        (5 * Pc K Wb + U K Wb)) (by
    rintro σ σ' _ ⟨σ1, ⟨hk, h30, qm, e1, hq⟩, e2⟩
    subst e1; rw [e2, key σ qm hk h30, vupd_same]
    have hq1 := (hm qm hq).1
    have hw : wordLen (qm 1) ≤ Wb := hwl _ (by omega)
    have := Nat.cast_le (α := ℝ) |>.mpr (Pc_mono (K := K) hw)
    have hPn := Pc_mono (K := K) hw
    split_ifs <;> simp [at5] <;> first | linarith | omega)
  refine hs2.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' _ ⟨σ2, ⟨σ1, ⟨hk, h30, qm, e1, hq⟩, e2⟩, hbr⟩
  subst e1; rw [key σ qm hk h30] at e2; subst e2
  have hq2 := hm qm hq
  have fr : ∀ t i, t ≠ 1 → t ≠ 7 + k →
      vupd (Function.update σ (7 + k) qm) 1 39 (qm 1) t i = σ t i := fun t i ht ht7 => by
    rw [vupd_ne_t _ _ _ _ _ _ ht, Function.update_of_ne ht7]
  have f7 : vupd (Function.update σ (7 + k) qm) 1 39 (qm 1) (7 + k) = qm := by
    funext i; rw [vupd_ne_t _ _ _ _ _ _ (by omega), Function.update_self]
  have rg : ∀ x, x ≠ 39 → vupd (Function.update σ (7 + k) qm) 1 39 (qm 1) 1 x = σ 1 x :=
    fun x hx => by rw [vupd_reg_ne _ _ _ _ hx, Function.update_of_ne (by omega)]
  rcases hbr with ⟨hpos, -, rfl⟩ | ⟨hneg, -, rfl⟩
  · simp only [runOps, Op.sem]
    refine ⟨fun x hx => ?_, fun t i ht ht7 => ?_, ?_, fun _ => ?_, fun h => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2, rg x hx.1]
    · rw [vupd_ne_t _ _ _ _ _ _ ht, fr t i ht ht7]
    · rw [vupd_fr _ _ _ _ _ (by omega), f7]; exact hq
    · rw [vupd_same]
      rw [rg 30 (by decide), rg 44 (by decide), h30, hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2, add_zero]
    · exfalso; rw [vupd_fr _ _ _ _ _ (by omega), f7] at h
      rw [vupd_same] at hpos; omega
  · refine ⟨fun x hx => ?_, fr, by rw [f7]; exact hq, fun h => ?_, fun _ => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      exact rg x hx.1
    · rw [f7] at h; rw [vupd_same] at hneg; omega
    · exact rg 20 (by decide)

def attCost (K Wb L u : ℕ) (T : ℝ) : ℝ :=
  6 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
  (4 * U K Wb + (u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb)) +
  (3 * U K Wb + (L * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + 4 * U K Wb) +
  ((3 * Pc K Wb + 200 * (2 * wordLen (K : ℤ) + 20) * T) + U K Wb + (5 * Pc K Wb + U K Wb))

theorem VT_attBody (inp : List ℤ) (u B M V Wb Pu k : ℕ) (hL : 2 ≤ inp.length) (hk : k < M)
    (hK : 8 * inp.length + 20 + M ≤ K) (hPu : 2 ^ u ≤ Pu)
    (hV : 2 * u * M + 2 * u + Pu + M + B + 8 * inp.length + 20 ≤ V)
    (hinp : ∀ i, (initMem inp i).natAbs ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    (hWu : u + 3 ≤ Wb) {Q : Program} (hQ : Deterministic Q) {out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape (attIn inp ω u B k) out)
    (hct : CostWithin Q blankTape (attIn inp ω u B k) T)
    (hsh : out = [0] ∨ ∃ rest, out = 1 :: rest) :
    VT K low ω (attBody Q) (attG inp ω u B M k)
      (fun σ σ' => Ag σ σ' attE (7 + k) ∧ outputOf ⟨0, σ' (7 + k), 0, 0⟩ = out ∧
        (0 < σ' (7 + k) 1 → σ' 1 20 = ((k + 7 : ℕ) : ℤ)) ∧
        (σ' (7 + k) 1 ≤ 0 → σ' 1 20 = σ 1 20))
      (fun _ => attCost K Wb inp.length u T) := by
  set L := inp.length with hLdef
  have hku : 2 * u * k + 2 * u ≤ 2 * u * M := by
    have := Nat.mul_le_mul_left (2 * u) (show k + 1 ≤ M by omega); linarith
  have h12 := VT_att_12 (K := K) (low := low) (ω := ω) inp u B M V Wb Pu k hk (by omega) hPu
    (by omega) hVW hW hWu
  have h34 := VT_att_34 (K := K) (low := low) (ω := ω) L u M V Wb Pu k hk (by omega) hPu
    (by omega) hVW hW hWu
  have hs1 := VT_seq h12 h34 (fun σ σ' hP ⟨ag, _, _, h24, h35⟩ => by
    obtain ⟨hkr, h16, _, _, _, h4, _⟩ := hP
    refine ⟨hkr.agr (E := attE0) (fun x hx => ag.1 x hx) (by decide),
      (by rw [ag.1 16 (by decide)]; exact h16),
      fun i => (by rw [ag.2 4 i (by decide) (by decide)]; exact h4 i), h24, h35⟩)
    _ (fun _ _ _ _ => le_rfl)
  have hs1' := hs1.conseq (fun σ h => h) (Q' := fun σs σ => Ag σs σ attE0 1 ∧
      σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ σ 1 31 = ((k / B : ℕ) : ℤ) ∧ σ 1 32 = alphaZ ω u k ∧
      σ 1 24 = betaZ ω u k) (by
    rintro σs σ _ ⟨σ1, ⟨ag, h30, h31, _, _⟩, hr, hfr, h32, h24⟩
    refine ⟨ag.trans (Ag.of_ragr hr (by decide) (fun t i ht _ => hfr t i ht)), ?_, ?_, h32, h24⟩
    · rw [hr 30 (by decide)]; exact h30
    · rw [hr 31 (by decide)]; exact h31) (fun _ _ => le_rfl)
  obtain ⟨a0, a1⟩ := alphaZ_bd ω u k
  obtain ⟨b0, b1⟩ := betaZ_bd ω u k
  have h567 := VT_att_567 (K := K) (low := low) (ω := ω) inp V Wb k ((k / B : ℕ) : ℤ)
    (alphaZ ω u k) (betaZ ω u k) hL (by omega) hinp
    (by rw [Int.natAbs_natCast]; have := Nat.div_le_self k B; omega) (natAbs_le_of_bd a0 a1 hPu (by omega))
    (natAbs_le_of_bd b0 b1 hPu (by omega)) (by omega) hVW hW
  have hs2 := VT_seq hs1' h567 (fun σs σ hP ⟨ag, h30, h31, h32, h24⟩ => by
    obtain ⟨hkr, _, _, _, _, _, h2, h7⟩ := hP
    exact ⟨hkr.agr (E := attE0) (fun x hx => ag.1 x hx) (by decide), h30, h31, h32, h24,
      fun i => by rw [ag.2 2 i (by decide) (by decide)]; exact h2 i,
      fun i => by rw [ag.2 _ i (by omega) (by omega)]; exact h7 i⟩)
    _ (fun _ _ _ _ => le_rfl)
  have hs2' := hs2.conseq (fun σ h => h) (Q' := fun σs σ => Ag σs σ attE0 (7 + k) ∧
      σ 1 30 = ((k + 7 : ℕ) : ℤ) ∧ ∀ i, σ (7 + k) i = initMem (attIn inp ω u B k) i) (by
    rintro σs σ _ ⟨σ1, ⟨ag, h30, _, _, _⟩, hr, hfr, hf⟩
    refine ⟨(ag.weak _).trans (Ag.of_ragr hr (by decide) hfr), ?_, hf⟩
    rw [hr 30 (by decide)]; exact h30) (fun _ _ => le_rfl)
  have h8 := VT_att_8910 (K := K) (low := low) (ω := ω) L V Wb k (by omega) (by omega) hVW hW hQ ho
    hct hsh
  have hs3 := VT_seq hs2' h8 (fun σs σ hP ⟨ag, h30, hf⟩ => by
    obtain ⟨hkr, _⟩ := hP
    exact ⟨hkr.agr (E := attE0) (fun x hx => ag.1 x hx) (by decide), h30, hf⟩)
    _ (fun _ _ _ _ => le_rfl)
  refine hs3.conseq (fun σ h => h) ?_ (fun _ _ => by unfold attCost; linarith)
  rintro σs σ _ ⟨σ1, ⟨ag, _, _⟩, hr, hfr, ho', hpos, hneg⟩
  refine ⟨(ag.mono (by decide)).trans (Ag.of_ragr hr (by decide) hfr), ho', hpos, fun h => ?_⟩
  rw [hneg h]; exact ag.1 20 (by decide)

theorem marker_of {f : ℕ → ℤ} {out : List ℤ} (hf : outputOf ⟨0, f, 0, 0⟩ = out)
    (hsh : out = [0] ∨ ∃ rest, out = 1 :: rest) : (f 1 = 0 ∨ f 1 = 1) ∧ (0 < f 1 ↔ out ≠ [0]) := by
  have hne : out ≠ [] := by rcases hsh with h | ⟨r, h⟩ <;> rw [h] <;> simp
  obtain ⟨-, hi⟩ := outputOf_frame hf hne
  have := hi 0 (List.length_pos_iff.mpr hne)
  rcases hsh with h | ⟨r, h⟩ <;> subst h <;> simp at this <;> rw [this] <;> simp

def attR (oA : ℕ → List ℤ) (r0 : ℤ) (k : ℕ) (σ : St) : Prop :=
  (σ 1 20 = r0 ∧ ∀ j < k, oA j = [0]) ∨ (∃ j < k, σ 1 20 = ((j + 7 : ℕ) : ℤ) ∧ oA j ≠ [0])

def attI (inp : List ℤ) (ω : ℕ → Bool) (u B M : ℕ) (oA : ℕ → List ℤ) (r0 : ℤ) (σ₀ : St) (k : ℕ)
    (σ : St) : Prop :=
  σ₀ 1 28 = 0 ∧ Kregs inp.length σ ∧ σ 1 16 = u ∧ σ 1 17 = B ∧ σ 1 42 = 2 * (u : ℤ) ∧
    (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧ (∀ i, σ 2 i = initMem inp i) ∧
    (∀ t i, t ≠ 1 → t < 7 → σ t i = σ₀ t i) ∧ (∀ t, 7 + k ≤ t → ∀ i, σ t i = 0) ∧
    (∀ j < k, outputOf ⟨0, σ (7 + j), 0, 0⟩ = oA j) ∧ attR oA r0 k σ

def attA : List Op := [.set 28 0, .add 29 18 44]
def P_att (Q : Program) : Block := (opsB attA).seq (vFor 28 29 11 (attBody Q))

theorem VT_att_phase (inp : List ℤ) (u B M V Wb Pu : ℕ) (r0 : ℤ) (hL : 2 ≤ inp.length)
    (hK : 8 * inp.length + 20 + M ≤ K) (hPu : 2 ^ u ≤ Pu)
    (hV : 2 * u * M + 2 * u + Pu + M + B + 8 * inp.length + 20 ≤ V)
    (hinp : ∀ i, (initMem inp i).natAbs ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb)
    (hWu : u + 3 ≤ Wb) {Q : Program} (hQ : Deterministic Q) (oA : ℕ → List ℤ) {T : ℝ}
    (hT : 0 ≤ T)
    (hA : ∀ k < M, Outputs Q blankTape (attIn inp ω u B k) (oA k) ∧
      CostWithin Q blankTape (attIn inp ω u B k) T)
    (hsh : ∀ k < M, oA k = [0] ∨ ∃ rest, oA k = 1 :: rest) :
    VT K low ω (P_att Q)
      (fun σ => Kregs inp.length σ ∧ σ 1 16 = u ∧ σ 1 17 = B ∧ σ 1 18 = M ∧
        σ 1 42 = 2 * (u : ℤ) ∧ σ 1 20 = r0 ∧
        (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧ (∀ i, σ 2 i = initMem inp i) ∧
        ∀ t, 7 ≤ t → ∀ i, σ t i = 0)
      (fun σ σ' => Kregs inp.length σ' ∧ (∀ t i, t ≠ 1 → t < 7 → σ' t i = σ t i) ∧
        (∀ j < M, outputOf ⟨0, σ' (7 + j), 0, 0⟩ = oA j) ∧ attR oA r0 M σ')
      (fun _ => 2 * U K Wb + (M * (attCost K Wb inp.length u T + oFor K Wb) + 2 * oFor K Wb)) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hAC : 0 ≤ attCost K Wb L u T := by
    have : 0 ≤ oFor K Wb := by unfold oFor; positivity
    have : (0 : ℝ) ≤ Pc K Wb := by positivity
    unfold attCost; positivity
  have hfor := VT_for (K := K) (low := low) (ω := ω) (rt := 28) (rr := 29) (r1 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := attBody Q) M Wb (attI inp ω u B M oA r0) (attCost K Wb L u T) hAC ?hI ?hB
  case hI =>
    rintro σ₀ k σ v w ⟨h0, hk, h16, h17, h42, h4, h2, hlo, hhi, hout, hR⟩
    have e : ∀ t i, t ≠ 1 → vupd (vupd σ 1 28 v) 1 29 w t i = σ t i := fun t i ht => by
      rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
    have ef : ∀ t, t ≠ 1 → vupd (vupd σ 1 28 v) 1 29 w t = σ t := fun t ht => funext (e t · ht)
    refine ⟨h0, (hk.upd (by decide) _).upd (by decide) _, by simp [h16], by simp [h17],
      by simp [h42], fun i => by rw [e 4 i (by decide)]; exact h4 i,
      fun i => by rw [e 2 i (by decide)]; exact h2 i, fun t i ht ht7 => by rw [e t i ht]; exact hlo t i ht ht7,
      fun t ht i => by rw [e t i (by omega)]; exact hhi t ht i,
      fun j hj => by rw [ef _ (by omega)]; exact hout j hj, ?_⟩
    unfold attR at hR ⊢
    simpa using hR
  case hB =>
    intro σ₀ k hk
    obtain ⟨hAo, hAc⟩ := hA k hk
    refine (VT_attBody (K := K) (low := low) (ω := ω) inp u B M V Wb Pu k hL hk hK hPu hV hinp
      hVW hW hWu hQ hAo hAc (hsh k hk)).conseq ?_ ?_ (fun _ _ => le_rfl)
    · rintro σ ⟨⟨h0, hk', h16, h17, h42, h4, h2, _, hhi, _, _⟩, _, h28, _⟩
      exact ⟨hk', h16, h17, h42, by rw [h28, h0]; simp, h4, h2, hhi _ le_rfl⟩
    · rintro σ σ' ⟨⟨h0, hk', h16, h17, h42, h4, h2, hlo, hhi, hout, hR⟩, _, _, _⟩
        ⟨ag, ho, hpos, hneg⟩
      have hm : (0 < σ' (7 + k) 1 ↔ oA k ≠ [0]) := (marker_of ho (hsh k hk)).2
      refine ⟨⟨h0, hk'.agr (E := attE) ag.1 (by decide), by rw [ag.1 16 (by decide)]; exact h16,
        by rw [ag.1 17 (by decide)]; exact h17, by rw [ag.1 42 (by decide)]; exact h42,
        fun i => by rw [ag.2 4 i (by decide) (by omega)]; exact h4 i,
        fun i => by rw [ag.2 2 i (by decide) (by omega)]; exact h2 i,
        fun t i ht ht7 => by rw [ag.2 t i ht (by omega)]; exact hlo t i ht ht7,
        fun t ht i => by rw [ag.2 t i (by omega) (by omega)]; exact hhi t (by omega) i,
        fun j hj => ?_, ?_⟩, ag.1 29 (by decide), ag.1 28 (by decide),
        by rw [ag.1 11 (by decide)]; exact hk'.reg.2.1⟩
      · rcases Nat.lt_or_ge j k with hjk | hjk
        · have : σ' (7 + j) = σ (7 + j) := funext fun i => ag.2 _ i (by omega) (by omega)
          rw [this]; exact hout j hjk
        · obtain rfl : j = k := by omega
          exact ho
      · by_cases hp : 0 < σ' (7 + k) 1
        · exact Or.inr ⟨k, by omega, by rw [hpos hp], hm.mp hp⟩
        · have h0k : oA k = [0] := by by_contra h; exact hp (hm.mpr h)
          rcases hR with ⟨h20, hall⟩ | ⟨j, hj, h20, hj0⟩
          · left; refine ⟨by rw [hneg (by omega), h20], fun j hj => ?_⟩
            rcases Nat.lt_or_ge j k with hjk | hjk
            · exact hall j hjk
            · obtain rfl : j = k := by omega
              exact h0k
          · right; exact ⟨j, by omega, by rw [hneg (by omega), h20], hj0⟩
  have ha := (VT_ops (K := K) (low := low) (ω := ω) Wb attA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ σ 1 16 = u ∧ σ 1 17 = B ∧ σ 1 18 = M ∧
        σ 1 42 = 2 * (u : ℤ) ∧ σ 1 20 = r0 ∧
        (∀ i, σ 4 i = if i < 2 * u * M then bitv (ω i) else 0) ∧ (∀ i, σ 2 i = initMem inp i) ∧
        ∀ t, 7 ≤ t → ∀ i, σ t i = 0) (fun σ ⟨hk, _, _, h18, _⟩ => by
      simp only [attA, okOps, Op.ok, Op.sem, vupd_reg_ne _ _ _ _ (show (18 : ℕ) ≠ 28 by decide),
        vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 28 by decide), h18, hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact ⟨hwl _ (by simp), ⟨hwl _ (by simp; omega), hwl _ (by simp)⟩, trivial⟩)
  have hs := VT_seq ha hfor (fun σ σ' hP ⟨_, e⟩ => by
    subst e
    obtain ⟨hk, h16, h17, h18, h42, h20, h4, h2, hz⟩ := hP
    have f : ∀ t i, t ≠ 1 → runOps low attA σ t i = σ t i := fun t i ht =>
      runOps_frame low attA (by decide) σ ht i
    have hk' : Kregs L (runOps low attA σ) := (hk.upd (by decide) _).upd (by decide) _
    have r : ∀ x, x ≠ 28 → x ≠ 29 → runOps low attA σ 1 x = σ 1 x := fun x h1 h2 => by
      simp only [attA, runOps, Op.sem, vupd_reg_ne _ _ _ _ h1, vupd_reg_ne _ _ _ _ h2]
    have r28 : runOps low attA σ 1 28 = 0 := by
      simp only [attA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (28 : ℕ) ≠ 29 by decide), vupd_same]
    have r29 : runOps low attA σ 1 29 = M := by
      simp only [attA, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (18 : ℕ) ≠ 28 by decide),
        vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 28 by decide), vupd_same, h18,
        hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2, add_zero]
    refine ⟨⟨r28, hk', by rw [r 16 (by decide) (by decide)]; exact h16,
      by rw [r 17 (by decide) (by decide)]; exact h17, by rw [r 42 (by decide) (by decide)]; exact h42,
      fun i => by rw [f 4 i (by decide)]; exact h4 i, fun i => by rw [f 2 i (by decide)]; exact h2 i,
      fun _ _ _ _ => rfl, fun t ht i => by rw [f t i (by omega)]; exact hz t (by omega) i,
      fun j hj => absurd hj (by omega), Or.inl ⟨by rw [r 20 (by decide) (by decide)]; exact h20,
      fun j hj => absurd hj (by omega)⟩⟩, r29, by rw [r 11 (by decide) (by decide)]; exact hk.reg.2.1,
      by rw [r28], by rw [r28]; exact hwl _ (by simp; omega), hwl _ (by simp; omega)⟩)
    (fun _ => 2 * U K Wb + (M * (attCost K Wb L u T + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [attA, List.length_cons, List.length_nil]; push_cast; linarith)
  refine hs.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' _ ⟨σ', ⟨_, rfl⟩, ⟨_, hk, _, _, _, _, _, hlo, _, hout, hR⟩, _⟩
  refine ⟨hk, fun t i ht ht7 => ?_, hout, hR⟩
  rw [hlo t i ht ht7, runOps_frame low attA (by decide) σ ht i]

end Body

end TOP
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

def outA : List Op := [.rd 50 20 44, .sub 47 50 51, .add 50 50 11, .set 21 0, .add 22 50 44]
def P_out : Block :=
  ((opsB outA).seq (fcopy 20 46 21 22 23 11)).seq (vIte 47 Block.skip (opsB [.set 47 0]))

section Out
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_out (L tO V Wb : ℕ) (X : List ℤ) (hX : X ≠ []) (htO : 1 < tO) (ht6 : tO ≠ 6)
    (hK : tO + 10 ≤ K) (hV : X.length + tO + 20 ≤ V) (hXV : ∀ x ∈ X, x.natAbs ≤ V)
    (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω P_out
      (fun σ => Kregs L σ ∧ σ 1 20 = tO ∧ outputOf ⟨0, σ tO, 0, 0⟩ = X ∧ ∀ i, σ 6 i = 0)
      (fun _ σ' => Kregs L σ' ∧ σ' 1 47 = ((X.length - 9 : ℕ) : ℤ) ∧ σ' 6 0 = X.length ∧
        (∀ i (hi : i < X.length), σ' 6 (i + 1) = X[i]) ∧ (∀ i, X.length < i → σ' 6 i = 0))
      (fun _ => 5 * U K Wb + ((X.length + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (5 * Pc K Wb + U K Wb)) := by
  set ℓ := X.length with hℓ
  have hU := U_nonneg (K := K) Wb
  have hwl : ∀ x : ℤ, x.natAbs ≤ V → wordLen x ≤ Wb := fun x hx => wl_le hx hVW
  have hfr : ∀ f : ℕ → ℤ, outputOf ⟨0, f, 0, 0⟩ = X → ∀ i, i ≤ ℓ → (f i).natAbs ≤ V := by
    intro f hf i hi
    obtain ⟨h0, hi'⟩ := outputOf_frame hf hX
    rcases i with _ | i
    · rw [h0]; simp; omega
    · rw [hi' i (by omega)]; exact hXV _ (List.getElem_mem _)
  let P0 : St → Prop := fun σ => Kregs L σ ∧ σ 1 20 = tO ∧ outputOf ⟨0, σ tO, 0, 0⟩ = X ∧
    ∀ i, σ 6 i = 0
  have h1 := (VT_ops (K := K) (low := low) (ω := ω) Wb outA (by decide)).strengthen P0
    (fun σ ⟨hk, h20, ho, _⟩ => by
      obtain ⟨h0, _⟩ := outputOf_frame ho hX
      simp only [outA, okOps, Op.ok, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
        not_false_eq_true, h20, hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2, hk.reg.2.1, hk.reg.2.2.2.2.2.2.2.2.1,
        Int.toNat_natCast, Int.reduceToNat, h0]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, trivial⟩ <;>
        first | omega | (apply hwl; norm_cast; omega) | (apply hwl; omega) | (apply hwl; simp; omega))
  have key : ∀ σ, P0 σ → runOps low outA σ = vupd (vupd (vupd (vupd (vupd σ 1 50 ℓ) 1 47
      ((ℓ : ℤ) - 9)) 1 50 ((ℓ : ℤ) + 1)) 1 21 0) 1 22 ((ℓ : ℤ) + 1) := by
    rintro σ ⟨hk, h20, ho, _⟩
    obtain ⟨h0, _⟩ := outputOf_frame ho hX
    simp only [outA, runOps, Op.sem, vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff,
      not_false_eq_true, h20, hk.reg.2.2.2.2.2.2.2.2.2.2.2.2.2, hk.reg.2.1, hk.reg.2.2.2.2.2.2.2.2.1,
      Int.toNat_natCast, Int.reduceToNat, h0, add_zero]
    rfl
  have h2 := VT_fcopy (K := K) (low := low) (ω := ω) (rs := 20) (rd := 46) (rC := 21) (rR := 22)
    (rV := 23) (r1 := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) tO 6 0 (ℓ + 1) Wb htO (by norm_num) ht6 (by omega) (by omega)
    ⟨hwl _ (by simp; omega), hwl _ (by simp; omega), hwl _ (by simp; omega)⟩
  have hs := VT_seq h1 h2 (fun σ σ' hP ⟨_, e⟩ => by
    subst e; rw [key σ hP]
    obtain ⟨hk, h20, ho, _⟩ := hP
    simp only [vupd_reg_ne, vupd_same, ne_eq, Nat.reduceEqDiff, not_false_eq_true, h20,
      hk.reg.2.1, hk.reg.2.2.2.2.2.2.1]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i _ hi => ?_⟩ <;> try first | rfl | (push_cast; ring) | norm_num
    simp only [vupd_ne_t _ _ _ _ _ _ (show tO ≠ 1 by omega)]
    exact hwl _ (hfr _ ho i (by omega)))
    (fun _ => 5 * U K Wb + ((ℓ + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [outA, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs' := hs.conseq (fun σ h => h) (Q' := fun σ σ' => Kregs L σ' ∧ σ' 1 47 = (ℓ : ℤ) - 9 ∧
      (∀ i, i ≤ ℓ → σ' 6 i = σ tO i) ∧ (∀ i, ℓ < i → σ' 6 i = 0)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr', hag, -, -⟩
    subst e
    have hP' := hP
    obtain ⟨hk, h20, ho, h6⟩ := hP'
    rw [key σ hP] at hcp hfr' hag
    refine ⟨(((((hk.upd (by decide) _).upd (by decide) _).upd (by decide) _).upd (by decide) _).upd
      (by decide) _).agr hag (by decide), ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hag 47 (by decide)]; simp
    · rw [hcp i (by omega) (by omega)]; simp only [vupd_ne_t _ _ _ _ _ _ (show tO ≠ 1 by omega)]
    · rw [hfr' 6 i (by decide) (by omega)]; simp only [vupd_ne_t _ _ _ _ _ _ (show (6:ℕ) ≠ 1 by decide)]
      exact h6 i) (fun _ _ => le_rfl)
  have hb1 := (VT_skip (K := K) (low := low) (ω := ω)).strengthen
    (fun σ => (Kregs L σ ∧ σ 1 47 = (ℓ : ℤ) - 9) ∧ 0 < σ 1 47) (fun _ _ => trivial)
  have hb2 := (VT_ops (K := K) (low := low) (ω := ω) Wb [.set 47 0] (by decide)).strengthen
    (fun σ => (Kregs L σ ∧ σ 1 47 = (ℓ : ℤ) - 9) ∧ σ 1 47 ≤ 0)
    (fun _ _ => ⟨hwl _ (by simp), trivial⟩)
  have hite := VT_ite (K := K) (low := low) (ω := ω) (r := 47) (by norm_num) hb1 hb2
    (P := fun σ => Kregs L σ ∧ σ 1 47 = (ℓ : ℤ) - 9) (fun σ h h' => ⟨h, h'⟩) (fun σ h h' => ⟨h, h'⟩)
  have hs2 := VT_seq hs' hite (fun σ σ' _ ⟨hk, h47, _⟩ => ⟨hk, h47⟩)
    (fun _ => 5 * U K Wb + ((ℓ + 1) * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) +
        (5 * Pc K Wb + U K Wb)) (by
    rintro σ σ' _ ⟨_, h47, _⟩
    rw [h47]
    have hw : wordLen ((ℓ : ℤ) - 9) ≤ Wb := hwl _ (by omega)
    have hPn := Pc_mono (K := K) hw
    have := Nat.cast_le (α := ℝ) |>.mpr hPn
    split_ifs <;> simp <;> first | linarith | omega)
  refine hs2.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ'' hP ⟨σ', ⟨hk, h47, hcp, hz⟩, hbr⟩
  obtain ⟨_, _, ho, _⟩ := hP
  obtain ⟨h0, hi⟩ := outputOf_frame ho hX
  have common : ∀ σ'' : St, (∀ t i, t ≠ 1 → σ'' t i = σ' t i) → Kregs L σ'' →
      σ'' 1 47 = ((ℓ - 9 : ℕ) : ℤ) → Kregs L σ'' ∧ σ'' 1 47 = ((ℓ - 9 : ℕ) : ℤ) ∧ σ'' 6 0 = ℓ ∧
        (∀ i (hi : i < ℓ), σ'' 6 (i + 1) = X[i]) ∧ (∀ i, ℓ < i → σ'' 6 i = 0) := by
    intro σ'' hf hk'' h47''
    refine ⟨hk'', h47'', ?_, fun i hi' => ?_, fun i hi' => ?_⟩
    · rw [hf 6 0 (by decide), hcp 0 (by omega), h0]
    · rw [hf 6 _ (by decide), hcp _ (by omega), hi i hi']
    · rw [hf 6 _ (by decide), hz i hi']
  rcases hbr with ⟨hpos, -, e⟩ | ⟨hneg, -, e⟩
  · rw [e]; exact common σ' (fun _ _ _ => rfl) hk (by rw [h47]; rw [h47] at hpos; push_cast; omega)
  · rw [e]; simp only [runOps, Op.sem]
    exact common _ (fun t i ht => vupd_ne_t _ _ _ _ _ _ ht) (hk.upd (by decide) _)
      (by rw [vupd_same]; rw [h47] at hneg; omega)

end Out

end TOP
end SubsetSumPartialMatch.SubsetSum


