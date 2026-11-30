-- Prove2me | Definitions.hex_d2.hex_78.Def_WSR_PKMa
-- name    : WSR_PKMa
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:58:24.115214+00:00
-- url     : https://prove2.me/theorems/d2784cb7-48d0-5595-87ef-c0e917edc4f1
-- title:
--   Two-master roommates program verification unit WSR_PKMa
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light
def wp (lim : Limits) : Stmt → (State → Prop) → State → Prop
  | .skip, Q, σ => Q σ
  | .set x e, Q, σ => e.Safe lim σ ∧ Q (σ.setv x (e.val σ))
  | .store a e, Q, σ => a.Safe lim σ ∧ e.Safe lim σ ∧ lim.Addr (a.val σ) ∧
      Q (σ.setm (a.val σ).toNat (e.val σ))
  | .seq s₁ s₂, Q, σ => wp lim s₁ (wp lim s₂ Q) σ
  | .ite c s₁ s₂, Q, σ => c.Safe lim σ ∧ (c.Holds σ → wp lim s₁ Q σ) ∧ (¬ c.Holds σ → wp lim s₂ Q σ)
  | .while _ _, _, _ => False
  | .call _ _ _, _, _ => False
def scost : Stmt → ℕ
  | .skip => 0
  | .set _ e => e.cost + 1
  | .store a e => a.cost + e.cost + 1
  | .seq s₁ s₂ => scost s₁ + scost s₂
  | .ite c s₁ s₂ => c.cost + 1 + max (scost s₁) (scost s₂)
  | .while _ _ => 0
  | .call _ _ _ => 0
theorem ofWp {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (s : Stmt) {σ : State} {Q : State → Prop}, wp lim s Q σ → Ends lim P d s σ (scost s) Q
  | .skip, σ, Q, h => Ends.skip' h
  | .set x e, σ, Q, h => Ends.setL h.1 le_rfl h.2
  | .store a e, σ, Q, h => Ends.storeL h.1 h.2.1 h.2.2.1 le_rfl h.2.2.2
  | .seq s₁ s₂, σ, Q, h => by
      have h1 := ofWp (P := P) (d := d) s₁ h
      exact Ends.seq' (Ends.mono h1 le_rfl (fun σ' h' => ofWp (P := P) (d := d) s₂ h'))
  | .ite c s₁ s₂, σ, Q, h => by
      refine Ends.mono (Ends.ite' (T := max (scost s₁) (scost s₂)) h.1 ?_ ?_) (by simp [scost])
        (fun _ h => h)
      · intro hc; exact Ends.mono (ofWp s₁ (h.2.1 hc)) (le_max_left _ _) (fun _ h => h)
      · intro hc; exact Ends.mono (ofWp s₂ (h.2.2 hc)) (le_max_right _ _) (fun _ h => h)
  | .while _ _, _, _, h => h.elim
  | .call _ _ _, _, _, h => h.elim
theorem wpB {lim : Limits} {P : Program} {d : ℕ} {s s' : Stmt} {σ : State} {T : ℕ}
    {Q : State → Prop} (hT : scost s ≤ T)
    (h : wp lim s (fun σ' => Ends lim P d s' σ' (T - scost s) Q) σ) :
    Ends lim P d (.seq s s') σ T Q :=
  Ends.seqB hT (ofWp s h)
theorem wpL {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ : State} {T : ℕ}
    {Q : State → Prop} (hT : scost s ≤ T) (h : wp lim s Q σ) : Ends lim P d s σ T Q :=
  Ends.mono (ofWp s h) hT (fun _ h => h)
noncomputable def bfl (c : Cond) (σ : State) : ℤ := by
  classical
  exact if c.Holds σ then 1 else 0
theorem bfl_lt (a b : Expr) (σ : State) :
    bfl (.lt a b) σ = if a.val σ < b.val σ then 1 else 0 := by
  unfold bfl; simp only [Cond.Holds]; congr 1
theorem bfl_eq (a b : Expr) (σ : State) :
    bfl (.eq a b) σ = if a.val σ = b.val σ then 1 else 0 := by
  unfold bfl; simp only [Cond.Holds]; congr 1
def flagS (x : ℕ) (c : Cond) : Stmt := .ite c (.set x (.const 1)) (.set x (.const 0))
theorem scost_flagS (x : ℕ) (c : Cond) : scost (flagS x c) = c.cost + 3 := by
  simp [flagS, scost]
theorem wp_flagS {lim : Limits} (x : ℕ) (c : Cond) (Q : State → Prop) (σ : State)
    (hw : (1 : ℤ) ≤ lim.word) :
    wp lim (flagS x c) Q σ ↔ c.Safe lim σ ∧ Q (σ.setv x (bfl c σ)) := by
  classical
  unfold flagS bfl
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) hw
  show (c.Safe lim σ ∧ (c.Holds σ → (((1 : ℕ) : ℤ) ≤ lim.word ∧ Q (σ.setv x ((1 : ℕ) : ℤ)))) ∧
    (¬ c.Holds σ → (((0 : ℕ) : ℤ) ≤ lim.word ∧ Q (σ.setv x ((0 : ℕ) : ℤ))))) ↔ _
  by_cases h : c.Holds σ
  · rw [if_pos h]; push_cast
    exact ⟨fun ⟨a, b, _⟩ => ⟨a, (b h).2⟩, fun ⟨a, b⟩ => ⟨a, fun _ => ⟨hw, b⟩, fun h' => absurd h h'⟩⟩
  · rw [if_neg h]; push_cast
    exact ⟨fun ⟨a, _, b⟩ => ⟨a, (b h).2⟩, fun ⟨a, b⟩ => ⟨a, fun h' => absurd h' h, fun _ => ⟨h0, b⟩⟩⟩
theorem setv_loc_eq (σ : State) (x y : ℕ) (a : ℤ) :
    (σ.setv x a).loc y = if y = x then a else σ.loc y := by
  simp [State.setv, Function.update_apply]
theorem bfl_01 (c : Cond) (σ : State) : bfl c σ = 0 ∨ bfl c σ = 1 := by
  unfold bfl; split <;> simp
def cntP {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin m => x.val < j ∧ p x).card
theorem cntP_zero {m : ℕ} (p : Fin m → Prop) [DecidablePred p] : cntP p 0 = 0 := by
  simp [cntP]
theorem cntP_succ {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (j : ℕ) (hj : j < m) :
    cntP p (j + 1) = cntP p j + (if p ⟨j, hj⟩ then 1 else 0) := by
  unfold cntP
  have : (Finset.univ.filter fun x : Fin m => x.val < j + 1 ∧ p x) =
      (Finset.univ.filter fun x : Fin m => x.val < j ∧ p x) ∪
        (if p ⟨j, hj⟩ then {⟨j, hj⟩} else ∅) := by
    ext x
    split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Fin.ext h1)
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by simp, h⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | h1
        · exact ⟨h1, h2⟩
        · exact absurd (show p ⟨j, hj⟩ by convert h2; omega) h
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [this]
  split_ifs with h
  · rw [Finset.card_union_of_disjoint]
    · simp
    · simp
  · simp
theorem cntP_full {m : ℕ} (p : Fin m → Prop) [DecidablePred p] :
    cntP p m = (Finset.univ.filter p).card := by
  unfold cntP; congr 1; ext x; simp
theorem cntP_le {m : ℕ} (p : Fin m → Prop) [DecidablePred p] (j : ℕ) : cntP p j ≤ m := by
  unfold cntP
  calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = m := by simp
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR
def KW (N : ℕ) : ℕ := KM N + 2
def KWW (N : ℕ) : ℕ := KW N * KW N
def KSS (N : ℕ) : ℕ := KMS N
def KGS (N : ℕ) : ℕ := KMS N + KW N
def KRS (N : ℕ) : ℕ := KMS N + KW N + (N + 4) * KW N
def kcell (N t e k : ℕ) : ℕ := KRS N + t * KWW N + e * KW N + k
def gcell (N t v : ℕ) : ℕ := KGS N + t * KW N + v
theorem KKIND2_eq (N : ℕ) : KKIND2 N = 40 * N + 28 := by
  simp only [KKIND2, KB, KM, BASE]; ring
theorem KMARK_eq (N : ℕ) : KMARK N = 31 * N + 19 := by
  simp only [KMARK, KB, KM, BASE]; ring
theorem KR_eq (N : ℕ) : KR N = 34 * N + 22 := by
  simp only [KR, KB, KM, BASE]; ring
theorem KC_eq (N : ℕ) : KC N = 37 * N + 25 := by
  simp only [KC, KB, KM, BASE]; ring
theorem KMS_eq (N : ℕ) : KMS N = 52 * N + 40 := by
  simp only [KMS, KB, KM, BASE]; ring
theorem KW_eq (N : ℕ) : KW N = 3 * N + 5 := by
  simp only [KW, KM]
theorem KRS_end (N : ℕ) : KRS N + (N + 4) * KWW N ≤ KMS N + KMSZ N := by
  have h1 : KMSZ N = 8 * (N + 4) * KW N ^ 2 := by simp [KMSZ, KW]
  rw [h1]; unfold KRS KWW
  have : 1 ≤ KW N := by rw [KW_eq]; omega
  nlinarith
theorem KMSZ_le_space (N : ℕ) : KMS N + KMSZ N ≤ SPACE N := by
  unfold SPACE GT; omega
theorem KRS_space (N : ℕ) : KRS N + (N + 4) * KWW N ≤ SPACE N :=
  le_trans (KRS_end N) (KMSZ_le_space N)
def KBase (σ : State) (N : ℕ) : Prop :=
  σ.loc 0 = N ∧ σ.loc 30 = (KKIND2 N : ℤ) ∧ σ.loc 31 = (KMARK N : ℤ) ∧ σ.loc 32 = (KR N : ℤ) ∧
    σ.loc 33 = (KC N : ℤ) ∧ σ.loc 34 = (KSS N : ℤ) ∧ σ.loc 35 = (KGS N : ℤ) ∧
    σ.loc 36 = (KW N : ℤ) ∧ σ.loc 37 = (KRS N : ℤ) ∧ σ.loc 38 = (KWW N : ℤ)
def preK : Stmt :=
  .set 30 (k 40 *' v 0 +' k 28) ;; .set 31 (k 31 *' v 0 +' k 19) ;; .set 32 (k 34 *' v 0 +' k 22) ;;
  .set 33 (k 37 *' v 0 +' k 25) ;; .set 34 (k 52 *' v 0 +' k 40) ;; .set 36 (k 3 *' v 0 +' k 5) ;;
  .set 35 (v 34 +' v 36) ;; .set 37 (v 35 +' (v 0 +' k 4) *' v 36) ;; .set 38 (v 36 *' v 36)
def tcB : Stmt :=
  .set 8 (k 1) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  forL 46 (k 0) (v 1) (
    flagS 40 (M (v 30 +' v 46) =' k 0) ;;
    flagS 41 (M (v 32 +' v 46) =' v 3) ;;
    flagS 42 (v 4 =' v 46 +' k 1) ;;
    flagS 43 (v 7 =' v 46 +' k 1) ;;
    .set 44 (v 40 *' v 41 *' (k 1 -' v 42) *' (k 1 -' v 43)) ;;
    flagS 42 (M (v 33 +' v 46) <' v 3) ;;
    flagS 43 (M (v 31 +' v 46) =' k 1) ;;
    flagS 45 (v 3 -' k 1 <' M (v 33 +' v 46)) ;;
    .set 8 (v 8 *' (k 1 -' v 44 *' v 42 *' (k 1 -' v 43))) ;;
    .set 10 (v 10 +' v 44 *' v 45) ;;
    .set 9 (v 9 +' v 44 *' v 45 *' (k 1 -' v 43)))
def clrBody : Stmt :=
  preK ;;
  forL 3 (k 0) ((v 0 +' k 4) *' v 38) (.store (v 37 +' v 3) (k 0))
def s0Body : Stmt :=
  preK ;;
  forL 3 (k 0) (v 2 +' k 1) (
    .set 4 (k 0) ;;
    forL 5 (k 0) (v 1) (
      flagS 6 (M (v 30 +' v 5) =' k 1) ;;
      flagS 7 (M (v 32 +' v 5) <' v 3) ;;
      flagS 8 (M (v 30 +' v 5) =' k 0) ;;
      flagS 9 (M (v 33 +' v 5) <' v 3) ;;
      .set 4 (v 4 +' v 6 *' v 7 -' v 8 *' (v 9 +' v 7 -' v 9 *' v 7))) ;;
    .store (v 34 +' v 3) (v 4))
def dcB : Stmt :=
  .set 18 (k 0) ;;
  forL 19 (k 0) (v 1) (
    flagS 12 (M (v 30 +' v 19) =' k 0) ;;
    flagS 13 (v 3 <' M (v 32 +' v 19)) ;;
    flagS 14 (M (v 32 +' v 19) <' M (v 32 +' v 4)) ;;
    flagS 20 (v 17 <' M (v 33 +' v 19)) ;;
    flagS 21 (v 17 <' M (v 32 +' v 19)) ;;
    .set 18 (v 18 +' v 12 *' v 13 *' v 14 *' v 20 *' v 21))
def hallR : Stmt :=
  dcB ;;
  flagS 22 (M (v 33 +' v 4) <' v 17 +' k 1) ;;
  .set 23 (k 0 -' (M (v 34 +' v 17 +' k 1) +' k 1 +' v 7 *' v 22 -' v 18)) ;;
  flagS 24 (v 16 <' v 23) ;;
  .set 16 (v 16 +' v 24 *' (v 23 -' v 16))
def insB : Stmt :=
  .set 10 (k 1) ;;
  forL 11 (k 0) (v 1) (
    flagS 12 (M (v 30 +' v 11) =' k 0) ;;
    flagS 13 (v 3 <' M (v 32 +' v 11)) ;;
    flagS 14 (M (v 32 +' v 11) <' M (v 32 +' v 4)) ;;
    flagS 15 (M (v 31 +' v 11) =' k 1) ;;
    .set 10 (v 10 *' (k 1 -' v 12 *' v 13 *' v 14 *' (k 1 -' v 15))))
def gvB : Stmt :=
  flagS 5 (M (v 30 +' v 4) =' k 2) ;;
  flagS 6 (v 3 <' M (v 32 +' v 4)) ;;
  flagS 7 (M (v 30 +' v 4) =' k 0) ;;
  flagS 8 (M (v 33 +' v 4) <' v 3) ;;
  .set 9 ((k 1 -' v 5) *' v 6 *' (k 1 -' v 7 *' v 8)) ;;
  insB ;;
  .set 16 (k 0 -' (k 4 *' v 0 +' k 20)) ;;
  .ite (v 3 <' M (v 32 +' v 4)) (forL 17 (v 3) (M (v 32 +' v 4)) hallR) .skip ;;
  .store (v 35 +' v 3 *' v 36 +' v 4)
    (v 9 *' v 10 *' v 16 +' (k 1 -' v 9 *' v 10) *' (k 4 *' v 0 +' k 20))
def gBody : Stmt :=
  preK ;;
  forL 3 (k 0) (v 2) (forL 4 (k 0) (v 1) gvB)
def nxB : Stmt :=
  forL 15 (k 0) (v 6 -' v 5 +' k 1) (
    flagS 12 (v 9 <' k 2 *' v 15 +' k 1) ;;
    flagS 13 (k 2 *' v 15 <' v 10 +' k 1) ;;
    flagS 14 (k 0 -' k 2 *' (v 5 +' v 15) -' k 1 <' M (v 34 +' v 3 +' k 1)) ;;
    flagS 16 (v 3 +' k 1 <' v 2) ;;
    .set 17 (v 8 *' v 12 *' v 13 *' v 14 *' v 16) ;;
    .set 18 (v 37 +' (v 3 +' k 1) *' v 38 +' v 5 +' v 15) ;;
    .store (v 18) (M (v 18) +' v 17 -' M (v 18) *' v 17))
def jvB : Stmt :=
  flagS 12 (v 16 =' v 19) ;;
  flagS 13 (v 4 =' v 16 +' k 1) ;;
  flagS 14 (M (v 30 +' v 16) =' k 1) ;;
  flagS 17 (M (v 32 +' v 16) -' k 1 <' M (v 33 +' v 19)) ;;
  flagS 18 (M (v 30 +' v 16) =' k 0) ;;
  flagS 24 (v 23 +' v 18 <' v 6 +' k 1) ;;
  flagS 25 (M (v 35 +' v 3 *' v 36 +' v 16) <' k 2 *' v 23 +' k 1) ;;
  .set 26 (v 22 *' (k 1 -' v 12) *' (k 1 -' v 13) *' (k 1 -' v 14 *' (k 1 -' v 21)) *' v 17 *'
    v 24 *' v 25) ;;
  .set 27 (v 37 +' M (v 32 +' v 16) *' v 38 +' (v 16 +' k 1) *' v 36 +' v 23 +' v 18) ;;
  .store (v 27) (M (v 27) +' v 26 -' M (v 27) *' v 26)
def jjB : Stmt :=
  flagS 12 (v 9 <' k 2 *' v 15 +' k 1) ;;
  flagS 13 (k 2 *' v 15 <' v 10 +' k 1) ;;
  .set 22 (v 20 *' v 8 *' v 12 *' v 13) ;;
  .set 23 (v 5 +' v 15) ;;
  forL 16 (k 0) (v 1) jvB
def juB : Stmt :=
  flagS 12 (M (v 30 +' v 19) =' k 0) ;;
  flagS 13 (M (v 32 +' v 19) =' v 3) ;;
  flagS 14 (v 4 =' v 19 +' k 1) ;;
  .set 20 (v 12 *' v 13 *' (k 1 -' v 14)) ;;
  .set 7 (v 19 +' k 1) ;;
  tcB ;;
  flagS 21 (M (v 31 +' v 19) =' k 1) ;;
  forL 15 (k 0) (v 6 -' v 5 +' k 1) jjB
def pushBody : Stmt :=
  preK ;; .set 7 (k 0) ;; tcB ;; nxB ;; forL 19 (k 0) (v 1) juB
def accBody : Stmt :=
  preK ;; .set 7 (k 0) ;; tcB ;;
  .set 15 (v 6 -' v 5) ;;
  flagS 12 (v 9 <' k 2 *' v 15 +' k 1) ;;
  flagS 13 (k 2 *' v 15 <' v 10 +' k 1) ;;
  flagS 14 (k 0 -' k 2 *' v 6 -' k 1 <' M (v 34 +' v 3 +' k 1)) ;;
  .set 0 (v 8 *' v 12 *' v 13 *' v 14)
def dpB : Stmt :=
  forL 8 (k 0) (v 2) (forL 9 (k 0) (v 1 +' k 1) (forL 10 (k 0) (v 5 +' k 1)
    (.ite (M (v 37 +' v 8 *' v 38 +' v 9 *' v 36 +' v 10) =' k 1)
      (.call 52 [v 0, v 1, v 2, v 8, v 9, v 10, v 5] 12) .skip)))
def acB : Stmt :=
  forL 9 (k 0) (v 1 +' k 1) (forL 10 (k 0) (v 5 +' k 1) (
    .call 53 [v 0, v 1, v 2, v 2 -' k 1, v 9, v 10, v 5] 12 ;;
    .set 14 (M (v 37 +' (v 2 -' k 1) *' v 38 +' v 9 *' v 36 +' v 10)) ;;
    .set 15 (v 14 *' v 12) ;;
    .set 11 (v 11 +' v 15 -' v 11 *' v 15)))
def runB : Stmt :=
  .call 50 [v 0, v 1, v 2] 12 ;;
  .call 51 [v 0, v 1, v 2] 12 ;;
  .call 54 [v 0] 12 ;;
  flagS 13 (k 0 -' k 1 <' M (v 34)) ;;
  .store (v 37) (v 13) ;;
  dpB ;;
  acB
def kmandBody : Stmt :=
  preK ;;
  .set 3 (k 0) ;; .set 4 (k 0) ;;
  forL 5 (k 0) (v 1) (
    flagS 6 (M (v 30 +' v 5) =' k 0) ;;
    flagS 7 (M (v 30 +' v 5) =' k 1) ;;
    .set 3 (v 3 +' v 6) ;;
    .set 4 (v 4 +' v 7)) ;;
  .set 11 (k 0) ;;
  .ite (v 3 +' v 4 =' k 0) (.set 11 (k 1))
    (.ite (v 4 <' v 3 +' k 1)
      (.set 5 (k 0) ;;
       .while (k 2 *' v 5 +' k 2 <' v 3 -' v 4 +' k 1) (.set 5 (v 5 +' k 1)) ;;
       .ite (k 2 *' v 5 =' v 3 -' v 4) runB .skip)
      .skip) ;;
  .set 0 (v 11)
def progKmand : List (ℕ × Stmt) :=
  [(6, kmandBody), (50, s0Body), (51, gBody), (52, pushBody), (53, accBody), (54, clrBody)]
end WSR.KMP
namespace WSR
def progKmand : List (ℕ × Light.Stmt) := KMP.progKmand
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR
theorem space_ge (N : ℕ) : KRS N + (N + 4) * KWW N ≤ SPACE N := KRS_space N
theorem kms_le_krs (N : ℕ) : KMS N + KW N + (N + 4) * KW N = KRS N := rfl
theorem okw {lim : Limits} {N d h : ℕ} (hok : OkL lim N d h) :
    (SPACE N : ℤ) * 1024 + 1024 ≤ lim.word := by
  have := hok.word; nlinarith
theorem space_big (N : ℕ) : 60 * N + 60 ≤ SPACE N ∧ KRS N + (N + 4) * KWW N ≤ SPACE N ∧
    (N + 4) * KWW N ≤ SPACE N ∧ KRS N = 55 * N + 45 + (N + 4) * KW N ∧ KW N = 3 * N + 5 := by
  have h1 := space_ge N
  have hK : KRS N = 55 * N + 45 + (N + 4) * KW N := by
    unfold KRS; rw [KMS_eq, KW_eq]; ring
  refine ⟨?_, h1, by omega, hK, KW_eq N⟩
  rw [hK, KW_eq] at h1; nlinarith
theorem KBase_eq {σ : State} {N : ℕ} (h : KBase σ N) :
    σ.loc 0 = N ∧ σ.loc 30 = (40 * N + 28 : ℕ) ∧ σ.loc 31 = (31 * N + 19 : ℕ) ∧
    σ.loc 32 = (34 * N + 22 : ℕ) ∧ σ.loc 33 = (37 * N + 25 : ℕ) ∧ σ.loc 34 = (52 * N + 40 : ℕ) ∧
    σ.loc 35 = (55 * N + 45 : ℕ) ∧ σ.loc 36 = (3 * N + 5 : ℕ) := by
  obtain ⟨h0, h30, h31, h32, h33, h34, h35, h36, -⟩ := h
  refine ⟨h0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h30, KKIND2_eq]
  · rw [h31, KMARK_eq]
  · rw [h32, KR_eq]
  · rw [h33, KC_eq]
  · rw [h34]; unfold KSS; rw [KMS_eq]
  · rw [h35]; unfold KGS; rw [KMS_eq, KW_eq]; ring_nf
  · rw [h36, KW_eq]
theorem preK_wp {lim : Limits} {N d h : ℕ} (hok : OkL lim N d h) (σ : State) (hN : σ.loc 0 = N) :
    wp lim preK (fun σ' => σ'.mem = σ.mem ∧ (∀ i, i < 30 → σ'.loc i = σ.loc i) ∧ KBase σ' N) σ := by
  have hw := okw hok
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := space_big N
  have hWW : KWW N = KW N * KW N := rfl
  have e1 : (KRS N : ℤ) = 55 * N + 45 + (N + 4) * (3 * N + 5) := by
    rw [hs4, hs5]; push_cast; ring
  have e2 : (KWW N : ℤ) = (3 * N + 5) * (3 * N + 5) := by
    rw [hWW, hs5]; push_cast; ring
  have b1 : ((N : ℤ) + 4) * (3 * N + 5) ≤ SPACE N := by
    have : (N + 4) * KW N ≤ SPACE N := by
      have : (N + 4) * KW N ≤ KRS N := by omega
      omega
    rw [hs5] at this; exact_mod_cast this
  have b2 : ((3 : ℤ) * N + 5) * (3 * N + 5) ≤ SPACE N := by
    have h3 : KWW N ≤ (N + 4) * KWW N := Nat.le_mul_of_pos_left _ (by omega)
    have : KWW N ≤ SPACE N := by omega
    rw [hWW, hs5] at this; exact_mod_cast this
  have hNn : (0 : ℤ) ≤ N := by positivity
  have hS : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hs1
  simp only [preK, wp, Expr.Safe, Expr.val, Op.eval, State.setv_loc, State.setv_mem,
    Function.update_apply, hN, Nat.cast_ofNat, Nat.reduceEqDiff, ↓reduceIte]
  simp only [abs_le, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 9 (focus (and_intros <;> first | exact True.intro | omega))
  · intro i hi
    split_ifs <;> first | rfl | omega
  · unfold KBase
    simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, hN]
    refine ⟨True.intro, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [KKIND2_eq]; push_cast; ring
    · rw [KMARK_eq]; push_cast; ring
    · rw [KR_eq]; push_cast; ring
    · rw [KC_eq]; push_cast; ring
    · unfold KSS; rw [KMS_eq]; push_cast; ring
    · unfold KGS; rw [KMS_eq, KW_eq]; push_cast; ring
    · rw [KW_eq]; push_cast; ring
    · rw [e1]; ring
    · rw [e2]
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped
def Agree (σ σ' : State) (L : List ℕ) : Prop := ∀ i, i ∉ L → σ'.loc i = σ.loc i
theorem Agree.refl (σ : State) (L : List ℕ) : Agree σ σ L := fun _ _ => rfl
theorem Agree.setv {σ σ' : State} {L : List ℕ} {x : ℕ} (a : ℤ) (hx : x ∈ L) (h : Agree σ σ' L) :
    Agree σ (σ'.setv x a) L := by
  intro i hi
  have : i ≠ x := fun e => hi (e ▸ hx)
  simp [State.setv, Function.update_apply, this, h i hi]
theorem Agree.trans {σ σ' σ'' : State} {L L' : List ℕ} (h : Agree σ σ' L) (h' : Agree σ' σ'' L')
    (hs : ∀ i, i ∈ L' → i ∈ L) : Agree σ σ'' L := by
  intro i hi
  rw [h' i (fun hh => hi (hs i hh)), h i hi]
theorem Agree.mono {σ σ' : State} {L L' : List ℕ} (h : Agree σ σ' L) (hs : ∀ i, i ∈ L → i ∈ L') :
    Agree σ σ' L' := fun i hi => h i (fun hh => hi (hs i hh))
theorem KBase.agree {σ σ' : State} {N : ℕ} {L : List ℕ} (h : KBase σ N) (ha : Agree σ σ' L)
    (hL : ∀ i, i ∈ L → i ≠ 0 ∧ (i < 30 ∨ 38 < i)) : KBase σ' N := by
  obtain ⟨h0, h30, h31, h32, h33, h34, h35, h36, h37, h38⟩ := h
  have g : ∀ i, (i = 0 ∨ (30 ≤ i ∧ i ≤ 38)) → σ'.loc i = σ.loc i := by
    intro i hi; apply ha; intro hm; have := hL i hm; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g 0 (by omega)]; exact h0
  · rw [g 30 (by omega)]; exact h30
  · rw [g 31 (by omega)]; exact h31
  · rw [g 32 (by omega)]; exact h32
  · rw [g 33 (by omega)]; exact h33
  · rw [g 34 (by omega)]; exact h34
  · rw [g 35 (by omega)]; exact h35
  · rw [g 36 (by omega)]; exact h36
  · rw [g 37 (by omega)]; exact h37
  · rw [g 38 (by omega)]; exact h38
section loops
variable {lim : Limits} {P : Program} {d : ℕ}
theorem forW {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body s : Stmt}
    (a n : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      wp lim body (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))) σ)
    (hT : lo.cost + 1 + ((n - a) * (forOv hi + scost body) + (hi.cost + 3)) ≤ T)
    (hrest : ∀ σ, I n σ → Ends lim P d s σ (T - (lo.cost + 1 + ((n - a) * (forOv hi + scost body) +
      (hi.cost + 3)))) Q) :
    Ends lim P d (.seq (forL x lo hi body) s) σ T Q :=
  Ends.forB a n (scost body) I hlo hloV han hnw h0 hinv
    (fun j σ h1 h2 h3 => ofWp body (hbody j σ h1 h2 h3)) hT hrest
theorem forWL {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body : Stmt}
    (a n : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      wp lim body (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))) σ)
    (hT : lo.cost + 1 + ((n - a) * (forOv hi + scost body) + (hi.cost + 3)) ≤ T)
    (hQ : ∀ σ, I n σ → Q σ) :
    Ends lim P d (forL x lo hi body) σ T Q :=
  Ends.forL' a n (scost body) I hlo hloV han hnw h0 hinv
    (fun j σ h1 h2 h3 => ofWp body (hbody j σ h1 h2 h3)) hT hQ
theorem forGL {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body : Stmt}
    (a n B : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hT : lo.cost + 1 + ((n - a) * (forOv hi + B) + (hi.cost + 3)) ≤ T)
    (hQ : ∀ σ, I n σ → Q σ) :
    Ends lim P d (forL x lo hi body) σ T Q :=
  Ends.forL' a n B I hlo hloV han hnw h0 hinv hbody hT hQ
theorem forGB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body s : Stmt}
    (a n B : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hT : lo.cost + 1 + ((n - a) * (forOv hi + B) + (hi.cost + 3)) ≤ T)
    (hrest : ∀ σ, I n σ → Ends lim P d s σ (T - (lo.cost + 1 + ((n - a) * (forOv hi + B) +
      (hi.cost + 3)))) Q) :
    Ends lim P d (.seq (forL x lo hi body) s) σ T Q :=
  Ends.forB a n B I hlo hloV han hnw h0 hinv hbody hT hrest
theorem seqW {σ : State} {T : ℕ} {Q : State → Prop} {s₁ s₂ : Stmt} (B : ℕ) (hB : scost s₁ ≤ B)
    (hT : B ≤ T) (h : wp lim s₁ (fun σ' => Ends lim P d s₂ σ' (T - B) Q) σ) :
    Ends lim P d (.seq s₁ s₂) σ T Q := by
  refine Ends.seqB (T₁ := scost s₁) (by omega) (Ends.mono (ofWp s₁ h) le_rfl ?_)
  intro σ' h'
  exact Ends.mono h' (by omega) (fun _ h => h)
end loops
theorem b01_mul (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : ℤ) else 0) * (if q then 1 else 0)) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem one_sub_b01 (p : Prop) [Decidable p] :
    (1 : ℤ) - (if p then 1 else 0) = if ¬ p then 1 else 0 := by
  by_cases hp : p <;> simp [hp]
theorem b01_eq_one (p : Prop) [Decidable p] : ((if p then (1 : ℤ) else 0) = 1) ↔ p := by
  by_cases hp : p <;> simp [hp]
theorem b01_congr (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℤ) else 0) = if q then 1 else 0 := by
  by_cases hp : p <;> simp [hp, h.1, h.2] <;> tauto
theorem kindCode_eq0 (x : Kind) : kindCode x = 0 ↔ x = .active := by cases x <;> simp [kindCode]
theorem kindCode_eq1 (x : Kind) : kindCode x = 1 ↔ x = .token := by cases x <;> simp [kindCode]
theorem kindCode_eq2 (x : Kind) : kindCode x = 2 ↔ x = .optional := by cases x <;> simp [kindCode]
theorem cap_cases {N : ℕ} (c : WithTop ℤ) (hc : ∀ z : ℤ, c = (z : WithTop ℤ) → -1 ≤ z ∧ z ≤ N + 3) :
    (c = ⊤ ∧ capCode N c = TOPV N) ∨ ∃ z : ℤ, c = z ∧ capCode N c = z ∧ -1 ≤ z ∧ z ≤ N + 3 := by
  cases c with
  | top => exact Or.inl ⟨rfl, rfl⟩
  | coe z => exact Or.inr ⟨z, rfl, rfl, hc z rfl⟩
theorem capCode_lt {N : ℕ} (c : WithTop ℤ) (hc : ∀ z : ℤ, c = (z : WithTop ℤ) → -1 ≤ z ∧ z ≤ N + 3)
    (τ : ℤ) (hτ : τ < TOPV N) : capCode N c < τ ↔ c < (τ : WithTop ℤ) := by
  rcases cap_cases c hc with ⟨rfl, h⟩ | ⟨z, rfl, h, -⟩
  · rw [h]; simp only [not_top_lt, iff_false, not_lt]; omega
  · rw [h]; exact WithTop.coe_lt_coe.symm
theorem lt_capCode {N : ℕ} (c : WithTop ℤ) (hc : ∀ z : ℤ, c = (z : WithTop ℤ) → -1 ≤ z ∧ z ≤ N + 3)
    (τ : ℤ) (hτ : τ < TOPV N) : τ < capCode N c ↔ (τ : WithTop ℤ) < c := by
  rcases cap_cases c hc with ⟨rfl, h⟩ | ⟨z, rfl, h, -⟩
  · rw [h]; simp only [WithTop.coe_lt_top, iff_true]; exact hτ
  · rw [h]; exact WithTop.coe_lt_coe.symm
theorem capCode_abs {N : ℕ} (c : WithTop ℤ) (hc : ∀ z : ℤ, c = (z : WithTop ℤ) → -1 ≤ z ∧ z ≤ N + 3) :
    -1 ≤ capCode N c ∧ capCode N c ≤ TOPV N := by
  rcases cap_cases c hc with ⟨-, h⟩ | ⟨z, -, h, h1, h2⟩
  · rw [h]; unfold TOPV; omega
  · rw [h]; unfold TOPV; omega
section karr
variable {N m R : ℕ} {K : Kernel (Fin m) ℤ} {mem : ℕ → ℤ}
theorem karr_kind (hK : KArrIs mem N (KKIND2 N) K) (j : ℕ) (hj : j < m) :
    mem (KKIND2 N + j) = kindCode (K.kind ⟨j, hj⟩) := (hK ⟨j, hj⟩).1
theorem karr_mark (hK : KArrIs mem N (KKIND2 N) K) (j : ℕ) (hj : j < m) :
    mem (KMARK N + j) = if K.marked ⟨j, hj⟩ then 1 else 0 := (hK ⟨j, hj⟩).2.1
theorem karr_r (hK : KArrIs mem N (KKIND2 N) K) (j : ℕ) (hj : j < m) :
    mem (KR N + j) = K.r ⟨j, hj⟩ := (hK ⟨j, hj⟩).2.2.1
theorem karr_c (hK : KArrIs mem N (KKIND2 N) K) (j : ℕ) (hj : j < m) :
    mem (KC N + j) = capCode N (K.c ⟨j, hj⟩) := (hK ⟨j, hj⟩).2.2.2
end karr
def eOpt {m : ℕ} (e : ℕ) : Option (Fin m) := if h : 0 < e ∧ e ≤ m then some ⟨e - 1, by omega⟩ else none
theorem eOpt_eq_some {m : ℕ} (e : ℕ) (he : e ≤ m) (w : Fin m) :
    (eOpt e = some w) ↔ (e : ℤ) = (w : ℕ) + 1 := by
  unfold eOpt
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl; simp; omega
    · intro h'; ext; simp; omega
  · simp only [reduceCtorEq, false_iff]; intro h'; omega
end WSR.KMP
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped
theorem toNat_add_cast (a b : ℕ) : (((a : ℕ) : ℤ) + ((b : ℕ) : ℤ)).toNat = a + b := by omega
theorem wt_sub_one_lt (τ : ℤ) (c : WithTop ℤ) :
    (((τ - 1 : ℤ)) : WithTop ℤ) < c ↔ ((τ : ℤ) : WithTop ℤ) ≤ c := by
  cases c with
  | top => exact ⟨fun _ => le_top, fun _ => WithTop.coe_lt_top _⟩
  | coe z => simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega
theorem abs_b01_le (p : Prop) [Decidable p] (w : ℤ) (hw : 1 ≤ w) : |(if p then (1 : ℤ) else 0)| ≤ w := by
  split_ifs <;> simp <;> omega
theorem abs_one_sub_b01_le (p : Prop) [Decidable p] (w : ℤ) (hw : 1 ≤ w) :
    |(1 : ℤ) - (if p then (1 : ℤ) else 0)| ≤ w := by
  split_ifs <;> simp <;> omega
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
section
variable {m : ℕ} (K : Kernel (Fin m) ℤ)
def inRest (t e u : ℕ) (w : Fin m) : Prop :=
  K.kind w = .active ∧ K.r w = t ∧ ¬ (eOpt e = some w) ∧ ¬ (eOpt u = some w)
def tcLow (t e u j : ℕ) : Prop :=
  ∀ w : Fin m, w.val < j → inRest K t e u w → K.c w < ((t : ℤ) : WithTop ℤ) → K.marked w = true
noncomputable def tcG (t e u j : ℕ) : ℕ :=
  cntP (fun w => inRest K t e u w ∧ ((t : ℤ) : WithTop ℤ) ≤ K.c w) j
noncomputable def tcU (t e u j : ℕ) : ℕ :=
  cntP (fun w => inRest K t e u w ∧ ((t : ℤ) : WithTop ℤ) ≤ K.c w ∧ K.marked w = false) j
theorem tierOK_iff (t e u jj : ℕ) :
    TierOK K t (eOpt e) (eOpt u) jj ↔
      tcLow K t e u m ∧ tcU K t e u m ≤ 2 * jj ∧ 2 * jj ≤ tcG K t e u m := by
  have hr : ∀ w, w ∈ rest K t (eOpt e) (eOpt u) ↔ inRest K t e u w := by
    intro w; simp [rest, inRest, eq_comm, ne_comm]
  unfold TierOK tcU tcG
  rw [cntP_full, cntP_full]
  have e1 : ((rest K t (eOpt e) (eOpt u)).filter fun w => K.marked w = false ∧
      ((t : ℤ) : WithTop ℤ) ≤ K.c w) =
      Finset.univ.filter (fun w => inRest K t e u w ∧ ((t : ℤ) : WithTop ℤ) ≤ K.c w ∧
        K.marked w = false) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]; tauto
  have e2 : ((rest K t (eOpt e) (eOpt u)).filter fun w => ((t : ℤ) : WithTop ℤ) ≤ K.c w) =
      Finset.univ.filter (fun w => inRest K t e u w ∧ ((t : ℤ) : WithTop ℤ) ≤ K.c w) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr]
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun w _ hw hc => h1 w ((hr w).2 hw) hc, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun w hw hc => h1 w w.isLt ((hr w).1 hw) hc, h2, h3⟩
theorem tcLow_zero (t e u : ℕ) : tcLow K t e u 0 := fun w hw => absurd hw (Nat.not_lt_zero _)
theorem tcLow_succ (t e u j : ℕ) (hj : j < m) :
    tcLow K t e u (j + 1) ↔ tcLow K t e u j ∧
      (inRest K t e u ⟨j, hj⟩ → K.c ⟨j, hj⟩ < ((t : ℤ) : WithTop ℤ) → K.marked ⟨j, hj⟩ = true) := by
  constructor
  · intro h; exact ⟨fun w hw => h w (by omega), h ⟨j, hj⟩ (by simp)⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
    · exact h1 w hw
    · have : w = ⟨j, hj⟩ := Fin.ext hw
      subst this; exact h2
theorem tcLow_mono (t e u j : ℕ) (hj : m ≤ j) : tcLow K t e u j ↔ tcLow K t e u m := by
  constructor
  · intro h w hw; exact h w (by omega)
  · intro h w _; exact h w w.isLt
end
theorem tcP1 (A a b c d c' mk : Prop) : (A ∧ ¬(((((a ∧ b) ∧ ¬c) ∧ ¬d) ∧ c') ∧ ¬mk)) ↔
    A ∧ (a ∧ b ∧ ¬c ∧ ¬d → c' → mk) := by tauto
theorem tcP2 (a b c d e : Prop) (mk : Bool) : ((((a ∧ b) ∧ ¬c) ∧ ¬d) ∧ e) ∧ ¬mk = true ↔
    (a ∧ b ∧ ¬c ∧ ¬d) ∧ e ∧ mk = false := by
  cases mk <;> simp <;> tauto
theorem tcP3 (a b c d e : Prop) : (((a ∧ b) ∧ ¬c) ∧ ¬d) ∧ e ↔ (a ∧ b ∧ ¬c ∧ ¬d) ∧ e := by tauto
def LTC : List ℕ := [8, 9, 10, 40, 41, 42, 43, 44, 45, 46]
def TCPost {m : ℕ} (K : Kernel (Fin m) ℤ) (t e u : ℕ) (σ σ' : State) : Prop :=
  σ'.mem = σ.mem ∧ Agree σ σ' LTC ∧
    σ'.loc 8 = (if tcLow K t e u m then 1 else 0) ∧ σ'.loc 9 = tcU K t e u m ∧
    σ'.loc 10 = tcG K t e u m
def cTC (m : ℕ) : ℕ := 20 + m * 400
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem tcB_spec {N m R h : ℕ} (hok : OkL lim N d h) {K : Kernel (Fin m) ℤ} {mem : ℕ → ℤ}
    (hK : KArrIs mem N (KKIND2 N) K) (hW : KWf N K R) (σ : State) (t e u : ℕ)
    (hb : KBase σ N) (hm1 : σ.loc 1 = m) (hmem : σ.mem = mem) (ht : σ.loc 3 = t)
    (he : σ.loc 4 = e) (hu : σ.loc 7 = u) (htN : t ≤ N + 3) (hem : e ≤ m) (hum : u ≤ m) :
    Ends lim P d tcB σ (cTC m) (TCPost K t e u σ) := by
  have hw := okw hok
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  have hS := (space_big N).1
  have hSz : (60 : ℤ) * N + 60 ≤ SPACE N := by exact_mod_cast hS
  have hN0 : (0 : ℤ) ≤ N := by positivity
  have hw1 : (1024 : ℤ) ≤ lim.word := by linarith
  obtain ⟨hb0, hb30, hb31, hb32, hb33, -, -, -, -, -⟩ := hb
  unfold tcB
  refine Ends.setB (by simp; linarith) (by simp [cTC]; omega) ?_
  refine Ends.setB (by simp; linarith) (by simp [cTC]; omega) ?_
  refine Ends.setB (by simp; linarith) (by simp [cTC]; omega) ?_
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = mem ∧ Agree σ σ' LTC ∧ σ'.loc 46 = j ∧
    σ'.loc 8 = (if tcLow K t e u j then 1 else 0) ∧ σ'.loc 9 = tcU K t e u j ∧
    σ'.loc 10 = tcG K t e u j
  have hL : ∀ x : ℕ, x ∈ LTC → ∀ (σ' : State) (a : ℤ), Agree σ σ' LTC → Agree σ (σ'.setv x a) LTC :=
    fun x hx σ' a h => Agree.setv a hx h
  refine forWL (I := I) 0 m ?_ rfl (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_ ?_ ?_
  · simp; linarith
  · refine ⟨by simp [hmem], ?_, by simp, ?_, ?_, ?_⟩
    · exact hL 46 (by simp [LTC]) _ _ (hL 10 (by simp [LTC]) _ _ (hL 9 (by simp [LTC]) _ _
        (hL 8 (by simp [LTC]) _ _ (Agree.refl σ LTC))))
    · simp [tcLow_zero]
    · simp [tcU, cntP_zero]
    · simp [tcG, cntP_zero]
  · rintro j σ' - - ⟨-, hag, h46, -⟩
    refine ⟨h46, trivial, ?_⟩
    simp only [Expr.val]; rw [hag 1 (by simp [LTC]), hm1]
  · rintro j σ' - hj ⟨hmem', hag, h46, h8, h9, h10⟩
    have g : ∀ i, i ∉ LTC → σ'.loc i = σ.loc i := hag
    have h0' := g 0 (by simp [LTC]); have h1' := g 1 (by simp [LTC])
    have h3' := g 3 (by simp [LTC]); have h4' := g 4 (by simp [LTC])
    have h7' := g 7 (by simp [LTC]); have h30' := g 30 (by simp [LTC])
    have h31' := g 31 (by simp [LTC]); have h32' := g 32 (by simp [LTC])
    have h33' := g 33 (by simp [LTC])
    have hw1' : (1 : ℤ) ≤ lim.word := by linarith
    simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
      State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h0', h1', h3', h4', h7', h30', h31', h32', h33', h46, hb30, hb31, hb32, hb33, ht, he, hu, hm1,
      hmem', Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    have ek := karr_kind hK j hj; have er := karr_r hK j hj
    have ec := karr_c hK j hj; have emk := karr_mark hK j hj
    have hcw := hc ⟨j, hj⟩
    have c1 := capCode_lt _ hcw (t : ℤ) (by unfold TOPV; omega)
    have c2 := lt_capCode _ hcw ((t : ℤ) - 1) (by unfold TOPV; omega)
    have e1 : ((e : ℤ) = (j : ℤ) + 1) ↔ eOpt e = some ⟨j, hj⟩ := (eOpt_eq_some e hem ⟨j, hj⟩).symm
    have e2 : ((u : ℤ) = (j : ℤ) + 1) ↔ eOpt u = some ⟨j, hj⟩ := (eOpt_eq_some u hum ⟨j, hj⟩).symm
    simp only [toNat_add_cast, ek, er, ec, emk, kindCode_eq0, c1, c2, wt_sub_one_lt, e1, e2,
      b01_eq_one, b01_mul, one_sub_b01, h8, h9, h10, abs_b01_le _ _ hw1', true_and, and_true]
    have hG : tcG K t e u j ≤ m := cntP_le _ _
    have hU : tcU K t e u j ≤ m := cntP_le _ _
    have hsp := hok.space
    have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
    and_intros
    all_goals first
      | exact True.intro
      | (simp only [Limits.Addr]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> omega)
      | (rw [abs_le]; constructor <;> split_ifs <;> omega)
      | omega
      | skip
    · simp only [State.setv_mem, hmem']
    · intro i hi; have h' := hag i hi
      simp only [LTC, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [State.setv_loc, hi, h']
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      apply b01_congr; rw [tcLow_succ K t e u j hj]; unfold inRest; exact tcP1 _ _ _ _ _ _ _
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      unfold tcU; rw [cntP_succ _ _ hj]; push_cast; congr 1; apply b01_congr; unfold inRest; exact tcP2 _ _ _ _ _ _
    · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      unfold tcG; rw [cntP_succ _ _ hj]; push_cast; congr 1; apply b01_congr; unfold inRest; exact tcP3 _ _ _ _ _
  · simp only [scost, scost_flagS, Expr.cost, Cond.cost, forOv, cTC]
    omega
  · rintro σ' ⟨h1, h2, -, h4, h5, h6⟩
    exact ⟨by rw [h1, hmem], h2, h4, h5, h6⟩
end
end WSR.KMP
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.KMP
open Light WSR TwoMasterRoommates.Capped Classical
theorem wp_mono {lim : Limits} : ∀ (s : Stmt) {Q Q' : State → Prop} {σ : State},
    (∀ σ, Q σ → Q' σ) → wp lim s Q σ → wp lim s Q' σ
  | .skip, _, _, _, h, hw => h _ hw
  | .set _ _, _, _, _, h, hw => ⟨hw.1, h _ hw.2⟩
  | .store _ _, _, _, _, h, hw => ⟨hw.1, hw.2.1, hw.2.2.1, h _ hw.2.2.2⟩
  | .seq s₁ s₂, _, _, _, h, hw => wp_mono s₁ (fun _ h' => wp_mono s₂ h h') hw
  | .ite _ s₁ s₂, _, _, _, h, hw =>
      ⟨hw.1, fun hc => wp_mono s₁ h (hw.2.1 hc), fun hc => wp_mono s₂ h (hw.2.2 hc)⟩
  | .while _ _, _, _, _, _, hw => hw.elim
  | .call _ _ _, _, _, _, _, hw => hw.elim
theorem scost_preK : scost preK = 52 := by
  simp [scost, preK, Expr.cost]
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem preB {N d0 h0 : ℕ} (hok : OkL lim N d0 h0) {σ : State}
    (hN : σ.loc 0 = N) {s : Stmt} {T : ℕ} {Q : State → Prop} (hT : 52 ≤ T)
    (h : ∀ σ', σ'.mem = σ.mem → (∀ i, i < 30 → σ'.loc i = σ.loc i) → KBase σ' N →
      Ends lim P d s σ' (T - 52) Q) :
    Ends lim P d (.seq preK s) σ T Q := by
  have := wpB (P := P) (d := d) (s := preK) (s' := s) (T := T) (Q := Q) (by rw [scost_preK]; exact hT)
    (wp_mono preK (fun σ' ⟨a, b, c⟩ => by rw [scost_preK]; exact h σ' a b c) (preK_wp hok σ hN))
  exact this
theorem forGL' {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body : Stmt}
    (a n B L : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hL : n - a ≤ L)
    (hT : lo.cost + hi.cost + 4 + L * (forOv hi + B) ≤ T)
    (hQ : ∀ σ, I n σ → Q σ) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  refine forGL a n B I hlo hloV han hnw h0 hinv hbody ?_ hQ
  have := Nat.mul_le_mul_right (forOv hi + B) hL
  omega
theorem forGB' {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body s : Stmt}
    (a n B L : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      Ends lim P d body σ B (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))))
    (hL : n - a ≤ L) (C : ℕ)
    (hT : lo.cost + hi.cost + 4 + L * (forOv hi + B) + C ≤ T)
    (hrest : ∀ σ, I n σ → Ends lim P d s σ C Q) :
    Ends lim P d (.seq (forL x lo hi body) s) σ T Q := by
  have := Nat.mul_le_mul_right (forOv hi + B) hL
  refine forGB a n B I hlo hloV han hnw h0 hinv hbody (by omega) ?_
  intro σ' h'
  exact Ends.mono (hrest σ' h') (by omega) (fun _ h => h)
theorem forWL' {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {lo hi : Expr} {body : Stmt}
    (a n L : ℕ) (I : ℕ → State → Prop)
    (hlo : lo.Safe lim σ) (hloV : lo.val σ = a) (han : a ≤ n) (hnw : (n : ℤ) + 1 ≤ lim.word)
    (h0 : I a (σ.setv x a))
    (hinv : ∀ j σ, a ≤ j → j ≤ n → I j σ → σ.loc x = j ∧ hi.Safe lim σ ∧ hi.val σ = n)
    (hbody : ∀ j σ, a ≤ j → j < n → I j σ →
      wp lim body (fun σ' => σ'.loc x = j ∧ I (j + 1) (σ'.setv x (j + 1))) σ)
    (hL : n - a ≤ L)
    (hT : lo.cost + hi.cost + 4 + L * (forOv hi + scost body) ≤ T)
    (hQ : ∀ σ, I n σ → Q σ) :
    Ends lim P d (forL x lo hi body) σ T Q :=
  forGL' a n (scost body) L I hlo hloV han hnw h0 hinv
    (fun j σ h1 h2 h3 => ofWp body (hbody j σ h1 h2 h3)) hL hT hQ
end
theorem b01_or (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℤ) else 0) + (if q then 1 else 0) - (if p then 1 else 0) * (if q then 1 else 0) =
      if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem b01_or' (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : ℤ) else 0) + (if q then 1 else 0) - (if p ∧ q then 1 else 0) =
      if p ∨ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem wt_lt_iff (c : WithTop ℤ) (x : ℤ) : c < ((x : ℤ) : WithTop ℤ) ↔ c ≤ ((x - 1 : ℤ) : WithTop ℤ) := by
  cases c with
  | top => simp
  | coe z => rw [WithTop.coe_lt_coe, WithTop.coe_le_coe]; omega
theorem dz_le_iff {m : ℕ} (K : Kernel (Fin m) ℤ) (w : Fin m) (τ : ℤ) :
    dz K w ≤ (τ : WithTop ℤ) ↔ K.c w ≤ (τ : WithTop ℤ) ∨ K.r w ≤ τ := by
  unfold dz; rw [min_le_iff, WithTop.coe_le_coe]
theorem karr_low {N m : ℕ} {K : Kernel (Fin m) ℤ} {mem mem' : ℕ → ℤ}
    (hK : KArrIs mem N (KKIND2 N) K) (hm : m ≤ KM N) (h : ∀ a, a < KMS N → mem' a = mem a) :
    KArrIs mem' N (KKIND2 N) K := by
  intro x
  have hx := x.isLt
  have e1 := KKIND2_eq N; have e2 := KMARK_eq N; have e3 := KR_eq N; have e4 := KC_eq N
  have e5 := KMS_eq N
  have hmK : m ≤ 3 * N + 3 := hm
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  exact hK x
def LCL : List ℕ := [3, 30, 31, 32, 33, 34, 35, 36, 37, 38]
def cClr (N : ℕ) : ℕ := 100 + (4 * N + 8) ^ 3 * 20
set_option maxHeartbeats 1000000 in
theorem clr_spec {lim : Limits} {P : Program} {d N d0 h0 : ℕ} (hok : OkL lim N d0 h0) (σ : State)
    (hN : σ.loc 0 = N) :
    Ends lim P d clrBody σ (cClr N) (fun σ' => ∀ a, σ'.mem a =
      if KRS N ≤ a ∧ a < KRS N + (N + 4) * KWW N then 0 else σ.mem a) := by
  have hw := okw hok
  have hsp := hok.space
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := space_big N
  have hWW : KWW N = KW N * KW N := rfl
  unfold clrBody
  refine preB hok hN (by unfold cClr; omega) ?_
  intro σ1 hm1 _ hb1
  have hb := KBase_eq hb1
  obtain ⟨hb0, -, -, -, -, -, -, hb36⟩ := hb
  obtain ⟨-, -, -, -, -, -, -, -, hb37, hb38⟩ := hb1
  have hS : (SPACE N : ℤ) * 1024 + 1024 ≤ lim.word := hw
  have hKW : ((KWW N : ℕ) : ℤ) ≤ SPACE N := by
    have : KWW N ≤ (N + 4) * KWW N := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (show KWW N ≤ SPACE N by omega)
  have hNS : ((N : ℕ) : ℤ) + 4 ≤ SPACE N := by exact_mod_cast (show N + 4 ≤ SPACE N by omega)
  have hNW : (((N + 4) * KWW N : ℕ) : ℤ) ≤ SPACE N := by exact_mod_cast hs3
  have hKRS : ((KRS N + (N + 4) * KWW N : ℕ) : ℤ) ≤ SPACE N := by exact_mod_cast hs2
  have hspz : ((SPACE N : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  let I : ℕ → State → Prop := fun j σ' => σ'.loc 3 = j ∧ Agree σ1 σ' [3] ∧
    ∀ a, σ'.mem a = if KRS N ≤ a ∧ a < KRS N + j then 0 else σ.mem a
  have hL3 : (N + 4) * KWW N - 0 ≤ (4 * N + 8) ^ 3 := by
    rw [hWW, hs5, Nat.sub_zero]
    have h1 : N + 4 ≤ 4 * N + 8 := by omega
    have h2 : 3 * N + 5 ≤ 4 * N + 8 := by omega
    calc (N + 4) * ((3 * N + 5) * (3 * N + 5)) ≤ (4 * N + 8) * ((4 * N + 8) * (4 * N + 8)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ = (4 * N + 8) ^ 3 := by ring
  refine forWL' (I := I) 0 ((N + 4) * KWW N) ((4 * N + 8) ^ 3) (by simp; linarith) rfl (Nat.zero_le _)
    (by linarith) ?_ ?_ ?_ hL3 ?_ ?_
  · refine ⟨by simp [State.setv], Agree.setv _ (by simp) (Agree.refl _ _), ?_⟩
    intro a; simp only [State.setv_mem, hm1]; simp
  · rintro j σ' - - ⟨h3, hag, -⟩
    have g38 : σ'.loc 38 = KWW N := by rw [hag 38 (by simp), hb38]
    have g0 : σ'.loc 0 = N := by rw [hag 0 (by simp), hb0]
    refine ⟨h3, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, g38, g0, true_and]
      have p1 : (0 : ℤ) ≤ N := by positivity
      have p2 : (0 : ℤ) ≤ KWW N := by positivity
      push_cast at hNW
      simp only [Nat.cast_ofNat]
      refine ⟨⟨by linarith, ?_⟩, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith
    · simp only [Expr.val, Op.eval, g38, g0]; push_cast; ring
  · rintro j σ' - hj ⟨h3, hag, hmem⟩
    have g37 : σ'.loc 37 = KRS N := by rw [hag 37 (by simp), hb37]
    simp only [wp, Expr.Safe, Expr.val, Op.eval, g37, h3, true_and, Limits.Addr]
    have hj' : ((j : ℕ) : ℤ) < (N + 4) * KWW N := by exact_mod_cast hj
    have hKRS' := hKRS; push_cast at hKRS'
    and_intros
    · rw [abs_le]; constructor <;> linarith
    · simp; linarith
    · omega
    · linarith
    · rw [State.setm_loc]; exact h3
    · simp only [State.setv_loc, Function.update_apply, if_true]; push_cast; rfl
    · refine Agree.setv _ (by simp) ?_
      intro i hi; simp only [State.setm]; exact hag i hi
    · intro a
      simp only [State.setv_mem, State.setm, Function.update_apply]
      have e : (((KRS N : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat = KRS N + j := by omega
      rw [e]
      by_cases ha : a = KRS N + j
      · subst ha; simp
      · rw [if_neg ha, hmem a]
        congr 1; apply propext; omega
  · unfold cClr; simp only [Expr.cost, forOv, scost]; generalize (4 * N + 8) ^ 3 = L; omega
  · rintro σ' ⟨-, -, hmem⟩ a; exact hmem a
def LS0 : List ℕ := [3, 4, 5, 6, 7, 8, 9]
def cS0 (N : ℕ) : ℕ := 200 + (4 * N + 8) * (100 + (4 * N + 8) * 200)
def s0p1 {m : ℕ} (K : Kernel (Fin m) ℤ) (i : ℕ) (w : Fin m) : Prop :=
  K.kind w = .token ∧ K.r w ≤ (i : ℤ) - 1
def s0p2 {m : ℕ} (K : Kernel (Fin m) ℤ) (i : ℕ) (w : Fin m) : Prop :=
  K.kind w = .active ∧ dz K w ≤ (((i : ℤ) - 1 : ℤ) : WithTop ℤ)
theorem S0_cnt {m : ℕ} (K : Kernel (Fin m) ℤ) (i : ℕ) :
    S0 K ((i : ℤ) - 1) = (cntP (s0p1 K i) m : ℤ) - cntP (s0p2 K i) m := by
  unfold S0; rw [cntP_full, cntP_full]; congr 3 <;> ext x <;> simp [s0p1, s0p2]
set_option maxHeartbeats 1000000 in
theorem s0_spec {lim : Limits} {P : Program} {d N d0 h0 m R : ℕ} (hok : OkL lim N d0 h0)
    {K : Kernel (Fin m) ℤ} (hW : KWf N K R) (σ : State) (hK : KArrIs σ.mem N (KKIND2 N) K)
    (hN : σ.loc 0 = N) (hm : σ.loc 1 = m) (hR : σ.loc 2 = R) :
    Ends lim P d s0Body σ (cS0 N) (fun σ' =>
      (∀ a, (a < KSS N ∨ KSS N + (R + 1) ≤ a) → σ'.mem a = σ.mem a) ∧
      ∀ i, i < R + 1 → σ'.mem (KSS N + i) = S0 K ((i : ℤ) - 1)) := by
  have hw := okw hok
  have hsp := hok.space
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := space_big N
  obtain ⟨hmK, hRN, hr, hc⟩ := hW
  have hmN : m ≤ 3 * N + 3 := hmK
  have hl1 := KKIND2_eq N; have hl2 := KMARK_eq N; have hl3 := KR_eq N; have hl4 := KC_eq N
  have hl5 := KMS_eq N
  have hKSS : KSS N = 52 * N + 40 := hl5
  unfold s0Body
  refine preB hok hN (by unfold cS0; nlinarith) ?_
  intro σ1 hm1 hloc1 hb1
  have hb := hb1
  obtain ⟨hb0, hb30, hb31, hb32, hb33, hb34, -, -, -, -⟩ := hb
  have g1 : σ1.loc 1 = m := by rw [hloc1 1 (by omega), hm]
  have g2 : σ1.loc 2 = R := by rw [hloc1 2 (by omega), hR]
  let I : ℕ → State → Prop := fun i σ' => σ'.loc 3 = i ∧ Agree σ1 σ' LS0 ∧
    (∀ a, (a < KSS N ∨ KSS N + i ≤ a) → σ'.mem a = σ.mem a) ∧
    ∀ i', i' < i → σ'.mem (KSS N + i') = S0 K ((i' : ℤ) - 1)
  refine forGL' (I := I) 0 (R + 1) (40 + (4 * N + 8) * 200) (4 * N + 8) (by simp; linarith) rfl
    (Nat.zero_le _) (by push_cast; linarith) ?_ ?_ ?_ (by omega) ?_ ?_
  · refine ⟨by simp, Agree.setv _ (by simp [LS0]) (Agree.refl _ _), ?_, ?_⟩
    · intro a _; simp [hm1]
    · intro i' h; omega
  · rintro j σ' - - ⟨h3, hag, -⟩
    refine ⟨h3, ?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, hag 2 (by simp [LS0]), g2, true_and]
      constructor
      · simp; linarith
      · rw [abs_le]; constructor <;> push_cast <;> linarith
    · simp only [Expr.val, Op.eval, hag 2 (by simp [LS0]), g2]; push_cast; ring
  · rintro i σ' - hi ⟨h3, hag, hmo, hmi⟩
    have hK' : KArrIs σ'.mem N (KKIND2 N) K :=
      karr_low hK hmK (fun a ha => hmo a (Or.inl (by rw [hKSS]; rw [hl5] at ha; omega)))
    refine Ends.setB (by simp; linarith) (by simp; omega) ?_
    let I2 : ℕ → State → Prop := fun j σ'' => σ''.mem = σ'.mem ∧ Agree σ1 σ'' LS0 ∧
      σ''.loc 3 = i ∧ σ''.loc 5 = j ∧
      σ''.loc 4 = (cntP (s0p1 K i) j : ℤ) - cntP (s0p2 K i) j
    refine forGB' (I := I2) 0 m 80 (4 * N + 8) (by simp; linarith) rfl (Nat.zero_le _)
      (by push_cast; linarith) ?_ ?_ ?_ (by omega) 20 ?_ ?_
    · refine ⟨by simp, ?_, ?_, by simp, ?_⟩
      · exact Agree.setv _ (by simp [LS0]) (Agree.setv _ (by simp [LS0]) hag)
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h3
      · simp [cntP_zero]
    · rintro j σ'' - - ⟨-, hag2, -, h5, -⟩
      refine ⟨h5, trivial, ?_⟩
      simp only [Expr.val]; rw [hag2 1 (by simp [LS0]), g1]
    · rintro j σ'' - hj ⟨hmem2, hag2, h3', h5, h4⟩
      have hw1' : (1 : ℤ) ≤ lim.word := by linarith
      refine Ends.mono (ofWp _ ?_) (by simp [scost, scost_flagS, Expr.cost, Cond.cost]) (fun _ h => h)
      have e30 : σ''.loc 30 = (KKIND2 N : ℤ) := by rw [hag2 30 (by simp [LS0]), hb30]
      have e32 : σ''.loc 32 = (KR N : ℤ) := by rw [hag2 32 (by simp [LS0]), hb32]
      have e33 : σ''.loc 33 = (KC N : ℤ) := by rw [hag2 33 (by simp [LS0]), hb33]
      simp only [wp, wp_flagS (hw := by linarith), Expr.Safe, Expr.val, Cond.Safe, bfl_eq, bfl_lt,
        State.setv_loc, State.setv_mem, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        e30, e32, e33, h3', h5, h4, hmem2, Op.eval, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
      have ek := karr_kind hK' j hj; have er := karr_r hK' j hj
      have ec := karr_c hK' j hj
      have hcw := hc ⟨j, hj⟩
      have c1 := capCode_lt _ hcw (i : ℤ) (by unfold TOPV; omega)
      simp only [toNat_add_cast, ek, er, ec, kindCode_eq0, kindCode_eq1, c1,
        b01_eq_one, b01_mul, abs_b01_le _ _ hw1', true_and, and_true]
      have hG : cntP (s0p1 K i) j ≤ m := cntP_le _ _
      have hU : cntP (s0p2 K i) j ≤ m := cntP_le _ _
      and_intros
      all_goals first
        | exact True.intro
        | (simp only [Limits.Addr]; constructor <;> omega)
        | (rw [abs_le]; constructor <;> omega)
        | (rw [abs_le]; constructor <;> split_ifs <;> omega)
        | omega
        | skip
      · simp only [State.setv_mem, hmem2]
      · intro i0 hi0; have h' := hag2 i0 hi0
        simp only [LS0, List.mem_cons, List.not_mem_nil, or_false, not_or] at hi0
        simp [State.setv_loc, hi0, h']
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; exact h3'
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]; push_cast; rfl
      · simp only [State.setv_loc, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
        rw [cntP_succ _ _ hj, cntP_succ _ _ hj]; push_cast
        rw [b01_or', b01_mul]
        have q1 : (K.kind ⟨j, hj⟩ = .token ∧ K.r ⟨j, hj⟩ < (i : ℤ)) ↔ s0p1 K i ⟨j, hj⟩ := by
          unfold s0p1; constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
        have q2 : (K.kind ⟨j, hj⟩ = .active ∧ (K.c ⟨j, hj⟩ < ((i : ℕ) : WithTop ℤ) ∨
            K.r ⟨j, hj⟩ < (i : ℤ))) ↔ s0p2 K i ⟨j, hj⟩ := by
          have ci : ((i : ℕ) : WithTop ℤ) = (((i : ℕ) : ℤ) : WithTop ℤ) := by norm_cast
          unfold s0p2; rw [dz_le_iff, ← wt_lt_iff, ci]
          constructor <;> rintro ⟨a, b⟩ <;> refine ⟨a, ?_⟩ <;> rcases b with b | b
          · exact Or.inl b
          · exact Or.inr (by omega)
          · exact Or.inl b
          · exact Or.inr (by omega)
        rw [b01_congr _ _ q1, b01_congr _ _ q2]; ring
    · simp only [Expr.cost, forOv]; generalize 4 * N + 8 = L; omega
    · rintro σ'' ⟨hmem2, hag2, h3', -, h4⟩
      have e34 : σ''.loc 34 = (KSS N : ℤ) := by rw [hag2 34 (by simp [LS0]), hb34]
      have hi' : i ≤ R := by omega
      refine Ends.storeL ?_ (by simp [Expr.Safe]) ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, e34, h3', true_and]
        rw [abs_le]; constructor <;> push_cast <;> omega
      · simp only [Expr.val, Op.eval, e34, h3', Limits.Addr]; constructor <;> push_cast <;> omega
      · simp only [Expr.val, Op.eval, e34, h3', State.setm_loc, State.setm_mem]
        have ea : (((KSS N : ℕ) : ℤ) + ((i : ℕ) : ℤ)).toNat = KSS N + i := by omega
        rw [ea]
        refine ⟨by simp only [State.setm_loc, h3'], ?_, ?_, ?_, ?_⟩
        · simp
        · refine Agree.setv _ (by simp [LS0]) ?_
          intro i0 hi0; exact hag2 i0 hi0
        · intro a ha
          simp only [State.setv_mem, State.setm_mem, Function.update_apply]
          rw [if_neg (by omega), hmem2]; exact hmo a (by omega)
        · intro i' hi''
          simp only [State.setv_mem, State.setm_mem, Function.update_apply]
          by_cases hh : i' = i
          · subst hh; rw [if_pos rfl, h4, S0_cnt]
          · rw [if_neg (by omega), hmem2]; exact hmi i' (by omega)
  · apply Nat.le_sub_of_add_le; unfold cS0; simp only [Expr.cost, forOv]
    generalize 4 * N + 8 = L
    have := Nat.mul_le_mul_left L (show 1 + 1 + 1 + 7 + (40 + L * 200) ≤ 100 + L * 200 by omega)
    omega
  · rintro σ' ⟨-, -, hmo, hmi⟩
    exact ⟨hmo, hmi⟩
end WSR.KMP


