-- Prove2me | Definitions.hex_dc.hex_ad.Def_CB_01
-- name    : CB_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:22:30.127313+00:00
-- url     : https://prove2.me/theorems/dcadc63c-e1bc-4047-8f74-74893a76316b
-- title:
--   Coordinating Boundaries library, part 01
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.BR.Base`, `Solutions.BR.Sim`, `Solutions.BR.Loop`, `Solutions.BR.PB`, `Solutions.WRAP.EncFacts`, `Solutions.Iface.Wrap`, `Solutions.WRAP.Avg`, `Solutions.Iface.Alg`, `Solutions.Iface.LP`, `Solutions.Iface.Parse`, `Solutions.Iface.Struct` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_45.hex_72.Def_CoordBoundaries_Throughput_Problem
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_b2.hex_86.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Option
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool

section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
def sq : List St → St
  | [] => .skip
  | s :: l => .seq s (sq l)
theorem wp_sq (W : ℕ) : ∀ (l : List St) (Q : (ℕ → ℤ) → Prop),
    wp W (sq l) Q = l.foldr (fun s Q => wp W s Q) Q
  | [], _ => rfl
  | s :: l, Q => by simp only [sq, wp, List.foldr_cons, wp_sq W l Q]
theorem dok_sq : ∀ (l : List St), (∀ s ∈ l, s.dok = true) → (sq l).dok = true
  | [], _ => rfl
  | s :: l, h => by
    simp only [sq, St.dok, Bool.and_eq_true]
    exact ⟨h s (by simp), dok_sq l (fun t ht => h t (by simp [ht]))⟩
def chain (x : ℕ) (f : ℕ → St) : ℕ → ℕ → St
  | _, 0 => .skip
  | lo, n + 1 => St.ifEq (.v x) (.c (lo : ℤ)) (f lo) (chain x f (lo + 1) n)
theorem dok_chain (x : ℕ) (f : ℕ → St) (hf : ∀ v, (f v).dok = true) :
    ∀ n lo, (chain x f lo n).dok = true
  | 0, _ => rfl
  | n + 1, lo => by
    simp [chain, St.ifEq, St.dok, Ex.depth, hf, dok_chain x f hf n (lo + 1)]
theorem wp_chain {W : ℕ} (x : ℕ) (f : ℕ → St) (Q : (ℕ → ℤ) → Prop) :
    ∀ n lo j (σ : ℕ → ℤ), 16 ≤ x → σ x = ((lo + j : ℕ) : ℤ) → j < n → lo + n < 2 ^ W →
      wp W (f (lo + j)) Q σ → wp W (chain x f lo n) Q σ
  | 0, _, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, lo, j, σ, hx, hσ, hj, hW, h => by
    have hlo : ((lo : ℤ)).natAbs < 2 ^ W := by simp; omega
    simp only [chain, St.ifEq, wp, Ex.ok, Ex.eval]
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · refine ⟨hx, hlo, fun _ => ⟨hlo, hx, fun _ => ?_, fun h' => absurd (by rw [hσ]; simp) h'⟩, fun h' =>
        absurd (by rw [hσ]; simp) h'⟩
      simpa using h
    · refine ⟨hx, hlo, fun h' => absurd h' (by rw [hσ]; push_cast; omega), fun _ => ?_⟩
      exact wp_chain x f Q n (lo + 1) (j - 1) σ hx (by rw [hσ]; push_cast; omega) (by omega)
        (by omega) (by rw [show lo + 1 + (j - 1) = lo + j by omega]; exact h)
def disp : List (ℕ × ℕ) → (List ℕ → St) → St
  | [], f => f []
  | (x, b) :: rest, f => chain x (fun v => disp rest (fun vs => f (v :: vs))) 0 b
theorem dok_disp : ∀ (xs : List (ℕ × ℕ)) (f : List ℕ → St), (∀ vs, (f vs).dok = true) →
    (disp xs f).dok = true
  | [], _, h => h []
  | (x, b) :: rest, f, h => dok_chain x _ (fun v => dok_disp rest _ (fun vs => h (v :: vs))) b 0
theorem wp_disp {W : ℕ} (Q : (ℕ → ℤ) → Prop) (σ : ℕ → ℤ) :
    ∀ (xs : List (ℕ × ℕ)) (f : List ℕ → St) (vals : List ℕ),
      List.Forall₂ (fun (p : ℕ × ℕ) (v : ℕ) => 16 ≤ p.1 ∧ σ p.1 = (v : ℤ) ∧ v < p.2 ∧ p.2 < 2 ^ W) xs vals →
      wp W (f vals) Q σ → wp W (disp xs f) Q σ
  | [], f, vals, h, hw => by cases h; exact hw
  | (x, b) :: rest, f, vals, h, hw => by
    cases h with
    | cons h1 h2 =>
      rename_i v vs
      obtain ⟨hx, hσ, hv, hb⟩ := h1
      exact wp_chain x _ Q b 0 v σ hx (by simpa using hσ) hv (by simpa using hb)
        (by simpa using wp_disp Q σ rest (fun vs' => f (v :: vs')) vs h2 hw)
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing
def sc : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2
def sd : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none
@[simp] theorem sd_sc : ∀ s, sd (sc s) = s
  | none => rfl
  | some false => rfl
  | some true => rfl
theorem sc_le : ∀ s, sc s ≤ 2
  | none => by simp [sc]
  | some false => by simp [sc]
  | some true => by simp [sc]
section codes
variable {Q : Type} {m : ℕ} (e : Q ≃ Fin m)
def qc : Option Q → ℕ
  | none => 0
  | some q => (e q : ℕ) + 1
def qd : ℕ → Option Q
  | 0 => none
  | v + 1 => if h : v < m then some (e.symm ⟨v, h⟩) else none
@[simp] theorem qd_qc (s : Option Q) : qd e (qc e s) = s := by
  cases s with
  | none => rfl
  | some q => simp [qc, qd]
theorem qc_le (s : Option Q) : qc e s ≤ m := by
  cases s with
  | none => simp [qc]
  | some q => simp only [qc]; have := (e q).isLt; omega
theorem qc_some_pos (q : Q) : 1 ≤ qc e (some q) := by simp [qc]
end codes
def vST : ℕ := 20
def vIP : ℕ := 21
def vN : ℕ := 22
def vIW : ℕ := 23
def vOB : ℕ := 24
def vOC : ℕ := 25
def vINS : ℕ := 29
def vH (i : ℕ) : ℕ := 100 + 2 * i
def vS (i : ℕ) : ℕ := 101 + 2 * i
section step
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
def tapeSt (i : ℕ) (wa : Option (Option Bool) × SignType) : St :=
  match wa.1 with
  | none => .asg (vH i) (.add (.v (vH i)) (.c (wa.2 : ℤ)))
  | some s => .seq (.wr (.v (vH i)) (.c (sc s))) (.asg (vH i) (.add (.v (vH i)) (.c (wa.2 : ℤ))))
def inSt : SignType → St
  | .zero => .skip
  | .pos => St.ifLe (.v vIP) (.v vN) (.asg vIP (.add (.v vIP) (.c 1)))
  | .neg => St.ifLe (.c 1) (.v vIP) (.asg vIP (.sub (.v vIP) (.c 1)))
def outSt : Option Bool → St
  | none => .skip
  | some b => .seq (.wr (.add (.v vOB) (.v vOC)) (.c (sc (some b))))
      (.asg vOC (.add (.v vOC) (.c 1)))
def actSt (a : Action k Bool Q) : St :=
  sq ((List.finRange k).map (fun i => tapeSt i.val (a.workTapes i)) ++
    [inSt a.inputTape, outSt a.output, .asg vST (.c (qc e a.state))])
noncomputable def leaf (vals : List ℕ) : St :=
  match qd e (vals.getD 0 0) with
  | none => .skip
  | some q => actSt e (tm.tr q (sd (vals.getD 1 0)) (fun i => sd (vals.getD (i.val + 2) 0)))
def dispList (k m : ℕ) : List (ℕ × ℕ) :=
  (vST, m + 1) :: (vINS, 3) :: (List.finRange k).map (fun i => (vS i.val, 3))
def readSt (k : ℕ) : List St :=
  .asg vINS (.rd (.add (.v vIW) (.v vIP))) ::
    (List.finRange k).map (fun i => .asg (vS i.val) (.rd (.v (vH i.val))))
noncomputable def stepSt : St := sq (readSt k ++ [disp (dispList k m) (leaf e tm)])
theorem dok_stepSt : (stepSt e tm).dok = true := by
  unfold stepSt
  apply dok_sq
  intro s hs
  simp only [List.mem_append, readSt, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hs
  rcases hs with (rfl | ⟨i, _, rfl⟩) | rfl
  · simp [St.dok, Ex.depth]
  · simp [St.dok, Ex.depth]
  · apply dok_disp
    intro vs
    unfold leaf
    split
    · rfl
    · unfold actSt
      apply dok_sq
      intro s hs
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨i, _, rfl⟩ | rfl | rfl | rfl
      · unfold tapeSt; split <;> simp [St.dok, Ex.depth]
      · rename_i q _
        generalize (tm.tr q _ _).inputTape = s
        cases s <;> simp [inSt, St.ifLe, St.dok, Ex.depth]
      · generalize (tm.tr _ _ _).output = o
        cases o <;> simp [outSt, St.dok, Ex.depth]
      · simp [St.dok, Ex.depth]
end step
theorem foldr_map_inv {W : ℕ} {α : Type*} (g : α → St) (Inv : List α → (ℕ → ℤ) → Prop)
    (R : (ℕ → ℤ) → Prop) (hstep : ∀ x l σ, Inv (x :: l) σ → wp W (g x) (Inv l) σ)
    (hend : ∀ σ, Inv [] σ → R σ) :
    ∀ l σ, Inv l σ → (l.map g).foldr (fun s Q => wp W s Q) R σ
  | [], σ, h => hend σ h
  | x :: l, σ, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact wp_mono (g x) (fun σ' h' => foldr_map_inv g Inv R hstep hend l σ' h') σ (hstep x l σ h)
def base (Z M i : ℕ) : ℕ := Z + (2 * i + 1) * M
def cellA (Z M i : ℕ) (p : ℤ) : ℕ := ((base Z M i : ℤ) + p).toNat
section rel
variable {k : ℕ} {w : List Bool}
def Oth (k : ℕ) (w : List Bool) (IW Z M st ip : ℕ) (out : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vST = st ∧ σ vIP = ip ∧ σ vN = w.length ∧ σ vIW = IW ∧ σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧
  σ vOC = out.length ∧ σ IW = 0 ∧ σ (IW + w.length + 1) = 0 ∧
  (∀ j (h : j < w.length), σ (IW + 1 + j) = sc (some w[j])) ∧
  (∀ j (h : j < out.length), σ (Z + 2 * (k * M) + j) = sc (some out[j]))
def TapeOK (Z M i : ℕ) (T : ℤ → Option Bool) (P : ℤ) (σ : ℕ → ℤ) : Prop :=
  σ (vH i) = (base Z M i : ℤ) + P ∧
    ∀ p : ℤ, -(M : ℤ) < p → p < M → σ (cellA Z M i p) = sc (T p)
def Tapes (Z M : ℕ) (T : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) (σ : ℕ → ℤ) : Prop :=
  ∀ i : Fin k, TapeOK Z M i.val (T i) (P i) σ
def Lay (k m n IW Z M W : ℕ) : Prop :=
  102 + 2 * k ≤ IW ∧ Z = IW + n + 2 ∧ 2 ≤ M ∧ Z + 2 * (k * M) + 2 * M + m + 8 < 2 ^ W
theorem oth_upd {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (a : ℕ) (v : ℤ) (h1 : 26 ≤ a) (h2 : a ≠ IW)
    (h3 : ∀ j, j ≤ w.length → a ≠ IW + 1 + j)
    (h4 : ∀ j, j < out.length → a ≠ Z + 2 * (k * M) + j) :
    Oth k w IW Z M st ip out (Function.update σ a v) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth
  simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact e1
  · rw [Function.update_of_ne (by omega)]; exact e2
  · rw [Function.update_of_ne (by omega)]; exact e3
  · rw [Function.update_of_ne (by omega)]; exact e4
  · rw [Function.update_of_ne (by omega)]; exact e5
  · rw [Function.update_of_ne (by omega)]; exact e6
  · rw [Function.update_of_ne (Ne.symm h2)]; exact e7
  · rw [Function.update_of_ne (by have := h3 w.length le_rfl; omega)]; exact e8
  · intro j hj; rw [Function.update_of_ne (Ne.symm (h3 j hj.le))]; exact e9 j hj
  · intro j hj; rw [Function.update_of_ne (Ne.symm (h4 j hj))]; exact e10 j hj
theorem tapeOK_upd {Z M i : ℕ} {T : ℤ → Option Bool} {P : ℤ} {σ : ℕ → ℤ}
    (h : TapeOK Z M i T P σ) (a : ℕ) (v : ℤ) (h1 : a ≠ vH i)
    (h2 : ∀ p : ℤ, -(M : ℤ) < p → p < M → a ≠ cellA Z M i p) :
    TapeOK Z M i T P (Function.update σ a v) := by
  refine ⟨by rw [Function.update_of_ne (Ne.symm h1)]; exact h.1, fun p hp1 hp2 => ?_⟩
  rw [Function.update_of_ne (Ne.symm (h2 p hp1 hp2))]; exact h.2 p hp1 hp2
theorem tapes_upd_small {Z M : ℕ} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    {σ : ℕ → ℤ} (h : Tapes Z M T P σ) (a : ℕ) (v : ℤ) (ha : a < Z)
    (hH : ∀ i : Fin k, a ≠ vH i.val) : Tapes Z M T P (Function.update σ a v) := by
  intro i
  refine tapeOK_upd (h i) a v (hH i) (fun p hp1 hp2 => ?_)
  unfold cellA base; intro he
  have : (2 * i.val + 1) * M ≥ M := Nat.le_mul_of_pos_left M (by omega)
  omega
theorem insym_code {Q : Type} {IW Z M st : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (cfg : Cfg k Bool Q w) (h : Oth k w IW Z M st cfg.inputPos out σ) :
    σ (IW + (cfg.inputPos : ℕ)) = sc cfg.inputSymbol := by
  obtain ⟨_, _, _, _, _, _, e7, e8, e9, _⟩ := h
  have hlt := cfg.inputPos.isLt
  by_cases h0 : (cfg.inputPos : ℕ) = 0
  · rw [h0, Nat.add_zero, e7, inputSymbol_eq_none_of_boundary (Or.inl h0)]; rfl
  by_cases h1 : (cfg.inputPos : ℕ) = w.length + 1
  · rw [h1, ← Nat.add_assoc, e8, inputSymbol_eq_none_of_boundary (Or.inr h1)]; rfl
  have hp : (cfg.inputPos : ℕ) - 1 < w.length := by omega
  rw [inputSymbolInner ((cfg.inputPos : ℕ) - 1) (by omega) hp,
    show IW + (cfg.inputPos : ℕ) = IW + 1 + ((cfg.inputPos : ℕ) - 1) by omega, e9 _ hp]
end rel
section steplemma
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) {w : List Bool}
theorem read_phase {W IW Z M : ℕ} (cfg : Cfg k Bool Q w) (σ : ℕ → ℤ)
    (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (R : (ℕ → ℤ) → Prop)
    (hcont : ∀ σ', Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ' →
      Tapes Z M cfg.workTapes cfg.workTapePos σ' → σ' vINS = sc cfg.inputSymbol →
      (∀ i : Fin k, σ' (vS i.val) = sc (cfg.workTapeSymbols i)) → R σ') :
    (readSt k).foldr (fun s Q => wp W s Q) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hO' := hO
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hO'
  simp only [readSt, List.foldr_cons]
  have hip := cfg.inputPos.isLt
  refine ⟨by simp [vINS], ⟨⟨by simp [Ex.ok, vIW], by simp [Ex.ok, vIP], ?_⟩, ?_⟩, ?_⟩
  · simp only [Ex.eval, e4, e2]; push_cast
    have : ((IW : ℤ) + (cfg.inputPos : ℕ)).natAbs = IW + (cfg.inputPos : ℕ) := by omega
    rw [this]
    have : (2 * k + 2) * M ≥ 0 := Nat.zero_le _
    omega
  · simp only [Ex.eval, e4, e2]; push_cast; omega
  have hval : Ex.eval σ ((Ex.v vIW).add (Ex.v vIP)).rd = sc cfg.inputSymbol := by
    simp only [Ex.eval, e4, e2]
    rw [show ((IW : ℤ) + ((cfg.inputPos : ℕ) : ℤ)).toNat = IW + (cfg.inputPos : ℕ) by omega]
    exact insym_code cfg hO
  rw [hval]
  let Inv : List (Fin k) → (ℕ → ℤ) → Prop := fun l σ' =>
    l.Nodup ∧ Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ' ∧
      Tapes Z M cfg.workTapes cfg.workTapePos σ' ∧ σ' vINS = sc cfg.inputSymbol ∧
      ∀ i : Fin k, i ∉ l → σ' (vS i.val) = sc (cfg.workTapeSymbols i)
  refine foldr_map_inv (W := W) _ Inv R ?_ ?_ (List.finRange k) _ ⟨List.nodup_finRange k, ?_, ?_, ?_, ?_⟩
  · rintro x l σ' ⟨hnd, ho, ht, hins, hs⟩
    obtain ⟨hx1, hx2⟩ := ht x
    have hxB := hB x
    have hbase : (base Z M x.val : ℤ) ≥ Z + M := by
      unfold base; push_cast
      have : ((2 * x.val + 1 : ℕ) : ℤ) * M ≥ M := by
        have : (1 : ℤ) ≤ ((2 * x.val + 1 : ℕ) : ℤ) := by push_cast; omega
        nlinarith
      push_cast at this; linarith
    refine ⟨by simp only [vS]; omega, ⟨by simp only [Ex.ok, vH]; omega, ?_⟩, ?_⟩
    · simp only [Ex.eval, hx1]; omega
    simp only [Ex.eval]
    rw [show (σ' (vH x.val)).toNat = cellA Z M x.val (cfg.workTapePos x) by
      rw [hx1]; rfl, hx2 _ (by omega) (by omega)]
    refine ⟨(List.nodup_cons.mp hnd).2, ?_, ?_, ?_, ?_⟩
    · refine oth_upd ho _ _ (by simp only [vS]; omega) (by simp [vS]; omega) (fun j _ => by simp [vS]; omega)
        (fun j _ => by simp [vS]; omega)
    · exact tapes_upd_small ht _ _ (by simp [vS]; omega) (fun i => by simp [vS, vH]; omega)
    · rw [Function.update_of_ne (by simp [vS, vINS]; omega)]; exact hins
    · intro i hi
      by_cases hix : i = x
      · subst hix; rw [Function.update_self]; rfl
      · rw [Function.update_of_ne (by simp [vS]; intro h; exact hix (Fin.ext (by omega)))]
        exact hs i (by simp [hix, hi])
  · rintro σ' ⟨_, ho, ht, hins, hs⟩
    exact hcont σ' ho ht hins (fun i => hs i (by simp))
  · exact oth_upd hO _ _ (by simp [vINS]) (by simp [vINS]; omega) (fun j _ => by simp [vINS]; omega)
      (fun j _ => by simp [vINS]; omega)
  · exact tapes_upd_small hT _ _ (by simp [vINS]; omega) (fun i => by simp [vINS, vH]; omega)
  · simp
  · intro i hi; exact absurd (List.mem_finRange i) hi
end steplemma
theorem base_eq (Z M i : ℕ) : base Z M i = Z + M + 2 * (i * M) := by unfold base; ring
theorem cellA_val {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) :
    (cellA Z M i p : ℤ) = (base Z M i : ℤ) + p := by
  unfold cellA
  have := base_eq Z M i
  omega
theorem cellA_lo {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) : Z + 2 * (i * M) < cellA Z M i p := by
  have h := cellA_val (Z := Z) (i := i) hp1
  have := base_eq Z M i
  omega
theorem cellA_hi {Z M i : ℕ} {p : ℤ} (hp1 : -(M : ℤ) < p) (hp2 : p < M) :
    cellA Z M i p < Z + 2 * (i * M) + 2 * M := by
  have h := cellA_val (Z := Z) (i := i) hp1
  have := base_eq Z M i
  omega
theorem mul_step {i j M : ℕ} (h : i < j) : i * M + M ≤ j * M := by
  have := Nat.mul_le_mul_right M (show i + 1 ≤ j by omega)
  rw [Nat.add_mul, one_mul] at this; exact this
theorem cellA_hi' {Z M i k : ℕ} {p : ℤ} (hi : i < k) (hp1 : -(M : ℤ) < p) (hp2 : p < M) :
    cellA Z M i p < Z + 2 * (k * M) := by
  have := cellA_hi (Z := Z) (i := i) hp1 hp2
  have := mul_step (M := M) hi
  omega
theorem cellA_ne {Z M i j : ℕ} {p p' : ℤ} (hp1 : -(M : ℤ) < p) (hp2 : p < M) (hq1 : -(M : ℤ) < p')
    (hq2 : p' < M) (h : i ≠ j ∨ p ≠ p') : cellA Z M i p ≠ cellA Z M j p' := by
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · have h1 := cellA_hi (Z := Z) (i := i) hp1 hp2
    have h2 := cellA_lo (Z := Z) (i := j) hq1
    have := mul_step (M := M) hij
    omega
  · have hp : p ≠ p' := by tauto
    have h1 := cellA_val (Z := Z) (i := i) hp1
    have h2 := cellA_val (Z := Z) (i := i) hq1
    intro he; rw [he] at h1; omega
  · have h1 := cellA_hi (Z := Z) (i := j) hq1 hq2
    have h2 := cellA_lo (Z := Z) (i := i) hp1
    have := mul_step (M := M) hij
    omega
theorem base_bounds {Z M i k : ℕ} (hi : i < k) :
    Z + M ≤ base Z M i ∧ base Z M i + M ≤ Z + 2 * (k * M) := by
  have := base_eq Z M i
  have := mul_step (M := M) hi
  omega
theorem signType_bounds (s : SignType) : -1 ≤ (s : ℤ) ∧ (s : ℤ) ≤ 1 := by
  cases s <;> simp
section actphase
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) {w : List Bool}
theorem tape_step {W IW Z M st ip : ℕ} {out : List Bool} (cfg : Cfg k Bool Q w)
    (a : Action k Bool Q) (hL : Lay k m w.length IW Z M W)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : out.length < M) (x : Fin k) (l : List (Fin k)) (σ : ℕ → ℤ)
    (hnd : (x :: l).Nodup) (ho : Oth k w IW Z M st ip out σ)
    (hold : ∀ i, i ∈ x :: l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ)
    (hnew : ∀ i, i ∉ x :: l →
      TapeOK Z M i.val ((a.apply cfg).workTapes i) ((a.apply cfg).workTapePos i) σ) :
    wp W (tapeSt x.val (a.workTapes x)) (fun σ' => l.Nodup ∧ Oth k w IW Z M st ip out σ' ∧
      (∀ i, i ∈ l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ') ∧
      (∀ i, i ∉ l → TapeOK Z M i.val ((a.apply cfg).workTapes i)
        ((a.apply cfg).workTapePos i) σ')) σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  obtain ⟨hx1, hx2⟩ := hold x (by simp)
  have hxl : x ∉ l := (List.nodup_cons.mp hnd).1
  have hl : l.Nodup := (List.nodup_cons.mp hnd).2
  obtain ⟨hb1, hb2⟩ := base_bounds (Z := Z) (M := M) x.isLt
  have hpx := hB x
  set P := cfg.workTapePos x with hP
  set mv : ℤ := ((a.workTapes x).2 : ℤ) with hmv
  have hmv1 : -1 ≤ mv ∧ mv ≤ 1 := signType_bounds _
  have hposN : (a.apply cfg).workTapePos x = P + mv := by simp [Action.apply, hP, hmv]
  have hother : ∀ (a' : ℕ) (v : ℤ), (a' = vH x.val ∨ a' = cellA Z M x.val P) →
      ∀ i : Fin k, i ≠ x → ∀ (T : ℤ → Option Bool) (P' : ℤ),
        TapeOK Z M i.val T P' σ → TapeOK Z M i.val T P' (Function.update σ a' v) := by
    intro a' v ha' i hix T P' h
    refine tapeOK_upd h a' v ?_ ?_
    · rcases ha' with rfl | rfl
      · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
      · have := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
        (try simp only [vH]); omega
    · intro p hp1 hp2
      rcases ha' with rfl | rfl
      · have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
        (try simp only [vH]); omega
      · exact cellA_ne (by omega) (by omega) hp1 hp2 (Or.inl (fun h' => hix (Fin.ext h'.symm)))
  have hoth : ∀ (a' : ℕ) (v : ℤ), (a' = vH x.val ∨ a' = cellA Z M x.val P) →
      Oth k w IW Z M st ip out (Function.update σ a' v) := by
    intro a' v ha'
    have hc1 := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
    have hc2 := cellA_hi' (Z := Z) (M := M) (k := k) x.isLt (p := P) (by omega) (by omega)
    rcases ha' with rfl | rfl
    · exact oth_upd ho _ _ (by (try simp only [vH]); omega) (by (try simp only [vH]); omega)
        (fun j _ => by (try simp only [vH]); omega) (fun j _ => by (try simp only [vH]); omega)
    · exact oth_upd ho _ _ (by omega) (by omega) (fun j _ => by omega) (fun j _ => by omega)
  unfold tapeSt
  split
  · 
    rename_i hwr
    have hT : (a.apply cfg).workTapes x = cfg.workTapes x := by simp [Action.apply, hwr]
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by (try simp only [vH]); omega, ⟨by (try simp only [vH]); omega, by omega, ?_⟩, ?_⟩
    · rw [hx1]; omega
    refine ⟨hl, hoth _ _ (Or.inl rfl), fun i hi => ?_, fun i hi => ?_⟩
    · exact hother _ _ (Or.inl rfl) i (fun h => hxl (h ▸ hi)) _ _ (hold i (by simp [hi]))
    · by_cases hix : i = x
      · subst hix
        refine ⟨by rw [Function.update_self, hx1, hposN]; ring, fun p hp1 hp2 => ?_⟩
        rw [Function.update_of_ne, hT]
        · exact hx2 p hp1 hp2
        · have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega
      · exact hother _ _ (Or.inl rfl) i hix _ _ (hnew i (by simp [hix, hi]))
  · 
    rename_i s hwr
    have hT : (a.apply cfg).workTapes x = Function.update (cfg.workTapes x) P s := by
      simp [Action.apply, hwr, hP]
    simp only [wp, Ex.ok, Ex.eval]
    have hcx : (σ (vH x.val)).toNat = cellA Z M x.val P := by rw [hx1]; rfl
    refine ⟨by (try simp only [vH]); omega, by have := sc_le s; simp; omega,
      by rw [hx1]; omega, ?_⟩
    rw [hcx]
    have hvh : Function.update σ (cellA Z M x.val P) (sc s : ℤ) (vH x.val) = σ (vH x.val) := by
      rw [Function.update_of_ne]
      have := cellA_lo (Z := Z) (M := M) (i := x.val) (p := P) (by omega)
      (try simp only [vH]); omega
    refine ⟨by (try simp only [vH]); omega, ⟨by (try simp only [vH]); omega, by omega, ?_⟩, ?_⟩
    · rw [hvh, hx1]; omega
    rw [hvh]
    set σ1 := Function.update σ (cellA Z M x.val P) (sc s : ℤ) with hσ1
    have hoth1 := hoth _ (sc s : ℤ) (Or.inr rfl)
    have hother1 := hother _ (sc s : ℤ) (Or.inr rfl)
    refine ⟨hl, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine oth_upd hoth1 _ _ (by (try simp only [vH]); omega) (by (try simp only [vH]); omega)
        (fun j _ => by (try simp only [vH]); omega) (fun j _ => by (try simp only [vH]); omega)
    · have hix : i ≠ x := fun h => hxl (h ▸ hi)
      refine tapeOK_upd (hother1 i hix _ _ (hold i (by simp [hi]))) _ _ ?_ ?_
      · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
      · intro p hp1 hp2
        have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
        (try simp only [vH]); omega
    · by_cases hix : i = x
      · subst hix
        refine ⟨by rw [Function.update_self, hx1, hposN]; ring, fun p hp1 hp2 => ?_⟩
        rw [Function.update_of_ne (by
          have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega), hT, hσ1]
        by_cases hpP : p = P
        · subst hpP; simp
        · rw [Function.update_of_ne (cellA_ne hp1 hp2 (by omega) (by omega) (Or.inr hpP)),
            Function.update_of_ne hpP]
          exact hx2 p hp1 hp2
      · refine tapeOK_upd (hother1 i hix _ _ (hnew i (by simp [hix, hi]))) _ _ ?_ ?_
        · simp only [vH]; intro h'; exact hix (Fin.ext (by omega))
        · intro p hp1 hp2
          have := cellA_lo (Z := Z) (M := M) (i := i.val) (p := p) hp1
          (try simp only [vH]); omega
theorem oth_set_st {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (hIW : 102 ≤ IW) (hZ : 102 ≤ Z) (st' : ℕ) :
    Oth k w IW Z M st' ip out (Function.update σ vST st') := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;> first | assumption | exact e9 j hj | exact e10 j hj
theorem oth_set_ip {IW Z M st ip : ℕ} {out : List Bool} {σ : ℕ → ℤ}
    (h : Oth k w IW Z M st ip out σ) (hIW : 102 ≤ IW) (hZ : 102 ≤ Z) (ip' : ℕ) :
    Oth k w IW Z M st ip' out (Function.update σ vIP ip') := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
  unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC] at *
  refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩ <;>
    (try rw [Function.update_of_ne (by omega)]) <;> first | assumption | exact e9 j hj | exact e10 j hj
theorem in_step {W IW Z M st : ℕ} {out : List Bool} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    {σ : ℕ → ℤ} (cfg : Cfg k Bool Q w) (s : SignType) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st cfg.inputPos out σ) (hT : Tapes Z M T P σ) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', Oth k w IW Z M st (moveInputPos cfg.inputPos s) out σ' → Tapes Z M T P σ' → R σ') :
    wp W (inSt s) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have hip := cfg.inputPos.isLt
  have hv := val_moveInputPos_eq cfg.inputPos s
  have e2 := hO.2.1
  have e3 := hO.2.2.1
  have hTup : ∀ v : ℤ, Tapes Z M T P (Function.update σ vIP v) := fun v =>
    tapes_upd_small hT _ _ (by simp only [vIP]; omega) (fun i => by simp only [vIP, vH]; omega)
  cases s with
  | zero =>
    simp only [inSt, wp]
    exact hR σ (by simpa using hO) hT
  | pos =>
    simp only [inSt, St.ifLe, wp, Ex.ok, Ex.eval, e2, e3]
    simp only [SignType.pos_eq_one, SignType.coe_one] at hv
    refine ⟨by simp only [vIP]; omega, by simp only [vN]; omega, fun hle => ?_, fun hle => ?_⟩
    · refine ⟨by simp only [vIP]; omega, ⟨by simp only [vIP]; omega, by simp; omega, by have := hW0; omega⟩, ?_⟩
      have : (moveInputPos cfg.inputPos 1 : ℕ) = (cfg.inputPos : ℕ) + 1 := by omega
      refine hR _ ?_ (by simpa using hTup _)
      rw [show ((cfg.inputPos : ℕ) : ℤ) + 1 = ((moveInputPos cfg.inputPos 1 : ℕ) : ℤ) by omega]
      exact oth_set_ip hO (by omega) (by omega) _
    · have : (moveInputPos cfg.inputPos 1 : ℕ) = (cfg.inputPos : ℕ) := by omega
      refine hR σ ?_ hT
      rw [SignType.pos_eq_one, this]; exact hO
  | neg =>
    simp only [inSt, St.ifLe, wp, Ex.ok, Ex.eval, e2, e3]
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg, SignType.coe_one] at hv
    refine ⟨by simpa using hW0, by simp only [vIP]; omega, fun hle => ?_, fun hle => ?_⟩
    · refine ⟨by simp only [vIP]; omega, ⟨by simp only [vIP]; omega, by simp; omega, by have := hW0; omega⟩, ?_⟩
      have : (moveInputPos cfg.inputPos (-1) : ℕ) = (cfg.inputPos : ℕ) - 1 := by omega
      refine hR _ ?_ (by simpa using hTup _)
      rw [show ((cfg.inputPos : ℕ) : ℤ) - 1 = ((moveInputPos cfg.inputPos (-1) : ℕ) : ℤ) by omega]
      rw [SignType.neg_eq_neg_one]
      exact oth_set_ip hO (by omega) (by omega) _
    · have : (moveInputPos cfg.inputPos (-1) : ℕ) = (cfg.inputPos : ℕ) := by omega
      refine hR σ ?_ hT
      rw [SignType.neg_eq_neg_one, this]; exact hO
theorem out_step {W IW Z M st ip : ℕ} {out : List Bool} {T : Fin k → ℤ → Option Bool}
    {P : Fin k → ℤ} {σ : ℕ → ℤ} (o : Option Bool) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st ip out σ) (hT : Tapes Z M T P σ) (hout : out.length + 1 < M)
    (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', Oth k w IW Z M st ip (out ++ o.toList) σ' → Tapes Z M T P σ' → R σ') :
    wp W (outSt o) R σ := by
  obtain ⟨hIW, hZ, hM, hW⟩ := hL
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  cases o with
  | none => simpa [outSt, wp] using hR σ (by simpa using hO) hT
  | some b =>
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := hO
    simp only [outSt, wp, Ex.ok, Ex.eval, e5, e6]
    have hsc := sc_le (some b)
    refine ⟨⟨by simp only [vOB]; omega, by simp only [vOC]; omega, by push_cast; omega⟩,
      by simp; omega, by push_cast; omega, ?_⟩
    rw [show (((Z + 2 * (k * M) : ℕ) : ℤ) + (out.length : ℤ)).toNat = Z + 2 * (k * M) + out.length
      by omega]
    set A := Z + 2 * (k * M) + out.length with hA
    have hlo : 26 ≤ A := by omega
    simp only [Function.update_of_ne (show vOC ≠ A by simp only [vOC]; omega), e6]
    refine ⟨by simp only [vOC]; omega, ⟨by simp only [vOC]; omega, by simp; omega, by omega⟩, ?_⟩
    apply hR
    · unfold Oth; simp only [vST, vIP, vN, vIW, vOB, vOC, Option.toList_some] at *
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e1
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e2
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e3
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e4
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e5
      · simp
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e7
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e8
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact e9 j hj
      · rw [Function.update_of_ne (by omega)]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjl : j < out.length
        · rw [Function.update_of_ne (by omega), e10 j hjl, List.getElem_append_left hjl]
        · have hj' : j = out.length := by omega
          subst hj'
          rw [← hA, Function.update_self]; simp
    · refine tapes_upd_small ?_ _ _ (by simp only [vOC]; omega) (fun i => by simp only [vOC, vH]; omega)
      intro i
      refine tapeOK_upd (hT i) _ _ (by simp only [vH]; omega) (fun p hp1 hp2 => ?_)
      have := cellA_hi' (Z := Z) (M := M) (k := k) i.isLt hp1 hp2
      omega
theorem act_phase {W IW Z M st : ℕ} (cfg : Cfg k Bool Q w) (a : Action k Bool Q) (σ : ℕ → ℤ)
    (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M st cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : cfg.output.length + 1 < M) :
    wp W (actSt e a) (fun σ' => Oth k w IW Z M (qc e (a.apply cfg).state) (a.apply cfg).inputPos
      (a.apply cfg).output σ' ∧ Tapes Z M (a.apply cfg).workTapes (a.apply cfg).workTapePos σ') σ := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM, hW⟩ := hL'
  unfold actSt
  rw [wp_sq, List.foldr_append]
  refine foldr_map_inv (W := W) (fun i : Fin k => tapeSt i.val (a.workTapes i))
    (fun l σ' => l.Nodup ∧ Oth k w IW Z M st cfg.inputPos cfg.output σ' ∧
      (∀ i, i ∈ l → TapeOK Z M i.val (cfg.workTapes i) (cfg.workTapePos i) σ') ∧
      (∀ i, i ∉ l → TapeOK Z M i.val ((a.apply cfg).workTapes i) ((a.apply cfg).workTapePos i) σ'))
    _ ?_ ?_ (List.finRange k) σ ⟨List.nodup_finRange k, hO, fun i _ => hT i,
      fun i hi => absurd (List.mem_finRange i) hi⟩
  · rintro x l σ' ⟨hnd, ho, hold, hnew⟩
    exact tape_step cfg a hL hB (by omega) x l σ' hnd ho hold hnew
  · rintro σ' ⟨_, ho, _, hnew⟩
    have ht : Tapes Z M (a.apply cfg).workTapes (a.apply cfg).workTapePos σ' :=
      fun i => hnew i (by simp)
    simp only [List.foldr_cons, List.foldr_nil]
    refine in_step cfg a.inputTape hL ho ht _ (fun σ2 ho2 ht2 => ?_)
    refine out_step a.output hL ho2 ht2 hout _ (fun σ3 ho3 ht3 => ?_)
    have hq := qc_le e a.state
    simp only [wp, Ex.ok, Ex.eval]
    refine ⟨by simp only [vST]; omega, by simp; omega, ?_, ?_⟩
    · have := oth_set_st ho3 (by omega) (by omega) (qc e a.state)
      simpa [Action.apply] using this
    · exact tapes_upd_small ht3 _ _ (by simp only [vST]; omega) (fun i => by simp only [vST, vH]; omega)
end actphase
section steplemma2
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) {w : List Bool}
theorem step_wp {W IW Z M : ℕ} (cfg : Cfg k Bool Q w) (q : Q) (hq : cfg.state = some q)
    (σ : ℕ → ℤ) (hL : Lay k m w.length IW Z M W)
    (hO : Oth k w IW Z M (qc e cfg.state) cfg.inputPos cfg.output σ)
    (hT : Tapes Z M cfg.workTapes cfg.workTapePos σ)
    (hB : ∀ i, -(M : ℤ) + 1 < cfg.workTapePos i ∧ cfg.workTapePos i + 1 < M)
    (hout : cfg.output.length + 1 < M) :
    wp W (stepSt e tm) (fun σ' => Oth k w IW Z M (qc e (tm.step cfg).state) (tm.step cfg).inputPos
      (tm.step cfg).output σ' ∧ Tapes Z M (tm.step cfg).workTapes (tm.step cfg).workTapePos σ') σ := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM, hW⟩ := hL'
  rw [MultiTapeTM.step_of_state hq]
  unfold stepSt
  rw [wp_sq, List.foldr_append]
  refine read_phase e cfg σ hL hO hT hB _ (fun σ' ho ht hins hs => ?_)
  simp only [List.foldr_cons, List.foldr_nil]
  have hqm := qc_le e (some q)
  refine wp_disp _ σ' (dispList k m) (leaf e tm)
    (qc e (some q) :: sc cfg.inputSymbol :: (List.finRange k).map (fun i => sc (cfg.workTapeSymbols i)))
    ?_ ?_
  · refine List.Forall₂.cons ⟨by simp [vST], by rw [ho.1, hq], by omega, by omega⟩
      (List.Forall₂.cons ⟨by simp [vINS], hins, by have := sc_le cfg.inputSymbol; omega, by omega⟩ ?_)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro i _
    exact ⟨by simp only [vS]; omega, hs i, by have := sc_le (cfg.workTapeSymbols i); omega, by omega⟩
  · have key : ∀ i : Fin k, ((List.finRange k).map
        (fun i => sc (cfg.workTapeSymbols i))).getD i.val 0 = sc (cfg.workTapeSymbols i) := by
      intro i; simp [List.getD_eq_getElem?_getD]
    unfold leaf
    simp only [List.getD_cons_zero, List.getD_cons_succ, qd_qc, key, sd_sc]
    exact act_phase e cfg _ σ' hL ho ht hB hout
end steplemma2
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing
section tmfacts
variable {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q) (w : List Bool)
theorem halted_of_runsInTime {t : ℕ} (h : tm.RunsInTime w t) :
    (tm.runFrom (tm.initCfg w) t).state = none := by
  have := h (MultiTapeNTM.ComputationPath.ofDeterministic tm w t) le_rfl
  rwa [MultiTapeTM.computationPath_last_eq_runFrom] at this
theorem runFrom_succ' (cfg : Cfg k Bool Q w) (u : ℕ) :
    tm.runFrom cfg (u + 1) = tm.step (tm.runFrom cfg u) :=
  Function.iterate_succ_apply' _ _ _
theorem runFrom_bounds (u : ℕ) :
    (∀ i, -(u : ℤ) ≤ (tm.runFrom (tm.initCfg w) u).workTapePos i ∧
      (tm.runFrom (tm.initCfg w) u).workTapePos i ≤ u) ∧
    (tm.runFrom (tm.initCfg w) u).output.length ≤ u := by
  induction u with
  | zero => simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  | succ u ih =>
    rw [runFrom_succ']
    rcases hq : (tm.runFrom (tm.initCfg w) u).state with _ | q
    · rw [MultiTapeTM.step_of_halt hq]
      refine ⟨fun i => ?_, by have := ih.2; omega⟩
      have := ih.1 i; push_cast; omega
    · rw [MultiTapeTM.step_of_state hq]
      refine ⟨fun i => ?_, ?_⟩
      · have := ih.1 i
        have := signType_bounds ((tm.tr q (tm.runFrom (tm.initCfg w) u).inputSymbol
          (tm.runFrom (tm.initCfg w) u).workTapeSymbols).workTapes i).2
        simp only [Action.apply]; push_cast; omega
      · have := ih.2
        simp only [Action.apply, List.length_append]
        generalize (tm.tr _ _ _).output = o
        cases o <;> simp only [Option.toList_none, Option.toList_some, List.length_nil,
          List.length_singleton] <;> omega
end tmfacts
section mainloop
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q) (w : List Bool)
def LInv (IW Z M u0 : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  j ≤ u0 ∧ Oth k w IW Z M (qc e (tm.runFrom (tm.initCfg w) (u0 - j)).state)
    (tm.runFrom (tm.initCfg w) (u0 - j)).inputPos (tm.runFrom (tm.initCfg w) (u0 - j)).output σ ∧
    Tapes Z M (tm.runFrom (tm.initCfg w) (u0 - j)).workTapes
      (tm.runFrom (tm.initCfg w) (u0 - j)).workTapePos σ
noncomputable def mainLoop : St := .loop (.c 1) (.v vST) (stepSt e tm)
theorem mainLoop_sht {W IW Z M : ℕ} (u0 : ℕ) (hu0 : (tm.runFrom (tm.initCfg w) u0).state = none)
    (hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none)
    (hL : Lay k m w.length IW Z M W) (hM : u0 + 2 ≤ M) :
    SHT W (mainLoop e tm) (LInv e tm w IW Z M u0 u0) (LInv e tm w IW Z M u0 0)
      (1 + 1 + (u0 * ((stepSt e tm).cost + (1 + 1) + 2) + 2)) := by
  have hL' := hL
  obtain ⟨hIW, hZ, hM2, hW⟩ := hL'
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have := SHT.loop (W := W) (a := .c 1) (b := .v vST) (s := stepSt e tm) (LInv e tm w IW Z M u0)
    (Tb := (stepSt e tm).cost) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun j σ _ => ⟨by simp only [Ex.ok]; simpa using hW0, by simp [Ex.ok, vST]⟩)
    (fun σ h => by
      obtain ⟨_, ho, _⟩ := h
      simp only [Ex.eval, ho.1, Nat.sub_zero, hu0, qc]; simp)
    (fun j σ h => by
      obtain ⟨hj, ho, _⟩ := h
      simp only [Ex.eval, ho.1]
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive (u0 - (j + 1)) (by omega))
      rw [hq]; exact_mod_cast qc_some_pos e q)
    (fun j => SHT.of_wp (dok_stepSt e tm) (fun σ h => by
      obtain ⟨hj, ho, ht⟩ := h
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hlive (u0 - (j + 1)) (by omega))
      have hb := runFrom_bounds tm w (u0 - (j + 1))
      have hs := step_wp e tm _ q hq σ hL ho ht
        (fun i => by have := hb.1 i; omega) (by have := hb.2; omega)
      refine wp_mono _ (fun σ' h' => ?_) σ hs
      refine ⟨by omega, ?_⟩
      rw [show u0 - j = u0 - (j + 1) + 1 by omega, runFrom_succ']
      exact h') le_rfl) u0
  unfold mainLoop; simpa only [Ex.size] using this
end mainloop
def vPW : ℕ := 30
def vM : ℕ := 31
def vZ : ℕ := 32
def powSt : St := .asg vPW (.mul (.v vPW) (.add (.v vN) (.c 1)))
def initSt (k c d q0 : ℕ) : St :=
  sq ([.asg vPW (.c 1)] ++ List.replicate d powSt ++
    [.asg vM (.add (.mul (.c (c : ℤ)) (.v vPW)) (.c 2)),
     .asg vZ (.add (.add (.v vIW) (.v vN)) (.c 2)),
     .asg vOB (.add (.v vZ) (.mul (.c ((2 * k : ℕ) : ℤ)) (.v vM))),
     .asg vST (.c (q0 : ℤ)), .asg vIP (.c 1), .asg vOC (.c 0)] ++
    (List.finRange k).map (fun i => .asg (vH i.val) (.add (.v vZ) (.mul (.c ((2 * i.val + 1 : ℕ) : ℤ)) (.v vM)))))
theorem dok_initSt (k c d q0 : ℕ) : (initSt k c d q0).dok = true := by
  unfold initSt
  apply dok_sq
  intro s hs
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.mem_map, List.not_mem_nil,
    or_false] at hs
  rcases hs with ((rfl | ⟨_, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨i, _, rfl⟩ <;>
    simp [St.dok, Ex.depth, powSt]
theorem pow_phase {W n : ℕ} (R : (ℕ → ℤ) → Prop) :
    ∀ (j i : ℕ) (σ : ℕ → ℤ), σ vPW = (((n + 1) ^ i : ℕ) : ℤ) → σ vN = (n : ℤ) → (n + 1) ^ (i + j) < 2 ^ W →
      (∀ σ', σ' vPW = (((n + 1) ^ (i + j) : ℕ) : ℤ) → (∀ a, a ≠ vPW → σ' a = σ a) → R σ') →
      (List.replicate j powSt).foldr (fun s Q => wp W s Q) R σ
  | 0, i, σ, _, _, _, hR => hR σ (by simpa) (fun _ _ => rfl)
  | j + 1, i, σ, h1, h2, hW, hR => by
    have hp : (n + 1) ^ i * (n + 1) ≤ (n + 1) ^ (i + (j + 1)) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hn : n + 1 ≤ (n + 1) ^ (i + (j + 1)) := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [List.replicate_succ, List.foldr_cons, powSt, wp, Ex.ok, Ex.eval, h1, h2]
    refine ⟨by simp [vPW], ⟨by simp [vPW], ⟨by simp [vN], by simp only [Int.natAbs_one]; omega,
      by rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega]; omega⟩,
      by rw [show ((((n + 1) ^ i : ℕ) : ℤ) * ((n : ℤ) + 1)) = (((n + 1) ^ i * (n + 1) : ℕ) : ℤ)
        by push_cast; ring, Int.natAbs_natCast]; omega⟩, ?_⟩
    refine pow_phase R j (i + 1) _ (by
        rw [Function.update_self]; push_cast; ring)
      (by rw [Function.update_of_ne (by simp [vN, vPW])]; exact h2)
      (by rwa [show i + 1 + j = i + (j + 1) by omega]) (fun σ' h1' h2' => hR σ'
        (by rw [h1', show i + 1 + j = i + (j + 1) by omega])
        (fun a ha => by rw [h2' a ha, Function.update_of_ne ha]))
def InitPost (k c d q0 : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  let n := (σ0 vN).toNat
  let M := c * (n + 1) ^ d + 2
  let Z := (σ0 vIW).toNat + n + 2
  σ vM = M ∧ σ vZ = Z ∧ σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧ σ vST = q0 ∧ σ vIP = 1 ∧ σ vOC = 0 ∧
    (∀ i : Fin k, σ (vH i.val) = base Z M i.val) ∧ σ vN = σ0 vN ∧ σ vIW = σ0 vIW ∧
    ∀ a, 102 + 2 * k ≤ a → σ a = σ0 a
theorem initSt_sht {W : ℕ} (k c d q0 n IW : ℕ) (R : (ℕ → ℤ) → Prop) (hq : q0 < 2 ^ W)
    (hW : IW + n + 2 + (2 * k + 2) * (c * (n + 1) ^ d + 2) + (n + 1) ^ d + c + 8 < 2 ^ W) :
    SHT W (initSt k c d q0) (fun σ => σ vN = (n : ℤ) ∧ σ vIW = (IW : ℤ) ∧ R σ)
      (fun σ => ∃ σ0, σ0 vN = (n : ℤ) ∧ σ0 vIW = (IW : ℤ) ∧ R σ0 ∧ InitPost k c d q0 σ0 σ)
      (initSt k c d q0).cost := by
  apply SHT.of_wp (dok_initSt k c d q0) _ le_rfl
  rintro σ0 ⟨hn, hiw, hR⟩
  set P := (n + 1) ^ d with hP
  set M := c * P + 2 with hMdef
  set Z := IW + n + 2 with hZdef
  have hc : c ≤ c * P := Nat.le_mul_of_pos_right c (Nat.pow_pos (by omega))
  have hk2 : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  unfold initSt
  simp only [wp_sq, List.foldr_append, List.foldr_cons, List.foldr_nil]
  refine ⟨by simp [vPW], by simp [Ex.ok]; omega, ?_⟩
  refine pow_phase _ d 0 _ (by simp [Ex.eval]) (by rw [Function.update_of_ne (by simp [vN, vPW])]; exact hn)
    (by simp only [Nat.zero_add]; omega) (fun σ1 h1 h2 => ?_)
  simp only [Nat.zero_add] at h1
  replace h1 : σ1 vPW = (P : ℤ) := h1
  have h1N : σ1 vN = n := by rw [h2 _ (by simp [vN, vPW]), Function.update_of_ne (by simp [vN, vPW])]; exact hn
  have h1W : σ1 vIW = IW := by rw [h2 _ (by simp [vIW, vPW]), Function.update_of_ne (by simp [vIW, vPW])]; exact hiw
  have h1F : ∀ a, 102 + 2 * k ≤ a → σ1 a = σ0 a := fun a ha => by
    rw [h2 _ (by simp [vPW]; omega), Function.update_of_ne (by simp [vPW]; omega)]
  have hMz : (c : ℤ) * (P : ℤ) + 2 = (M : ℤ) := by simp [hMdef]
  have hZz : (IW : ℤ) + (n : ℤ) + 2 = (Z : ℤ) := by simp [hZdef]
  have hkMz : (((2 * k : ℕ) : ℤ)) * (M : ℤ) = ((2 * (k * M) : ℕ) : ℤ) := by push_cast; ring
  have hcP : (c : ℤ) * (P : ℤ) = ((c * P : ℕ) : ℤ) := by push_cast; ring
  simp only [wp, Ex.ok, Ex.eval, Function.update_self,
    Function.update_of_ne (show vPW ≠ vM by simp [vPW, vM]),
    Function.update_of_ne (show vIW ≠ vM by simp [vIW, vM]),
    Function.update_of_ne (show vN ≠ vM by simp [vN, vM]),
    Function.update_of_ne (show vIW ≠ vZ by simp [vIW, vZ]),
    Function.update_of_ne (show vN ≠ vZ by simp [vN, vZ]),
    Function.update_of_ne (show vM ≠ vZ by simp [vZ, vM]),
    Function.update_of_ne (show vZ ≠ vOB by simp [vZ, vOB]),
    Function.update_of_ne (show vM ≠ vOB by simp [vOB, vM]), h1, h1N, h1W, hMz, hZz, hkMz]
  have hkM : k ≤ k * M := Nat.le_mul_of_pos_right k (by omega)
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (simp only [hcP, Int.natAbs_natCast]; omega)
    | (simp only [vM, vPW, vZ, vIW, vN, vOB, vST, vIP, vOC]; omega)
    | (simp only [Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  set σ2 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update σ1 vM (M : ℤ)) vZ (Z : ℤ)) vOB ((Z : ℤ) + ((2 * (k * M) : ℕ) : ℤ))) vST (q0 : ℤ))
    vIP 1) vOC 0 with hσ2
  have hsmall : ∀ a, 102 + 2 * k ≤ a → σ2 a = σ0 a := by
    intro a ha; rw [hσ2]
    simp only [Function.update_of_ne (show a ≠ vOC by simp [vOC]; omega),
      Function.update_of_ne (show a ≠ vIP by simp [vIP]; omega),
      Function.update_of_ne (show a ≠ vST by simp [vST]; omega),
      Function.update_of_ne (show a ≠ vOB by simp [vOB]; omega),
      Function.update_of_ne (show a ≠ vZ by simp [vZ]; omega),
      Function.update_of_ne (show a ≠ vM by simp [vM]; omega)]
    exact h1F a ha
  let Facts : (ℕ → ℤ) → Prop := fun σ => σ vM = M ∧ σ vZ = Z ∧
    σ vOB = ((Z + 2 * (k * M) : ℕ) : ℤ) ∧ σ vST = q0 ∧ σ vIP = 1 ∧ σ vOC = 0 ∧ σ vN = n ∧
    σ vIW = IW ∧ ∀ a, 102 + 2 * k ≤ a → σ a = σ0 a
  have hF2 : Facts σ2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsmall⟩ <;> rw [hσ2] <;>
      simp [Function.update_apply, vM, vZ, vOB, vST, vIP, vOC, vN, vIW] <;>
      first | exact h1N | exact h1W
  have hupd : ∀ (i : Fin k) (σ : ℕ → ℤ) (v : ℤ), Facts σ → Facts (Function.update σ (vH i.val) v) := by
    intro i σ v ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    all_goals first
      | (rw [Function.update_of_ne (by simp only [vH, vM, vZ, vOB, vST, vIP, vOC, vN, vIW]; omega)]; assumption)
      | (rw [Function.update_of_ne (by simp only [vH]; omega)]; exact f9 a ha)
  refine foldr_map_inv (W := W) _ (fun l σ => l.Nodup ∧ Facts σ ∧
      ∀ i : Fin k, i ∉ l → σ (vH i.val) = base Z M i.val) _ ?_ ?_ (List.finRange k) σ2
    ⟨List.nodup_finRange k, hF2, fun i hi => absurd (List.mem_finRange i) hi⟩
  · rintro x l σ ⟨hnd, hF, hH⟩
    obtain ⟨f1, f2, _⟩ := hF
    have hb := base_bounds (Z := Z) (M := M) x.isLt
    have hbe := base_eq Z M x.val
    have hxM : (((2 * x.val + 1 : ℕ) : ℤ)) * (M : ℤ) = (((2 * x.val + 1) * M : ℕ) : ℤ) := by
      push_cast; ring
    have hxM2 : (2 * x.val + 1) * M = M + 2 * (x.val * M) := by ring
    have hxk : 2 * x.val + 1 ≤ (2 * x.val + 1) * M := Nat.le_mul_of_pos_right _ (by omega)
    simp only [wp, Ex.ok, Ex.eval, f1, f2, hxM]
    refine ⟨by simp only [vH]; omega, ⟨by simp [vZ], ⟨by simp; omega, by simp [vM],
      by rw [Int.natAbs_natCast]; omega⟩, by rw [← Nat.cast_add, Int.natAbs_natCast]; omega⟩,
      (List.nodup_cons.mp hnd).2,
      hupd x σ _ ⟨f1, f2, by tauto⟩, fun i hi => ?_⟩
    by_cases hix : i = x
    · subst hix; rw [Function.update_self]; unfold base; push_cast; ring
    · rw [Function.update_of_ne (by simp only [vH]; intro h; exact hix (Fin.ext (by omega)))]
      exact hH i (by simp [hix, hi])
  · rintro σ ⟨_, ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩, hH⟩
    refine ⟨σ0, hn, hiw, hR, ?_⟩
    have hn' : (σ0 vN).toNat = n := by rw [hn]; simp
    have hiw' : (σ0 vIW).toNat = IW := by rw [hiw]; simp
    simp only [InitPost, hn', hiw']
    exact ⟨f1, f2, f3, f4, f5, f6, fun i => hH i (by simp), by rw [f7, hn], by rw [f8, hiw], f9⟩
end TM2RAM
end
section
namespace TM2RAM
def PB (f : ℕ → ℕ) : Prop := ∃ A D : ℕ, ∀ B, f B ≤ A * (B + 1) ^ D
namespace PB
theorem const (a : ℕ) : PB (fun _ => a) := ⟨a, 0, fun B => by simp⟩
theorem id : PB (fun B => B) := ⟨1, 1, fun B => by simp⟩
theorem mono {f g : ℕ → ℕ} (hg : PB g) (h : ∀ B, f B ≤ g B) : PB f := by
  obtain ⟨A, D, hA⟩ := hg; exact ⟨A, D, fun B => (h B).trans (hA B)⟩
theorem add {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun B => f B + g B) := by
  obtain ⟨A, D, hA⟩ := hf; obtain ⟨A', D', hA'⟩ := hg
  refine ⟨A + A', D + D', fun B => ?_⟩
  have h1 : (B + 1) ^ D ≤ (B + 1) ^ (D + D') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (B + 1) ^ D' ≤ (B + 1) ^ (D + D') := Nat.pow_le_pow_right (by omega) (by omega)
  have := hA B; have := hA' B
  calc f B + g B ≤ A * (B + 1) ^ D + A' * (B + 1) ^ D' := by omega
    _ ≤ A * (B + 1) ^ (D + D') + A' * (B + 1) ^ (D + D') := by gcongr
    _ = (A + A') * (B + 1) ^ (D + D') := by ring
theorem mul {f g : ℕ → ℕ} (hf : PB f) (hg : PB g) : PB (fun B => f B * g B) := by
  obtain ⟨A, D, hA⟩ := hf; obtain ⟨A', D', hA'⟩ := hg
  refine ⟨A * A', D + D', fun B => ?_⟩
  calc f B * g B ≤ (A * (B + 1) ^ D) * (A' * (B + 1) ^ D') := Nat.mul_le_mul (hA B) (hA' B)
    _ = A * A' * (B + 1) ^ (D + D') := by ring
theorem pow {f : ℕ → ℕ} (hf : PB f) (j : ℕ) : PB (fun B => f B ^ j) := by
  induction j with
  | zero => simpa using const 1
  | succ j ih => simpa [pow_succ] using mul ih hf
theorem sub {f : ℕ → ℕ} (hf : PB f) (a : ℕ) : PB (fun B => f B - a) := mono hf (fun B => by omega)
theorem poly {f : ℕ → ℕ} (hf : PB f) :
    ∃ A D : ℕ, ∀ B extra, f B ≤ (Polynomial.C A * (Polynomial.X + 1) ^ D).eval (B + extra) := by
  obtain ⟨A, D, hA⟩ := hf
  refine ⟨A, D, fun B extra => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact (hA B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
end PB
theorem pow_add_lt {a b x y : ℕ} (ha : a < 2 ^ x) (hb : b < 2 ^ y) : a + b < 2 ^ (x + y + 1) := by
  have h1 : 2 ^ x ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ y ≤ 2 ^ (x + y) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega
end TM2RAM
end
section
open Classical
namespace CoordBoundaries.Throughput.WrapImpl
open CongruencyTU
theorem flatMap3_getElem? {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 3) :
    ∀ (l : List α) (i t : ℕ), t < 3 → (hi : i < l.length) →
      (l.flatMap f)[3 * i + t]? = (f l[i])[t]?
  | [], i, t, _, hi => by simp at hi
  | a :: l, 0, t, ht, _ => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; omega)]
    simp
  | a :: l, i + 1, t, ht, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; omega), hf,
      show 3 * (i + 1) + t - 3 = 3 * i + t by omega]
    simpa using flatMap3_getElem? f hf l i t ht (by simpa using hi)
theorem enc_length (I : Instance) : (enc I).length = 2 + 3 * I.n := by
  simp [enc, List.length_flatMap]
  ring
theorem enc_getD_one (I : Instance) : (enc I).getD 1 0 = (I.n : ℤ) := by
  simp [enc]
theorem enc_getD_d (I : Instance) (j : Fin I.n) : (enc I).getD (3 * j + 4) 0 = (I.d j : ℤ) := by
  rw [List.getD_eq_getElem?_getD]
  unfold enc
  rw [List.getElem?_append_right (by simp), show 3 * (j : ℕ) + 4 - [(I.m : ℤ), (I.n : ℤ)].length =
    3 * j + 2 by simp,
    flatMap3_getElem? (fun j : Fin I.n => [(I.p j : ℤ), (I.r j : ℤ), (I.d j : ℤ)]) (fun _ => rfl) _ j 2
      (by norm_num) (by simp)]
  simp
theorem n_mem_enc (I : Instance) : (I.n : ℤ) ∈ enc I := by simp [enc]
theorem d_mem_enc (I : Instance) (j : Fin I.n) : (I.d j : ℤ) ∈ enc I := by
  simp only [enc, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨j, List.mem_finRange j, by simp⟩
theorem T_eq_d (I : Instance) (h : 0 < I.n) : ∃ j : Fin I.n, I.T = I.d j := by
  have hne : (Finset.univ : Finset (Fin I.n)).Nonempty := ⟨⟨0, h⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne I.d
  exact ⟨j, hj⟩
theorem T_pos (I : Instance) (hI : I.Valid) (h : 0 < I.n) : 1 ≤ I.T := by
  have := hI ⟨0, h⟩
  have : I.d ⟨0, h⟩ ≤ I.T := Finset.le_sup (f := I.d) (Finset.mem_univ _)
  omega
noncomputable def tpre (I : Instance) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin I.n => (i : ℕ) < j)).sup I.d
theorem tpre_zero (I : Instance) : tpre I 0 = 0 := by
  simp [tpre]
theorem tpre_succ (I : Instance) (j : ℕ) (hj : j < I.n) :
    tpre I (j + 1) = max (tpre I j) (I.d ⟨j, hj⟩) := by
  unfold tpre
  have : (Finset.univ.filter (fun i : Fin I.n => (i : ℕ) < j + 1)) =
      insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin I.n => (i : ℕ) < j)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | h)
      · simp
      · omega
  rw [this, Finset.sup_insert]; exact max_comm _ _
theorem tpre_n (I : Instance) : tpre I I.n = I.T := by
  unfold tpre Instance.T
  congr 1; ext i; simp
end CoordBoundaries.Throughput.WrapImpl
end
section
open Classical Turing Turing.MultiTapeTM CongruencyTU
namespace CoordBoundaries.Throughput.Wrap
def vOf (mode : Bool) (I : Instance) : ℕ := if mode then I.n * I.T else I.n
def padIn (mode : Bool) (k c : ℕ) (I : Instance) : List ℤ :=
  if I.n ≤ 1 then enc I else enc I ++ [(k : ℤ)] ++ List.replicate (vOf mode I ^ c) 0
def maxAbs (y : List ℤ) : ℕ := (y.map Int.natAbs).foldr max 0
end CoordBoundaries.Throughput.Wrap
end
section
open Classical
namespace CoordBoundaries.Throughput.WrapImpl
open CongruencyTU
theorem avg_prefix (R B : ℕ) (h : R ≤ B) (F : List Bool → ℝ) :
    (∑ cs : Fin B → Bool, F (List.ofFn (fun i : Fin R => extendCoins cs i))) / 2 ^ B =
      (∑ d : Fin R → Bool, F (List.ofFn d)) / 2 ^ R := by
  obtain ⟨t, rfl⟩ : ∃ t, B = R + t := ⟨B - R, by omega⟩
  rw [← (Fin.appendEquiv R t).sum_comp]
  have key : ∀ p : (Fin R → Bool) × (Fin t → Bool),
      F (List.ofFn (fun i : Fin R => extendCoins ((Fin.appendEquiv R t) p) i)) = F (List.ofFn p.1) := by
    rintro ⟨a, b⟩
    congr 2
    funext i
    simp only [extendCoins, Fin.appendEquiv_apply, dif_pos (show (i : ℕ) < R + t by omega)]
    exact Fin.append_left a b i
  simp only [key]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, pow_add]
  push_cast
  field_simp
end CoordBoundaries.Throughput.WrapImpl
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
abbrev LInst := ℕ × List (ℕ × ℕ × ℕ)
abbrev encL : LInst ↪ List Bool := encPair encNat (encList (encPair encNat (encPair encNat encNat)))
def ofInst (I : Instance) : LInst := (I.m, List.ofFn fun j => (I.p j, I.r j, I.d j))
abbrev LSched := List (ℕ × ℕ × ℕ)
abbrev encS : LSched ↪ List Bool := encList (encPair encNat (encPair encNat encNat))
def toOut (s : LSched) : List ℤ := s.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]
def job (L : LInst) (j : ℕ) : ℕ × ℕ × ℕ := L.2.getD j (0, 0, 0)
def feasB (L : LInst) (s : LSched) : Bool :=
  decide (s.map (·.1)).Nodup &&
  s.all (fun t => decide (t.1 < L.2.length) && decide (t.2.1 < L.1) &&
      decide ((job L t.1).2.1 ≤ t.2.2) && decide (t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2)) &&
  s.all (fun t => s.all (fun u => decide (t.1 = u.1) || decide (t.2.1 ≠ u.2.1) ||
      decide (t.2.2 + (job L t.1).1 ≤ u.2.2) || decide (u.2.2 + (job L u.1).1 ≤ t.2.2)))
def clean (L : LInst) (s : LSched) : LSched := if feasB L s then s else []
def better (L : LInst) (s t : LSched) : LSched :=
  if (clean L s).length < (clean L t).length then clean L t else clean L s
end CoordBoundaries.Throughput.Alg
end
section
open Classical Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.LPS
def dot (a x : List ℚ) : ℚ := (List.zipWith (· * ·) a x).sum
def Feas (A : List (List ℤ)) (b : List ℤ) (nv : ℕ) (x : List ℚ) : Prop :=
  x.length = nv ∧ (∀ v ∈ x, 0 ≤ v) ∧
    ∀ i (hi : i < A.length), dot ((A[i]).map (fun z : ℤ => (z : ℚ))) x ≤ ((b.getD i 0 : ℤ) : ℚ)
def toQ (sol : List (ℕ × ℕ)) : List ℚ := sol.map fun e => (e.1 : ℚ) / e.2
def SolverSpec (f : List (List ℤ) × List ℤ × List ℤ → Option (List (ℕ × ℕ))) : Prop :=
  ∀ (A : List (List ℤ)) (b c : List ℤ), (∀ row ∈ A, row.length = c.length) → b.length = A.length →
    (∃ x, Feas A b c.length x) →
    (∃ M : ℚ, ∀ x, Feas A b c.length x → dot (c.map (fun z : ℤ => (z : ℚ))) x ≤ M) →
    ∃ sol, f (A, b, c) = some sol ∧ (∀ e ∈ sol, 0 < e.2) ∧ Feas A b c.length (toQ sol) ∧
      ∀ x, Feas A b c.length x →
        dot (c.map (fun z : ℤ => (z : ℚ))) x ≤ dot (c.map (fun z : ℤ => (z : ℚ))) (toQ sol)
end CoordBoundaries.Throughput.LPS
end
section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Alg
def parseIn (y : List ℤ) : LInst × Option (ℕ × ℕ) :=
  let n := min (y.getD 1 0).toNat y.length
  (((y.getD 0 0).toNat, (List.range n).map fun j =>
      ((y.getD (2 + 3 * j) 0).toNat, (y.getD (3 + 3 * j) 0).toNat, (y.getD (4 + 3 * j) 0).toNat)),
    if y.length ≤ 2 + 3 * n then none else some ((y.getD (2 + 3 * n) 0).toNat, y.length - (3 + 3 * n)))
end CoordBoundaries.Throughput.Alg
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace Struct
abbrev LineSched (I : Instance) := Fin I.n → Option ℕ
def LineFeasible (I : Instance) (σ : LineSched I) : Prop :=
  (∀ j s, σ j = some s → ∃ i < I.m, i * I.T + I.r j ≤ s ∧ s + I.p j ≤ i * I.T + I.d j) ∧
  (∀ j k s s', j ≠ k → σ j = some s → σ k = some s' → s + I.p j ≤ s' ∨ s' + I.p k ≤ s)
noncomputable def lineJobs {I : Instance} (σ : LineSched I) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => (σ j).isSome
def InBlock (I : Instance) (j : Fin I.n) (s a b : ℕ) : Prop := a ≤ s ∧ s + I.p j ≤ b
def ValidPts (L : ℕ) (pts : List ℕ) : Prop :=
  pts.Pairwise (· < ·) ∧ pts.head? = some 0 ∧ pts.getLast? = some L
def numBlocks (pts : List ℕ) : ℕ := pts.length - 1
noncomputable def jobsIn {I : Instance} (σ : LineSched I) (a b : ℕ) : Finset (Fin I.n) :=
  Finset.univ.filter fun j => ∃ s, σ j = some s ∧ InBlock I j s a b
def CorSpec (corPts : ℕ → Instance → List ℕ) (K0 : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 12 ≤ k → ∀ I : Instance, I.Valid → k ^ 3 ≤ OPT I →
    ValidPts (I.m * I.T) (corPts k I) ∧
    ∃ σ : LineSched I, LineFeasible I σ ∧
      (1 - 6 / (k : ℝ)) * (OPT I : ℝ) ≤ ((lineJobs σ).card : ℝ) ∧
      (∀ j s, σ j = some s → ∃ a : ℕ, a + 1 < (corPts k I).length ∧
          InBlock I j s ((corPts k I).getD a 0) ((corPts k I).getD (a + 1) 0)) ∧
      (∀ a : ℕ, a + 1 < (corPts k I).length →
          (jobsIn σ ((corPts k I).getD a 0) ((corPts k I).getD (a + 1) 0)).card ≤ K0 k) ∧
      k * numBlocks (corPts k I) ≤ 4 * (lineJobs σ).card
end Struct
end CoordBoundaries.Throughput
end


