-- Prove2me | solution 1 for RecGaussColoring.Main.T15.alg_ram
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:00:14.138019+00:00
-- url     : https://prove2.me/submissions/dcc46c54-dde0-4096-aab5-32f31e2d1267

import Mathlib
import Definitions.hex_58.hex_f6.Def_KCF_RAM_Lib
import Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a2.hex_96.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_IntBinary
import Definitions.hex_02.hex_8c.Def_KCF_RAM_Emit
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_b3.hex_f0.Def_RecGaussColoring_T15R_SPTBase
import Definitions.hex_03.hex_a6.Def_RecGaussColoring_T15R_SamplerBase
import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_93.hex_b0.Def_KCF_Sim_A
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
set_option autoImplicit false
section T15RAp1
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


end T15RAp1

section T15RAp2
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


end T15RAp2

section T15RAp3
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


end T15RAp3

section T15RAp4
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def bval : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bval l
theorem bval_append_single : ∀ (l : List Bool) (b : Bool),
    bval (l ++ [b]) = bval l + (if b then 2 ^ l.length else 0)
  | [], b => by cases b <;> simp [bval]
  | c :: l, b => by
    simp only [List.cons_append, bval, bval_append_single l b, List.length_cons, pow_succ]
    cases b <;> simp <;> ring
theorem bval_lt : ∀ l : List Bool, bval l < 2 ^ l.length
  | [] => by simp [bval]
  | b :: l => by
    have := bval_lt l
    simp only [bval, List.length_cons, pow_succ]
    split <;> omega
theorem bits_pos (n : ℕ) (h : 0 < n) : n.bits = decide (n % 2 = 1) :: (n / 2).bits := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.bit0_bits m (by omega)]; congr 1
    · simp
    · congr 1; omega
  · rw [Nat.bit1_bits]; congr 1
    · simp [Nat.add_mod]
    · congr 1; omega
theorem bval_bits (n : ℕ) : bval n.bits = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bval]
    · rw [bits_pos n hn, bval, ih (n / 2) (by omega)]
      by_cases h : n % 2 = 1 <;> simp [h] <;> omega
def WordAt (σ : ℕ → ℤ) (A : ℕ) (u : List Bool) : Prop :=
  ∀ j (h : j < u.length), σ (A + j) = sc (some u[j])
theorem wordAt_append {σ : ℕ → ℤ} {A : ℕ} {u v : List Bool} :
    WordAt σ A (u ++ v) ↔ WordAt σ A u ∧ WordAt σ (A + u.length) v := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega); rwa [List.getElem_append_left hj] at this
    · have := h (u.length + j) (by simp; omega)
      rw [← Nat.add_assoc] at this
      rw [this]; congr 2; simp [List.getElem_append_right]
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj' : j < u.length
    · rw [List.getElem_append_left hj']; exact h1 j hj'
    · have := h2 (j - u.length) (by simp at hj; omega)
      rw [show A + u.length + (j - u.length) = A + j by omega] at this
      rw [this]; congr 2; rw [List.getElem_append_right (by omega)]
theorem wordAt_cons {σ : ℕ → ℤ} {A : ℕ} {b : Bool} {u : List Bool} :
    WordAt σ A (b :: u) ↔ σ A = sc (some b) ∧ WordAt σ (A + 1) u := by
  rw [show b :: u = [b] ++ u from rfl, wordAt_append]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j hj => by simp at hj; subst hj; simpa using h1, by simpa using h2⟩
theorem wordAt_upd {σ : ℕ → ℤ} {A : ℕ} {u : List Bool} (h : WordAt σ A u) (a : ℕ) (v : ℤ)
    (ha : a < A ∨ A + u.length ≤ a) : WordAt (Function.update σ a v) A u := by
  intro j hj
  rw [Function.update_of_ne (by omega)]; exact h j hj
theorem length_frame (u : List Bool) : (frame u).length = 2 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [frame_cons]; simp [ih]; ring
theorem length_encList_cons (z : ℤ) (l : List ℤ) :
    (encList encIntBin (z :: l)).length = (encList encIntBin l).length + 2 * z.natAbs.size + 3 := by
  rw [encList_cons, List.length_append, length_frame, length_encIntBin]; ring
theorem length_le_encList (l : List ℤ) : l.length ≤ (encList encIntBin l).length := by
  induction l with
  | nil => simp
  | cons z l ih => rw [length_encList_cons]; simp; omega
def vRP : ℕ := 33
def vEND : ℕ := 34
def vCNT : ℕ := 35
def vSG : ℕ := 36
def vV : ℕ := 37
def vP2 : ℕ := 38
def vB : ℕ := 19
def bitSt : St := sq [.asg vV (.add (.v vV) (.mul (.sub (.rd (.add (.v vRP) (.c 1))) (.c 1)) (.v vP2))),
  .asg vP2 (.add (.v vP2) (.v vP2)), .asg vRP (.add (.v vRP) (.c 2))]
def innerLoop : St := .loop (.c 2) (.rd (.v vRP)) bitSt
def framePre : St := sq [.asg vSG (.rd (.add (.v vRP) (.c 1))), .asg vRP (.add (.v vRP) (.c 2)),
  .asg vV (.c 0), .asg vP2 (.c 1)]
def framePost : St := sq [.asg vRP (.add (.v vRP) (.c 1)),
  St.ifLe (.c 2) (.v vSG) (.asg vV (.sub (.c 0) (.v vV))), .asg vCNT (.add (.v vCNT) (.c 1)),
  .wr (.add (.v vB) (.v vCNT)) (.v vV)]
def frameSt : St := .seq framePre (.seq innerLoop framePost)
def decInit : St := sq [.asg vRP (.v vOB), .asg vEND (.add (.v vOB) (.v vOC)),
  .asg vB (.add (.v vEND) (.c 1)), .asg vCNT (.c 0)]
def decSt : St := .seq decInit (.seq (.loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt)
  (.wr (.v vB) (.v vCNT)))
def Buf (σ : ℕ → ℤ) (DB : ℕ) (pre : List ℤ) : Prop :=
  ∀ i (h : i < pre.length), σ (DB + 1 + i) = pre[i]
def IInv (E : ℕ) (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  ∃ done rem : List Bool, ∃ rp : ℕ, bz = done ++ rem ∧ rem.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (frame rem ++ encList encIntBin rest).length = E ∧
    WordAt σ rp (frame rem ++ encList encIntBin rest) ∧ σ vV = bval done ∧
    σ vP2 = ((2 ^ done.length : ℕ) : ℤ) ∧ σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧
    Buf σ (E + 1) pre ∧ σ vSG = sg ∧ bz.length ≤ E
theorem bitSt_wp {W E : ℕ} (pre : List ℤ) (sg : ℕ) (bz : List Bool) (rest : List ℤ) (j : ℕ)
    (σ : ℕ → ℤ) (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (h : IInv E pre sg bz rest (j + 1) σ) :
    wp W bitSt (IInv E pre sg bz rest j) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE⟩ := h
  obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
    cases rem with
    | nil => simp at hlen
    | cons b rem' => exact ⟨b, rem', rfl⟩
  rw [frame_cons, List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨hw1, hw2, hw3⟩ := hw
  simp only [frame_cons, List.cons_append, List.length_cons, List.length_append] at hE
  have hdl : done.length + 1 ≤ E := by
    have := length_frame rem'
    have : bz.length = done.length + (rem'.length + 1) := by rw [hbz]; simp
    omega
  have hpow : 2 ^ done.length ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  have hbv := bval_lt done
  have hscb := sc_le (some b)
  have hsc1 : 1 ≤ sc (some b) := by cases b <;> simp [sc]
  have hcell : σ (rp + 1) = sc (some b) := hw2
  have hval : ((bval done : ℕ) : ℤ) + ((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ) =
      ((bval (done ++ [b]) : ℕ) : ℤ) := by
    rw [bval_append_single]; cases b <;> simp [sc]
  have hb2 : bval (done ++ [b]) < 2 ^ (done.length + 1) := by
    have := bval_lt (done ++ [b]); simpa using this
  have hpow2 : 2 ^ (done.length + 1) ≤ 2 * 2 ^ E := by
    rw [pow_succ]; omega
  have hmul : (((sc (some b) : ℤ) - 1) * ((2 ^ done.length : ℕ) : ℤ)).natAbs ≤ 2 ^ done.length := by
    cases b <;> simp [sc]
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hv hp2 hend hb hcnt hsg
  simp only [bitSt, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, Function.update_apply, hrp, hv, hp2,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hcell, hval]
  simp only [Nat.reduceEqDiff, ite_false]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (rw [← Nat.cast_add, Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  have VS : ∀ x, x = vRP ∨ x = vV ∨ x = vP2 ∨ x = vEND ∨ x = vB ∨ x = vCNT ∨ x = vSG → True :=
    fun _ _ => trivial
  clear VS
  refine ⟨done ++ [b], rem', rp + 2, by simp [hbz], by simpa using hlen, by simp [vRP], by omega, ?_, ?_,
    by simp [vV], ?_, by simp [Function.update_apply, vEND, hend], by simp [Function.update_apply, vB, hb],
    by simp [Function.update_apply, vCNT, hcnt], ?_, by simp [Function.update_apply, vSG, hsg], hbzE⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · simp [vP2]; push_cast; ring
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hbuf i hi
def OInv (E : ℕ) (L : List ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ pre rest : List ℤ, ∃ rp : ℕ, L = pre ++ rest ∧ rest.length = j ∧ σ vRP = rp ∧ 40 ≤ rp ∧
    rp + (encList encIntBin rest).length = E ∧ WordAt σ rp (encList encIntBin rest) ∧
    σ vEND = E ∧ σ vB = E + 1 ∧ σ vCNT = pre.length ∧ Buf σ (E + 1) pre
def OSpec (E : ℕ) (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ) : Prop :=
  L = pre ++ z :: rest ∧ σ vRP = rp ∧ 40 ≤ rp ∧ rp + (encList encIntBin (z :: rest)).length = E ∧
    WordAt σ rp (encList encIntBin (z :: rest)) ∧ σ vEND = E ∧ σ vB = E + 1 ∧
    σ vCNT = pre.length ∧ Buf σ (E + 1) pre
theorem framePre_wp {W E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (h : OSpec E L pre z rest rp σ) :
    wp W framePre (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length) σ := by
  obtain ⟨hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩ := h
  rw [encList_cons, encIntBin_apply, frame_cons] at hw hE
  simp only [List.cons_append, List.length_cons] at hE
  rw [List.cons_append, List.cons_append, wordAt_cons, wordAt_cons] at hw
  obtain ⟨_, hw2, hw3⟩ := hw
  have hfl := length_frame z.natAbs.bits
  simp only [List.length_append] at hE
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt
  have hsc := sc_le (some (decide (z < 0)))
  simp only [framePre, sq, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, Function.update_apply, hrp,
    show ((rp : ℤ) + 1).toNat = rp + 1 by omega, hw2]
  simp only [Nat.reduceEqDiff, ite_false, ite_true]
  constructorm* _ ∧ _
  all_goals first
    | omega
    | (norm_num; done)
    | (simp only [Int.natAbs_natCast]; omega)
    | (simp; omega)
    | skip
  refine ⟨[], z.natAbs.bits, rp + 2, by simp, rfl, by simp [vRP], by omega, ?_, ?_,
    by simp [vV, bval], by simp [vP2], by simp [Function.update_apply, vEND, hend],
    by simp [Function.update_apply, vB, hb], by simp [Function.update_apply, vCNT, hcnt], ?_,
    by simp [vSG], by omega⟩
  · rw [List.length_append]; omega
  · refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd ?_ _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
    rw [show rp + 2 = rp + 1 + 1 by omega]; exact hw3
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hbuf i hi
theorem post_oinv {E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (rp : ℕ) (σ1 : ℕ → ℤ)
    (hL : L = pre ++ z :: rest) (h40 : 40 ≤ rp) (hE : rp + 1 + (encList encIntBin rest).length = E)
    (h33 : σ1 33 = rp + 1) (h34 : σ1 34 = E) (h19 : σ1 19 = E + 1) (h35 : σ1 35 = pre.length + 1)
    (hw : WordAt σ1 (rp + 1) (encList encIntBin rest)) (hbuf : Buf σ1 (E + 1) pre) (v : ℤ)
    (hv : v = z) :
    OInv E L rest.length (Function.update σ1 (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) v) := by
  have hA : (((E : ℤ) + 1 + ((pre.length : ℤ) + 1)).toNat) = E + 1 + 1 + pre.length := by omega
  rw [hA]
  refine ⟨pre ++ [z], rest, rp + 1, by simp [hL], rfl, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vRP]; rw [Function.update_of_ne (by omega)]; exact_mod_cast h33
  · exact wordAt_upd hw _ _ (by omega)
  · simp only [vEND]; rw [Function.update_of_ne (by omega)]; exact h34
  · simp only [vB]; rw [Function.update_of_ne (by omega)]; exact h19
  · simp only [vCNT]; rw [Function.update_of_ne (by omega)]; simp [h35]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hip : i < pre.length
    · rw [Function.update_of_ne (by omega), hbuf i hip, List.getElem_append_left hip]
    · have : i = pre.length := by omega
      subst this
      rw [show E + 1 + 1 + pre.length = E + 1 + 1 + pre.length from rfl, Function.update_self]
      simp [hv]
theorem framePost_wp {W E : ℕ} (L pre : List ℤ) (z : ℤ) (rest : List ℤ) (σ : ℕ → ℤ)
    (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W) (hL : L = pre ++ z :: rest) (hLE : L.length ≤ E)
    (h : IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0 σ) :
    wp W framePost (OInv E L rest.length) σ := by
  obtain ⟨done, rem, rp, hbz, hlen, hrp, h40, hE, hw, hv, hp2, hend, hb, hcnt, hbuf, hsg, hbzE⟩ := h
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  rw [List.append_nil] at hbz
  rw [← hbz, bval_bits] at hv
  rw [frame_nil, List.singleton_append, wordAt_cons] at hw
  obtain ⟨_, hw2⟩ := hw
  simp only [frame_nil, List.singleton_append, List.length_cons] at hE
  have hzE : z.natAbs ≤ 2 ^ E := by
    have := Nat.lt_two_pow_self (n := z.natAbs)
    have h1 : z.natAbs.size ≤ E := by
      have := length_encIntBin z; rw [encIntBin_apply] at this; simp at this; omega
    have := Nat.lt_size_self z.natAbs
    have : 2 ^ z.natAbs.size ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) h1
    omega
  have hpl : pre.length + 1 ≤ E := by
    rw [hL] at hLE; simp at hLE; omega
  simp only [vV, vP2, vRP, vEND, vB, vCNT, vSG] at hrp hend hb hcnt hsg hv
  by_cases hz : z < 0
  · have hsg2 : σ 36 = 2 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vP2, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg2, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hbuf i hi
  · have hsg1 : σ 36 = 1 := by rw [hsg]; simp [hz, sc]
    simp only [framePost, sq, St.ifLe, wp, Ex.ok, Ex.eval, vV, vRP, vSG, vCNT, vB,
      Function.update_apply, hrp, hsg1, hv, hcnt, hb]
    simp only [Nat.reduceEqDiff, ite_false, ite_true, le_refl, true_implies, not_true_eq_false,
      false_implies, and_true, show ¬ ((2 : ℤ) ≤ 1) by norm_num, true_and, not_false_eq_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine post_oinv L pre z rest rp _ hL h40 (by omega) (by simp) (by simp [hend]) (by simp [hb])
      (by simp) ?_ ?_ _ (by omega)
    · refine wordAt_upd (wordAt_upd hw2 _ _ (by omega)) _ _ (by omega)
    · intro i hi
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hbuf i hi
theorem SHT_exists_pre {W : ℕ} {α : Type*} {s : St} {P : α → (ℕ → ℤ) → Prop}
    {Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ x, SHT W s (P x) Q T) : SHT W s (fun σ => ∃ x, P x σ) Q T :=
  fun σ ⟨x, hx⟩ => h x σ hx
theorem SHT_false {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : ∀ σ, ¬ P σ) :
    SHT W s P Q T := fun σ hσ => absurd hσ (h σ)
def frameCost (E : ℕ) : ℕ :=
  framePre.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size +
    (E * (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) + 2) + framePost.cost)
theorem dok_bitSt : bitSt.dok = true := by decide
theorem dok_framePre : framePre.dok = true := by decide
theorem dok_framePost : framePost.dok = true := by decide
theorem frame_sht {W E : ℕ} (L : List ℤ) (hW : 4 * 2 ^ E + 4 * E + 64 < 2 ^ W)
    (hLE : L.length ≤ E) (j : ℕ) :
    SHT W frameSt (OInv E L (j + 1)) (OInv E L j) (frameCost E) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h2W : 2 < 2 ^ W := by omega
  have key : ∀ x : List ℤ × ℤ × List ℤ × ℕ, x.2.2.1.length = j →
      SHT W frameSt (OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2) (OInv E L j) (frameCost E) := by
    rintro ⟨pre, z, rest, rp⟩ hj
    simp only at hj ⊢
    by_cases hEq : rp + (encList encIntBin (z :: rest)).length = E
    swap
    · exact SHT_false (fun σ h => hEq h.2.2.2.1)
    by_cases hLeq : L = pre ++ z :: rest
    swap
    · exact SHT_false (fun σ h => hLeq h.1)
    have hbzE : z.natAbs.bits.length ≤ E := by
      rw [encList_cons, List.length_append, length_frame, length_encIntBin] at hEq
      rw [Nat.size_eq_bits_len]; omega
    have h1 : SHT W framePre (OSpec E L pre z rest rp)
        (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest z.natAbs.bits.length)
        framePre.cost := SHT.of_wp dok_framePre (fun σ h => framePre_wp L pre z rest rp σ hW h) le_rfl
    have h2 := SHT.loop (W := W) (a := .c 2) (b := .rd (.v vRP)) (s := bitSt)
      (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest) (Tb := bitSt.cost)
      (by simp [Ex.depth]) (by simp [Ex.depth])
      (fun k σ h => by
        obtain ⟨_, _, rp', _, _, hrp, h40, _⟩ := h
        exact ⟨by simp only [Ex.ok]; simpa using h2W, by simp only [Ex.ok, Ex.eval, hrp]; simp [vRP]; omega⟩)
      (fun σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        rw [List.length_eq_zero_iff] at hlen; subst hlen
        rw [frame_nil, List.singleton_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k σ h => by
        obtain ⟨done, rem, rp', _, hlen, hrp, h40, _, hw, _⟩ := h
        obtain ⟨b, rem', rfl⟩ : ∃ b rem', rem = b :: rem' := by
          cases rem with
          | nil => simp at hlen
          | cons b rem' => exact ⟨b, rem', rfl⟩
        rw [frame_cons, List.cons_append, wordAt_cons] at hw
        simp only [Ex.eval, hrp, Int.toNat_natCast, hw.1]; simp [sc])
      (fun k => SHT.of_wp dok_bitSt (fun σ h => bitSt_wp pre _ _ rest k σ hW h) le_rfl)
      z.natAbs.bits.length
    have h3 : SHT W framePost (IInv E pre (sc (some (decide (z < 0)))) z.natAbs.bits rest 0)
        (OInv E L j) framePost.cost := SHT.of_wp dok_framePost (fun σ h => by
          rw [← hj]
          exact framePost_wp L pre z rest σ hW hLeq hLE h) le_rfl
    refine (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) ?_
    unfold frameCost
    have := Nat.mul_le_mul_right (bitSt.cost + ((Ex.c 2).size + (Ex.rd (.v vRP)).size) + 2) hbzE
    omega
  refine (SHT_exists_pre (P := fun (x : List ℤ × ℤ × List ℤ × ℕ) σ => x.2.2.1.length = j ∧
    OSpec E L x.1 x.2.1 x.2.2.1 x.2.2.2 σ) (fun x => ?_)).mono ?_ (fun _ h => h) le_rfl
  · by_cases hx : x.2.2.1.length = j
    · exact (key x hx).mono (fun σ h => h.2) (fun _ h => h) le_rfl
    · exact SHT_false (fun σ h => hx h.1)
  · rintro σ ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
    obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons z rest' => exact ⟨z, rest', rfl⟩
    exact ⟨(pre, z, rest', rp), by simpa using hlen, hL, hrp, h40, hE, hw, hend, hb, hcnt, hbuf⟩
def PostB (W : ℕ) (out : List ℤ) (σ : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, σ 19 = B ∧ out.length < B ∧ 16 ≤ B ∧ 2 * B + 16 < 2 ^ W ∧ σ B = out.length ∧
    ∀ i, i < out.length → σ (B + 1 + i) = out.getD i 0
def DecPre (OB : ℕ) (out : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vOB = OB ∧ σ vOC = out.length ∧ WordAt σ OB out ∧ 40 ≤ OB
def decLoop : St := .loop (.add (.v vRP) (.c 1)) (.v vEND) frameSt
def decCost (E n : ℕ) : ℕ :=
  decInit.cost + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size +
    (n * (frameCost E + ((Ex.add (.v vRP) (.c 1)).size + (Ex.v vEND).size) + 2) + 2) +
    ((Ex.v vB).size + (Ex.v vCNT).size + 1))
theorem dok_decInit : decInit.dok = true := by decide
theorem decSt_sht {W : ℕ} (L : List ℤ) (OB : ℕ)
    (hW : 4 * 2 ^ (OB + (encList encIntBin L).length) + 4 * (OB + (encList encIntBin L).length) + 64
      < 2 ^ W) :
    SHT W decSt (DecPre OB (encList encIntBin L)) (PostB W L)
      (decCost (OB + (encList encIntBin L).length) L.length) := by
  set E := OB + (encList encIntBin L).length with hEdef
  have hLE : L.length ≤ E := by have := length_le_encList L; omega
  have hW0 : W ≠ 0 := by rintro rfl; simp at hW
  have h1 : SHT W decInit (DecPre OB (encList encIntBin L)) (OInv E L L.length) decInit.cost := by
    refine SHT.of_wp dok_decInit (fun σ h => ?_) le_rfl
    obtain ⟨hob, hoc, hw, h40⟩ := h
    simp only [vOB, vOC] at hob hoc
    simp only [decInit, sq, wp, Ex.ok, Ex.eval, vRP, vEND, vB, vCNT, vOB, vOC,
      Function.update_apply, hob, hoc]
    simp only [Nat.reduceEqDiff, ite_false, ite_true]
    constructorm* _ ∧ _
    all_goals first
      | omega
      | (norm_num; done)
      | (simp only [Int.natAbs_natCast]; omega)
      | (simp; omega)
      | skip
    refine ⟨[], L, OB, by simp, rfl, by simp [vRP], h40, by omega, ?_, by simp [vEND, hEdef],
      by simp [vB, hEdef],
      by simp [vCNT], fun i hi => by simp at hi⟩
    refine wordAt_upd (wordAt_upd (wordAt_upd (wordAt_upd hw _ _ (by omega)) _ _ (by omega)) _ _
      (by omega)) _ _ (by omega)
  have h2 := SHT.loop (W := W) (a := .add (.v vRP) (.c 1)) (b := .v vEND) (s := frameSt)
    (OInv E L) (Tb := frameCost E) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun k σ h => by
      obtain ⟨_, _, rp, _, _, hrp, h40, hE, _⟩ := h
      exact ⟨⟨by simp [Ex.ok, vRP], by simp only [Ex.ok]; simpa using hW0, by
        simp only [Ex.eval, hrp]; omega⟩, by simp [Ex.ok, vEND]⟩)
    (fun σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      rw [List.length_eq_zero_iff] at hlen; subst hlen
      simp only [Ex.eval, hrp, hend]; simp at hE; omega)
    (fun k σ h => by
      obtain ⟨_, rest, rp, _, hlen, hrp, h40, hE, _, hend, _⟩ := h
      obtain ⟨z, rest', rfl⟩ : ∃ z rest', rest = z :: rest' := by
        cases rest with
        | nil => simp at hlen
        | cons z rest' => exact ⟨z, rest', rfl⟩
      rw [length_encList_cons] at hE
      simp only [Ex.eval, hrp, hend]; omega)
    (fun k => frame_sht L (by omega) hLE k) L.length
  have h3 : SHT W (.wr (.v vB) (.v vCNT)) (OInv E L 0) (PostB W L)
      ((Ex.v vB).size + (Ex.v vCNT).size + 1) := by
    refine SHT.wr (by simp [Ex.depth]) (by simp [Ex.depth]) (fun σ h => ?_)
    obtain ⟨pre, rest, rp, hL, hlen, hrp, h40, hE, _, hend, hb, hcnt, hbuf⟩ := h
    rw [List.length_eq_zero_iff] at hlen; subst hlen
    rw [List.append_nil] at hL; subst hL
    simp only [Ex.ok, Ex.eval, hb, hcnt]
    refine ⟨by simp [vB], by simp [vCNT], by omega, ⟨E + 1, ?_, by omega, by omega, by omega, ?_, ?_⟩⟩
    · rw [Function.update_of_ne (by omega)]; have : σ 19 = (E : ℤ) + 1 := hb
      rw [this]; push_cast; ring
    · rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_self]
    · intro i hi
      rw [show ((E : ℤ) + 1).toNat = E + 1 by omega, Function.update_of_ne (by omega), hbuf i hi,
        List.getD_eq_getElem _ _ hi]
  exact (h1.seq (h2.seq h3)).mono (fun _ h => h) (fun _ h => h) (by unfold decCost; omega)
end TM2RAM


end T15RAp4

section T15RAp5
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def vJ : ℕ := 40
def vP : ℕ := 41
def vZv : ℕ := 42
def vA : ℕ := 43
def WD (fr : Bool) (w : List Bool) : List Bool := if fr then w.flatMap (fun b => [true, b]) else w
@[simp] theorem WD_nil (fr : Bool) : WD fr [] = [] := by cases fr <;> rfl
theorem WD_append (fr : Bool) (u v : List Bool) : WD fr (u ++ v) = WD fr u ++ WD fr v := by
  cases fr <;> simp [WD]
theorem WD_cons (fr : Bool) (b : Bool) (u : List Bool) : WD fr (b :: u) = WD fr [b] ++ WD fr u := by
  rw [← WD_append]; rfl
theorem length_WD (fr : Bool) (w : List Bool) : (WD fr w).length ≤ 2 * w.length := by
  cases fr
  · simp [WD]; omega
  · simp only [WD, if_true]
    induction w with
    | nil => simp
    | cons b w ih => simp at ih ⊢; omega
def emit1 (e : Ex) : St := .seq (.wr (.v vP) e) (.asg vP (.add (.v vP) (.c 1)))
def emitS (fr : Bool) (e : Ex) : St := if fr then .seq (emit1 (.c 2)) (emit1 e) else emit1 e
def WS (IW : ℕ) (acc : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ vIW = IW ∧ σ vP = IW + 1 + acc.length ∧ σ IW = 0 ∧ WordAt σ (IW + 1) acc ∧
    ∀ a, IW + 1 + acc.length ≤ a → σ a = 0
theorem emit1_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (hW : IW + 2 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emit1 e) R σ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hWS
  simp only [emit1, wp, Ex.ok, Ex.eval, h2, hev]
  have hA : ((IW : ℤ) + 1 + (acc.length : ℤ)).toNat = IW + 1 + acc.length := by omega
  rw [hA]
  refine ⟨by simp [vP], hok, by omega, ?_⟩
  rw [Function.update_of_ne (show vP ≠ IW + 1 + acc.length by simp [vP]; omega), h2]
  refine ⟨by simp [vP], ⟨by simp [vP], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
  apply hR
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vP, vIW]), Function.update_of_ne (by simp [vIW]; omega)]
      exact h1
    · simp; ring
    · rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]; exact h3
    · rw [wordAt_append]
      refine ⟨?_, ?_⟩
      · refine wordAt_upd (wordAt_upd h4 _ _ (by omega)) _ _ (by simp [vP]; omega)
      · intro j hj
        simp at hj; subst hj
        rw [Function.update_of_ne (by simp [vP]; omega)]; simp
    · intro a ha
      simp at ha
      rw [Function.update_of_ne (by simp [vP]; omega), Function.update_of_ne (by omega)]
      exact h5 a (by omega)
  · intro a ha hne
    rw [Function.update_of_ne hne, Function.update_of_ne (by omega)]
theorem emitS_wp {W IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (fr : Bool) (e : Ex) (b : Bool)
    (hWS : WS IW acc σ) (hIW : 50 ≤ IW) (hok : e.ok W σ) (hev : e.eval σ = sc (some b))
    (he : ∀ σ', (∀ a, a < IW → a ≠ vP → σ' a = σ a) → e.ok W σ' ∧ e.eval σ' = e.eval σ)
    (hW : IW + 3 + acc.length < 2 ^ W) (R : (ℕ → ℤ) → Prop)
    (hR : ∀ σ', WS IW (acc ++ WD fr [b]) σ' → (∀ a, a < IW → a ≠ vP → σ' a = σ a) → R σ') :
    wp W (emitS fr e) R σ := by
  cases fr
  · simp only [emitS, Bool.false_eq_true, if_false]
    exact emit1_wp e b hWS hIW hok hev (by omega) R (fun σ' h1 h2 => hR σ' (by simpa [WD] using h1) h2)
  · simp only [emitS, if_true, wp]
    refine emit1_wp (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc]) (by omega) _
      (fun σ1 h1 h1' => ?_)
    obtain ⟨hok', hev'⟩ := he σ1 h1'
    refine emit1_wp e b h1 hIW hok' (by rw [hev', hev]) (by simp; omega) R (fun σ2 h2 h2' => ?_)
    refine hR σ2 (by simpa [WD] using h2) (fun a ha hne => by rw [h2' a ha hne, h1' a ha hne])
def bitEmit (fr : Bool) : St :=
  sq [emitS fr (.c 2), emitS fr (.add (.mod (.v vA) (.c 2)) (.c 1)), .asg vA (.div (.v vA) (.c 2))]
def BInv (fr : Bool) (IW : ℕ) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ a : ℕ, ∃ acc : List Bool, a.bits.length = j ∧ σ vA = a ∧ WS IW acc σ ∧
    acc ++ WD fr (a.bits.flatMap (fun b => [true, b])) = T ∧
    ∀ x, x < IW → x ≠ vP → x ≠ vA → σ x = σ0 x
theorem bitEmit_wp {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ (j + 1) < 2 ^ W) (h : BInv fr IW T σ0 (j + 1) σ) :
    wp W (bitEmit fr) (BInv fr IW T σ0 j) σ := by
  obtain ⟨a, acc, hlen, hA, hWS, hT, hag⟩ := h
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at hlen
    · exact h
  have hbits := bits_pos a ha
  have hlen' : (a / 2).bits.length = j := by rw [hbits] at hlen; simpa using hlen
  have ha2 : a < 2 ^ (j + 1) := by
    have := Nat.lt_size_self a; rw [Nat.size_eq_bits_len] at hlen; rw [hlen] at this; exact this
  have hTlen : acc.length + 3 ≤ T.length + 3 := by rw [← hT]; simp
  simp only [bitEmit, sq, wp]
  have hW2 : a < 2 ^ W := by omega
  refine emitS_wp fr (.c 2) true hWS hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun σ' _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hA1 : σ1 vA = a := by rw [h1' vA (by simp [vA]; omega) (by simp [vA, vP]), hA]
  have hmod : a % 2 + 1 = sc (some (decide (a % 2 = 1))) := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h, sc]
  have hacc1 : (acc ++ WD fr [true]).length + 3 ≤ T.length + 3 := by
    rw [← hT, hbits]; simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_append]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]; simp <;> omega
  refine emitS_wp fr _ (decide (a % 2 = 1)) h1 hIW ?_ ?_ ?_ (by omega) _ (fun σ2 h2 h2' => ?_)
  · simp only [Ex.ok, Ex.eval, hA1]
    refine ⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, ?_⟩, by show 1 < 2 ^ W; omega, ?_⟩
    · have : ((a : ℤ) % 2).natAbs ≤ 1 := by omega
      omega
    · omega
  · simp only [Ex.eval, hA1]; rw [← hmod]; push_cast; omega
  · intro σ' h'
    have : σ' vA = σ1 vA := h' vA (by simp [vA]; omega) (by simp [vA, vP])
    simp only [Ex.ok, Ex.eval, this]
    simp only [hA1]
    exact ⟨⟨⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩, trivial⟩
  have hA2 : σ2 vA = a := by rw [h2' vA (by simp [vA]; omega) (by simp [vA, vP]), hA1]
  simp only [Ex.ok, Ex.eval, hA2]
  refine ⟨by simp [vA], ⟨by simp [vA], by show 2 < 2 ^ W; omega, by omega⟩, ?_⟩
  refine ⟨a / 2, acc ++ WD fr [true] ++ WD fr [decide (a % 2 = 1)], hlen', ?_, ?_, ?_, ?_⟩
  · rw [Function.update_self]; push_cast; omega
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp [vA, vIW])]; exact g1
    · rw [Function.update_of_ne (by simp [vA, vP])]; exact g2
    · rw [Function.update_of_ne (by simp [vA]; omega)]; exact g3
    · exact wordAt_upd g4 _ _ (by simp [vA]; omega)
    · intro x hx; rw [Function.update_of_ne (by simp [vA]; omega)]; exact g5 x hx
  · rw [← hT, hbits]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
    rw [show (true :: decide (a % 2 = 1) :: (a / 2).bits.flatMap fun b => [true, b]) =
      [true] ++ ([decide (a % 2 = 1)] ++ (a / 2).bits.flatMap fun b => [true, b]) by rfl,
      WD_append, WD_append]
  · intro x hx h1x h2x
    rw [Function.update_of_ne h2x, h2' x hx h1x, h1' x hx h1x]
    exact hag x hx h1x h2x
theorem WS_upd {IW : ℕ} {acc : List Bool} {σ : ℕ → ℤ} (h : WS IW acc σ) (x : ℕ) (v : ℤ)
    (hx : x < IW) (h1 : x ≠ vIW) (h2 : x ≠ vP) : WS IW acc (Function.update σ x v) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨?_, ?_, ?_, wordAt_upd g4 _ _ (by omega), ?_⟩
  · rw [Function.update_of_ne (Ne.symm h1)]; exact g1
  · rw [Function.update_of_ne (Ne.symm h2)]; exact g2
  · rw [Function.update_of_ne (by omega)]; exact g3
  · intro a ha; rw [Function.update_of_ne (by omega)]; exact g5 a ha
theorem encList_append (u v : List ℤ) :
    encList encIntBin (u ++ v) = encList encIntBin u ++ encList encIntBin v := by
  induction u with
  | nil => simp
  | cons z u ih => rw [List.cons_append, encList_cons, encList_cons, ih, List.append_assoc]
theorem encList_take_succ (I : List ℤ) (m : ℕ) (h : m < I.length) :
    encList encIntBin (I.take (m + 1)) =
      encList encIntBin (I.take m) ++ frame (encIntBin (I.getD m 0)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, encList_append,
    encList_cons, encList_nil, List.append_nil, List.getD_eq_getElem _ _ h]
theorem length_encList_take (I : List ℤ) (m : ℕ) :
    (encList encIntBin (I.take m)).length ≤ (encList encIntBin I).length := by
  conv_rhs => rw [← List.take_append_drop m I]
  rw [encList_append, List.length_append]; omega
theorem getD_mem (I : List ℤ) (m : ℕ) (h : m < I.length) : I.getD m 0 ∈ I := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem natAbs_lt_bitSize (I : List ℤ) (z : ℤ) (hz : z ∈ I) : z.natAbs < 2 ^ bitSize I :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num)
    (size_le_bitSize_of_mem I z hz))
def Tm (fr : Bool) (I : List ℤ) (m : ℕ) : List Bool :=
  WD fr (encList encIntBin (I.take m)) ++ WD fr [true] ++ WD fr [decide (I.getD m 0 < 0)] ++
    WD fr ((I.getD m 0).natAbs.bits.flatMap fun b => [true, b])
theorem Tm_false (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    Tm fr I m ++ WD fr [false] = WD fr (encList encIntBin (I.take (m + 1))) := by
  rw [encList_take_succ I m h, Tm]
  cases fr <;> simp [WD, frame]
theorem length_Tm (fr : Bool) (I : List ℤ) (m : ℕ) (h : m < I.length) :
    (Tm fr I m).length + 1 ≤ 2 * (encList encIntBin I).length := by
  have h1 := congrArg List.length (Tm_false fr I m h)
  have h2 := length_WD fr (encList encIntBin (I.take (m + 1)))
  have h3 := length_encList_take I (m + 1)
  have h4 : 1 ≤ (WD fr [false]).length := by cases fr <;> simp [WD]
  rw [List.length_append] at h1; omega
def ECtx (W : ℕ) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ) : Prop :=
  σ0 16 = I.length ∧ σ0 17 = inB ∧ (∀ j, j < I.length → σ0 (inB + j) = I.getD j 0) ∧
    50 ≤ inB ∧ inB + I.length ≤ IW ∧
    IW + 8 + 2 * (encList encIntBin I).length + 2 ^ (bitSize I + 1) < 2 ^ W
def Agr (IW : ℕ) (σ0 σ : ℕ → ℤ) : Prop :=
  ∀ x, x < IW → x ≠ vP → x ≠ vJ → x ≠ vZv → x ≠ vA → x ≠ vIW → σ x = σ0 x
def EInv (fr : Bool) (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k : ℕ) (σ : ℕ → ℤ) : Prop :=
  ∃ m, m + k = I.length ∧ σ vJ = m ∧ WS IW (WD fr (encList encIntBin (I.take m))) σ ∧ Agr IW σ0 σ
def intHead (fr : Bool) : St :=
  sq [.asg vZv (.rd (.add (.v 17) (.v vJ))), emitS fr (.c 2),
    .ite (.v vZv) (.c (-1)) (emitS fr (.c 2)) (emitS fr (.c 1)),
    .ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv))]
def bitLoop (fr : Bool) : St := .loop (.c 1) (.v vA) (bitEmit fr)
def intTail (fr : Bool) : St := sq [emitS fr (.c 1), .asg vJ (.add (.v vJ) (.c 1))]
def intSt (fr : Bool) : St := .seq (intHead fr) (.seq (bitLoop fr) (intTail fr))
def HMid (IW : ℕ) (I : List ℤ) (σ0 : ℕ → ℤ) (k m : ℕ) (σh : ℕ → ℤ) : Prop :=
  m + (k + 1) = I.length ∧ σh vJ = m ∧ Agr IW σ0 σh
theorem intHead_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k : ℕ) (σ : ℕ → ℤ) (h : EInv fr IW I σ0 (k + 1) σ) :
    wp W (intHead fr) (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
      BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ := by
  obtain ⟨h16, h17, hin, hinB, hIB, hW⟩ := hC
  obtain ⟨m, hmk, hJ, hWS, hag⟩ := h
  have hm : m < I.length := by omega
  obtain ⟨z, hz⟩ : ∃ z, z = I.getD m 0 := ⟨_, rfl⟩
  have hzI := natAbs_lt_bitSize I z (hz ▸ getD_mem I m hm)
  have hpow : 2 ^ bitSize I ≤ 2 ^ (bitSize I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTl := length_Tm fr I m hm
  have hIW : 50 ≤ IW := by omega
  have h17' : σ 17 = inB := by rw [hag 17 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv])
    (by simp [vA]) (by simp [vIW]), h17]
  have hinm : σ (inB + m) = z := by
    rw [hag (inB + m) (by omega) (by simp [vP]; omega) (by simp [vJ]; omega) (by simp [vZv]; omega)
      (by simp [vA]; omega) (by simp [vIW]; omega), hin m hm, hz]
  simp only [intHead, sq, wp]
  refine ⟨by simp [vZv], ?_, ?_⟩
  · simp only [Ex.ok, Ex.eval, h17', hJ]
    refine ⟨⟨by norm_num, by simp [vJ], by omega⟩, by omega⟩
  have hev : Ex.eval σ (.rd (.add (.v 17) (.v vJ))) = z := by
    simp only [Ex.eval, h17', hJ]
    rw [show ((inB : ℤ) + m).toNat = inB + m by omega]; exact hinm
  rw [hev]
  set acc0 := WD fr (encList encIntBin (I.take m)) with hacc0
  have hWSa := WS_upd hWS vZv z (by simp [vZv]; omega) (by simp [vZv, vIW]) (by simp [vZv, vP])
  have hl0 : acc0.length + (WD fr [true]).length + (WD fr [decide (z < 0)]).length ≤ (Tm fr I m).length := by
    simp only [Tm, List.length_append, ← hz, hacc0]; omega
  refine emitS_wp fr (.c 2) true hWSa hIW (by simp [Ex.ok]; omega) (by simp [Ex.eval, sc])
    (fun _ _ => ⟨by simp [Ex.ok]; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hZ1 : σ1 vZv = z := by
    rw [h1' vZv (by simp [vZv]; omega) (by simp [vZv, vP])]; simp
  have K : ∀ σ2 : ℕ → ℤ, WS IW (acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)]) σ2 →
      (∀ a, a < IW → a ≠ vP → σ2 a = σ1 a) →
      wp W (.ite (.v vZv) (.c (-1)) (.asg vA (.sub (.c 0) (.v vZv))) (.asg vA (.v vZv)))
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ') σ2 := by
    intro σ2 h2 h2'
    have hZ2 : σ2 vZv = z := by rw [h2' vZv (by simp [vZv]; omega) (by simp [vZv, vP]), hZ1]
    have F : ∀ v : ℤ, v = z.natAbs →
        (fun σ' => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
          BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ')
          (Function.update σ2 vA v) := by
      intro v hv
      refine ⟨(m, Function.update σ2 vA v), ⟨hmk, ?_, ?_⟩, ?_⟩
      · show Function.update σ2 vA v vJ = m
        rw [Function.update_of_ne (by simp [vA, vJ]), h2' vJ (by simp [vJ]; omega) (by simp [vJ, vP]),
          h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), Function.update_of_ne (by simp [vZv, vJ]), hJ]
      · intro x hx p1 p2 p3 p4 p5
        show Function.update σ2 vA v x = σ0 x
        rw [Function.update_of_ne p4, h2' x hx p1, h1' x hx p1, Function.update_of_ne p3]
        exact hag x hx p1 p2 p3 p4 p5
      · refine ⟨z.natAbs, acc0 ++ WD fr [true] ++ WD fr [decide (z < 0)], by rw [hz], ?_, ?_, ?_, ?_⟩
        · show Function.update σ2 vA v vA = _; rw [Function.update_self, hv]
        · exact WS_upd h2 vA v (by simp [vA]; omega) (by simp [vA, vIW]) (by simp [vA, vP])
        · simp only [Tm, hacc0, hz]
        · intro _ _ _ _; rfl
    refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
    · simp only [Ex.eval, hZ2] at hneg
      refine ⟨by simp [vA], ?_, F _ ?_⟩
      · simp only [Ex.ok, Ex.eval, hZ2]; refine ⟨by norm_num, by simp [vZv], by omega⟩
      · simp only [Ex.eval, hZ2]; omega
    · simp only [Ex.eval, hZ2] at hpos
      refine ⟨by simp [vA], by simp [Ex.ok, vZv], F _ ?_⟩
      simp only [Ex.eval, hZ2]; omega
  refine ⟨by simp [Ex.ok, vZv], by show 1 < 2 ^ W; omega, fun hneg => ?_, fun hpos => ?_⟩
  · simp only [Ex.eval, hZ1] at hneg
    have hd : decide (z < 0) = true := decide_eq_true (by omega)
    refine emitS_wp fr (.c 2) (decide (z < 0)) h1 hIW (by show 2 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 2 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
  · simp only [Ex.eval, hZ1] at hpos
    have hd : decide (z < 0) = false := decide_eq_false (by omega)
    refine emitS_wp fr (.c 1) (decide (z < 0)) h1 hIW (by show 1 < 2 ^ W; omega)
      (by rw [hd]; rfl) (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩)
      (by rw [List.length_append]; omega) _
      (fun σ2 h2 h2' => K σ2 (by simpa only [List.append_assoc] using h2) h2')
theorem dok_bitEmit (fr : Bool) : (bitEmit fr).dok = true := by cases fr <;> rfl
theorem dok_intHead (fr : Bool) : (intHead fr).dok = true := by cases fr <;> rfl
theorem dok_intTail (fr : Bool) : (intTail fr).dok = true := by cases fr <;> rfl
theorem bits_len_eq_zero {a : ℕ} (h : a.bits.length = 0) : a = 0 :=
  Nat.size_eq_zero.1 (by rw [← Nat.size_eq_bits_len]; exact h)
def loopCost (fr : Bool) (K : ℕ) : ℕ :=
  (Ex.c 1).size + (Ex.v vA).size + (K * ((bitEmit fr).cost + ((Ex.c 1).size + (Ex.v vA).size) + 2) + 2)
theorem bitLoop_sht {W IW : ℕ} (fr : Bool) (T : List Bool) (σ0 : ℕ → ℤ) (K k : ℕ) (hk : k ≤ K)
    (hIW : 50 ≤ IW) (hW : IW + 3 + T.length + 2 ^ K < 2 ^ W) :
    SHT W (bitLoop fr) (BInv fr IW T σ0 k) (BInv fr IW T σ0 0) (loopCost fr K) := by
  have := Nat.one_le_two_pow (n := K)
  have H := SHT.loop (W := W) (a := .c 1) (b := .v vA) (s := bitEmit fr)
    (fun j σ => j ≤ K ∧ BInv fr IW T σ0 j σ) (Tb := (bitEmit fr).cost) (by decide) (by decide)
    (fun _ _ _ => ⟨by show 1 < 2 ^ W; omega, by simp [Ex.ok, vA]⟩)
    (fun σ ⟨_, a, acc, hl, hA, _⟩ => by
      have := bits_len_eq_zero hl; subst this
      simp only [Ex.eval, hA]; norm_num)
    (fun j σ ⟨_, a, acc, hl, hA, _⟩ => by
      have : a ≠ 0 := by rintro rfl; simp at hl
      simp only [Ex.eval, hA]; omega)
    (fun j => SHT.of_wp (dok_bitEmit fr) (fun σ ⟨hj, h⟩ => wp_mono _ (fun σ' h' => ⟨by omega, h'⟩) σ
      (bitEmit_wp fr T σ0 j σ hIW (by
        have : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hj
        omega) h)) le_rfl) k
  exact H.mono (fun σ h => ⟨hk, h⟩) (fun σ h => h.2) (by unfold loopCost; gcongr)
theorem intTail_wp {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k m : ℕ) (σh σ : ℕ → ℤ) (hM : HMid IW I σ0 k m σh)
    (h : BInv fr IW (Tm fr I m) σh 0 σ) : wp W (intTail fr) (EInv fr IW I σ0 k) σ := by
  obtain ⟨_, _, _, hinB, hIB, hW⟩ := hC
  have := Nat.one_le_two_pow (n := bitSize I)
  obtain ⟨hmk, hJ, hag⟩ := hM
  obtain ⟨a, acc, hl, hA, hWS, hT, hag2⟩ := h
  have := bits_len_eq_zero hl; subst this
  have hT' : acc = Tm fr I m := by
    rw [← hT]; cases fr <;> simp [WD]
  subst hT'
  have hm : m < I.length := by omega
  have hTl := length_Tm fr I m hm
  have hLe := length_le_encList I
  have hIW : 50 ≤ IW := by omega
  simp only [intTail, sq, wp]
  refine emitS_wp fr (.c 1) false hWS hIW (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have hJ1 : σ1 vJ = m := by
    rw [h1' vJ (by simp [vJ]; omega) (by simp [vJ, vP]), hag2 vJ (by simp [vJ]; omega)
      (by simp [vJ, vP]) (by simp [vJ, vA]), hJ]
  simp only [Ex.ok, Ex.eval, hJ1]
  refine ⟨by simp [vJ], ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, m + 1, by omega,
    by simp, ?_, ?_⟩
  · rw [← Tm_false fr I m hm]
    exact WS_upd h1 vJ _ (by simp [vJ]; omega) (by simp [vJ, vIW]) (by simp [vJ, vP])
  · intro x hx p1 p2 p3 p4 p5
    rw [Function.update_of_ne p2, h1' x hx p1, hag2 x hx p1 p4, hag x hx p1 p2 p3 p4 p5]
def intCost (fr : Bool) (K : ℕ) : ℕ := (intHead fr).cost + (loopCost fr K + (intTail fr).cost)
theorem intSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) (k : ℕ) :
    SHT W (intSt fr) (EInv fr IW I σ0 (k + 1)) (EInv fr IW I σ0 k) (intCost fr (bitSize I)) := by
  have hC' := hC
  obtain ⟨_, _, _, hinB, hIB, hW⟩ := hC'
  have H1 : SHT W (intHead fr) (EInv fr IW I σ0 (k + 1))
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ) (intHead fr).cost :=
    SHT.of_wp (dok_intHead fr) (fun σ h => intHead_wp fr I inB IW σ0 hC k σ h) le_rfl
  have H3 : SHT W (intTail fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (EInv fr IW I σ0 k) (intTail fr).cost :=
    SHT.of_wp (dok_intTail fr) (fun σ ⟨p, hM, hB⟩ =>
      intTail_wp fr I inB IW σ0 hC k p.1 p.2 σ hM hB) le_rfl
  have H2 : SHT W (bitLoop fr)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧
        BInv fr IW (Tm fr I p.1) p.2 (I.getD p.1 0).natAbs.bits.length σ)
      (fun σ => ∃ p : ℕ × (ℕ → ℤ), HMid IW I σ0 k p.1 p.2 ∧ BInv fr IW (Tm fr I p.1) p.2 0 σ)
      (loopCost fr (bitSize I)) := by
    apply SHT_exists_pre; intro p
    by_cases hp : HMid IW I σ0 k p.1 p.2
    · have hm : p.1 < I.length := by obtain ⟨h1, _⟩ := hp; omega
      have hk : (I.getD p.1 0).natAbs.bits.length ≤ bitSize I := by
        rw [Nat.size_eq_bits_len]; exact size_le_bitSize_of_mem _ _ (getD_mem I _ hm)
      have hTl := length_Tm fr I p.1 hm
      have hpow : 2 ^ bitSize I ≤ 2 ^ (bitSize I + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact (bitLoop_sht fr (Tm fr I p.1) p.2 (bitSize I) _ hk (by omega) (by omega)).mono
        (fun σ h => h.2) (fun σ h => ⟨p, hp, h⟩) le_rfl
    · exact SHT_false (fun σ h => hp h.1)
  exact H1.seq (H2.seq H3)
def encLoop (fr : Bool) : St := .loop (.add (.v vJ) (.c 1)) (.v 16) (intSt fr)
def encLoopCost (fr : Bool) (K L : ℕ) : ℕ :=
  (Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size +
    (L * (intCost fr K + ((Ex.add (.v vJ) (.c 1)).size + (Ex.v 16).size) + 2) + 2)
theorem encLoop_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB IW : ℕ) (σ0 : ℕ → ℤ)
    (hC : ECtx W I inB IW σ0) :
    SHT W (encLoop fr) (EInv fr IW I σ0 I.length) (EInv fr IW I σ0 0)
      (encLoopCost fr (bitSize I) I.length) := by
  have hC' := hC
  obtain ⟨h16, _, _, hinB, hIB, hW⟩ := hC'
  have := Nat.one_le_two_pow (n := bitSize I)
  have hLe := length_le_encList I
  have h16' : ∀ σ, Agr IW σ0 σ → σ 16 = I.length := fun σ hag => by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA])
      (by simp [vIW]), h16]
  exact SHT.loop (EInv fr IW I σ0) (by decide) (by decide)
    (fun k σ ⟨m, hmk, hJ, _, _⟩ => ⟨by
      simp only [Ex.ok, Ex.eval, hJ]
      exact ⟨by simp [vJ], by show 1 < 2 ^ W; omega, by omega⟩, by simp [Ex.ok]⟩)
    (fun σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k σ ⟨m, hmk, hJ, _, hag⟩ => by simp only [Ex.eval, hJ, h16' σ hag]; omega)
    (fun k => intSt_sht fr I inB IW σ0 hC k) I.length
def PreE (I : List ℤ) (inB : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 16 = I.length ∧ σ 17 = inB ∧ σ 18 = inB + I.length ∧
    (∀ j, j < I.length → σ (inB + j) = I.getD j 0) ∧ ∀ a, inB + I.length ≤ a → σ a = 0
def encHead (VB : ℕ) : St :=
  sq [.asg vIW (.add (.v 18) (.c VB)), .asg vP (.add (.v vIW) (.c 1)), .asg vJ (.c 0)]
def encSt (fr : Bool) (VB : ℕ) : St := .seq (encHead VB) (encLoop fr)
def encCost (fr : Bool) (VB K L : ℕ) : ℕ := (encHead VB).cost + encLoopCost fr K L
theorem encSt_sht {W : ℕ} (fr : Bool) (I : List ℤ) (inB VB : ℕ) (hinB : 50 ≤ inB)
    (hW : inB + I.length + VB + 8 + 2 * (encList encIntBin I).length + 2 ^ (bitSize I + 1) < 2 ^ W) :
    SHT W (encSt fr VB) (PreE I inB)
      (fun σ => ∃ σ0, PreE I inB σ0 ∧ EInv fr (inB + I.length + VB) I σ0 0 σ)
      (encCost fr VB (bitSize I) I.length) := by
  set IW := inB + I.length + VB with hIWd
  have := Nat.one_le_two_pow (n := bitSize I)
  have hd : (encHead VB).dok = true := rfl
  refine SHT.mono (P := fun σ => ∃ σ0, PreE I inB σ0 ∧ σ = σ0) ?_ (fun σ h => ⟨σ, h, rfl⟩)
    (fun σ h => h) le_rfl
  apply SHT_exists_pre; intro σ0
  by_cases hP : PreE I inB σ0
  · have hC : ECtx W I inB IW σ0 := ⟨hP.1, hP.2.1, hP.2.2.2.1, hinB, by omega, by omega⟩
    obtain ⟨h16, h17, h18, hin, hz⟩ := hP
    refine SHT.seq (R := EInv fr IW I σ0 I.length)
      (SHT.of_wp hd (fun σ ⟨_, hσ⟩ => ?_) le_rfl)
      ((encLoop_sht fr I inB IW σ0 hC).mono (fun σ h => h) (fun σ h => ⟨σ0, ⟨h16, h17, h18, hin, hz⟩, h⟩) le_rfl)
    subst hσ
    simp only [encHead, sq, wp, Ex.ok, Ex.eval, h18]
    refine ⟨by simp [vIW], ⟨by simp, by simp only [Int.natAbs_natCast]; omega, by omega⟩, ?_⟩
    simp only [Function.update_self]
    refine ⟨by simp [vP], ⟨by simp [vIW], by simp only [Int.natAbs_one]; omega, by omega⟩, ?_⟩
    refine ⟨by simp [vJ], by simp, 0, by simp, by simp, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [vIW, vJ, vP, hIWd]
      · simp [vJ, vP, hIWd]
      · rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
      · intro j hj; simp at hj
      · intro a ha
        rw [Function.update_of_ne (by simp [vJ]; omega), Function.update_of_ne (by simp [vP]; omega),
          Function.update_of_ne (by simp [vIW]; omega)]
        exact hz _ (by omega)
    · intro x _ p1 p2 _ _ p5
      rw [Function.update_of_ne p2, Function.update_of_ne p1, Function.update_of_ne p5]
  · exact SHT_false (fun σ h => hP h.1)
end TM2RAM


end T15RAp5

section T15RAp6
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def WS0 (IW : ℕ) (w : List Bool) (σ : ℕ → ℤ) : Prop :=
  σ IW = 0 ∧ WordAt σ (IW + 1) w ∧ ∀ a, IW + 1 + w.length ≤ a → σ a = 0
section simtail
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def simTail (c d : ℕ) : St :=
  .seq (initSt k c d (qc e (some tm.q₀))) (.seq (mainLoop e tm) decSt)
def tailE (k c d n IW : ℕ) : ℕ :=
  (IW + n + 2) + 2 * (k * (c * (n + 1) ^ d + 2)) + c * (n + 1) ^ d
noncomputable def tailCost (c d n IW : ℕ) : ℕ :=
  (initSt k c d (qc e (some tm.q₀))).cost +
    ((1 + 1 + (c * (n + 1) ^ d * ((stepSt e tm).cost + (1 + 1) + 2) + 2)) +
      decCost (tailE k c d n IW) (c * (n + 1) ^ d))
theorem init_linv (c d : ℕ) (w : List Bool) (IW u0 : ℕ) (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (σ : ℕ → ℤ)
    (h : ∃ σ0, σ0 vN = (w.length : ℤ) ∧ σ0 vIW = (IW : ℤ) ∧ (WS0 IW w σ0 ∧ R σ0) ∧
      InitPost k c d (qc e (some tm.q₀)) σ0 σ) :
    LInv e tm w IW (IW + w.length + 2) (c * (w.length + 1) ^ d + 2) u0 u0 σ := by
  obtain ⟨σ0, hn, hiw, ⟨⟨z1, z2, z3⟩, _⟩, hP⟩ := h
  have hn' : (σ0 vN).toNat = w.length := by rw [hn]; simp
  have hiw' : (σ0 vIW).toNat = IW := by rw [hiw]; simp
  simp only [InitPost, hn', hiw'] at hP
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hP
  set M := c * (w.length + 1) ^ d + 2
  set Z := IW + w.length + 2
  refine ⟨le_rfl, ?_, ?_⟩
  · simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨f4, ?_, by rw [f8, hn], by rw [f9, hiw], f3, by rw [f6]; simp, ?_, ?_, ?_, ?_⟩
    · rw [f5]; simp
    · rw [f10 IW hIW]; exact z1
    · rw [f10 _ (by omega)]; exact z3 _ (by omega)
    · intro j hj; rw [f10 _ (by omega)]; exact z2 j hj
    · intro j hj; simp at hj
  · intro i
    simp only [Nat.sub_self, MultiTapeTM.runFrom, Function.iterate_zero, id, MultiTapeNTM.initCfg,
      Cfg.init]
    refine ⟨by rw [f7 i]; simp, fun p hp1 hp2 => ?_⟩
    have hlo := cellA_lo (Z := Z) (M := M) (i := i.val) hp1
    rw [f10 _ (by omega), z3 _ (by omega)]; rfl
theorem simTail_sht {W : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ)
    (R : (ℕ → ℤ) → Prop) (hIW : 102 + 2 * k ≤ IW)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hW : 4 * 2 ^ tailE k c d w.length IW + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (simTail e tm c d)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ R σ)
      (PostB W out) (tailCost e tm c d w.length IW) := by
  set n := w.length with hn
  set U := c * (n + 1) ^ d with hU
  set M := U + 2 with hM
  set Z := IW + n + 2 with hZ
  set E := tailE k c d n IW with hE
  have hE' : E = Z + 2 * (k * M) + U := rfl
  have hE2 : E < 2 ^ E := Nat.lt_two_pow_self
  have hkM : (2 * k + 2) * M = 2 * (k * M) + 2 * M := by ring
  have hq0 : qc e (some tm.q₀) ≤ m := qc_le e _
  have hL : Lay k m n IW Z M W := ⟨hIW, rfl, by omega, by omega⟩
  have hex : ∃ u, (tm.runFrom (tm.initCfg w) u).state = none := by
    obtain ⟨u, _, hu⟩ := ht; exact ⟨u, hu⟩
  set u0 := Nat.find hex with hu0d
  have hu0 : (tm.runFrom (tm.initCfg w) u0).state = none := Nat.find_spec hex
  have hlive : ∀ u < u0, (tm.runFrom (tm.initCfg w) u).state ≠ none := fun u hu => Nat.find_min hex hu
  have hu0U : u0 ≤ U := by
    obtain ⟨u, hu1, hu2⟩ := ht; exact le_trans (Nat.find_min' hex hu2) hu1
  have hout : (tm.runFrom (tm.initCfg w) u0).output = encList encIntBin out := by
    obtain ⟨u, hu1, hu2⟩ := hcomp
    rw [← hu2, MultiTapeTM.runFrom_eq_of_halt tm _ (Nat.find_min' hex hu1) hu0]
  have hlenout : (encList encIntBin out).length ≤ U := by
    rw [← hout]; exact le_trans (runFrom_bounds tm w u0).2 hu0U
  have H1 := initSt_sht (W := W) k c d (qc e (some tm.q₀)) n IW (fun σ => WS0 IW w σ ∧ R σ)
    (by omega) (by
      have h1 : (2 * k + 2) * (c * (n + 1) ^ d + 2) = 2 * (k * M) + 2 * M := by rw [hM, hU]; ring
      have h2 : 2 * (k * (c * (n + 1) ^ d + 2)) = 2 * (k * M) := by rw [hM, hU]
      have h3 : tailE k c d n IW = Z + 2 * (k * M) + U := rfl
      omega)
  have H2 := mainLoop_sht e tm w u0 hu0 hlive hL (by omega)
  have H3 := decSt_sht (W := W) out (Z + 2 * (k * M)) (by
    have h1 : Z + 2 * (k * M) + (encList encIntBin out).length ≤ E := by omega
    have h2 : 2 ^ (Z + 2 * (k * M) + (encList encIntBin out).length) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) h1
    omega)
  refine ((H1.mono (fun σ h => ⟨h.1, h.2.1, h.2.2⟩)
    (fun σ h => init_linv e tm c d w IW u0 R hIW σ h) le_rfl).seq
    ((H2.mono (fun σ h => h) (fun σ h => ?_) le_rfl).seq H3)).mono (fun σ h => h) (fun σ h => h) ?_
  · obtain ⟨_, ho, _⟩ := h
    simp only [Nat.sub_zero, hout] at ho
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := ho
    exact ⟨o5, o6, fun j hj => o10 j hj, by omega⟩
  · unfold tailCost
    have : u0 * ((stepSt e tm).cost + (1 + 1) + 2) ≤ U * ((stepSt e tm).cost + (1 + 1) + 2) :=
      Nat.mul_le_mul_right _ hu0U
    have h2 : decCost (Z + 2 * (k * M) + (encList encIntBin out).length) out.length ≤ decCost E U := by
      have := length_le_encList out
      unfold decCost frameCost
      gcongr
      · omega
      · omega
    rw [← hU, ← hE]
    omega
end simtail
end TM2RAM


end T15RAp6

section T15RAp7
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
theorem pre_vals : regOps proPre (fun _ => 0) 1 = 5 ∧ regOps proPre (fun _ => 0) 4 = 1 ∧
    regOps proPre (fun _ => 0) 5 = -1 ∧ regOps proPre (fun _ => 0) 2 = 64 ∧
    ∀ a, 16 ≤ a → regOps proPre (fun _ => 0) a = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun a ha => ?_⟩
  all_goals try simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply]
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h2 : a ≠ 2 := by omega
  have h3 : a ≠ 3 := by omega
  have h4 : a ≠ 4 := by omega
  have h5 : a ≠ 5 := by omega
  simp [regOps, proPre, proSegA, proSegB, proSegC, HT.regOp, Function.update_apply, h0, h1, h2, h3,
    h4, h5]
theorem inputAt_nil {r : ℕ → ℤ} (h : InputAt [] r) : r = fun _ => 0 := by
  funext a
  obtain ⟨h0, _, h2⟩ := h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using h0
  · exact h2 a (by simpa using ha)
theorem prologue_nil_ht (M W : ℕ) (hM : 128 ≤ M) (hW : growL proPre M < 2 ^ W) :
    HT W prologue (fun r => InputAt [] r ∧ AbsLe M r) (ProDone []) (proCost 0) := by
  obtain ⟨v1, v4, v5, v2, vz⟩ := pre_vals
  set R := regOps proPre (fun _ => 0) with hR
  have hpre : HT W (Code.ofList proPre) (fun r => InputAt [] r ∧ AbsLe M r) (fun r => r = R) 55 := by
    apply HT.of_forall
    rintro r0 ⟨hin, hab⟩
    have h0 := inputAt_nil hin
    subst h0
    have hb := HT.ops W proPre (fun _ => 0) (by simp [proPre, proSegA, proSegB, proSegC, HT.isDet, isBasic])
      (stepsOK_of_absLe W proPre M _ (by omega) (proPre_consts M (by omega)) hab hW)
    rwa [length_proPre] at hb
  have hloop := HT.loop (W := W) (x := 1) (y := 5) (body := Code.ofList proBody)
    (fun j r => j = 0 ∧ r = R) (Tb := 0)
    (fun r ⟨_, hr⟩ => by rw [hr, v1, v5]; omega)
    (fun k r ⟨hk, _⟩ => absurd hk (by omega))
    (fun k c m hm => absurd hm.1 (by omega)) 0
  have hpost : HT W (Code.ofList proPost) (fun r => 0 = 0 ∧ r = R) (ProDone []) 3 := by
    apply HT.of_forall
    rintro r0 ⟨_, rfl⟩
    have hb := HT.ops W proPost R (by simp [proPost, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      refine ⟨?_, ?_, ?_, fun j hj => absurd hj (by simp), fun a ha => ?_⟩
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v4, v5]
        simp
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2]
        rfl
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, v2,
          v4, v5]
        rfl
      · simp only [List.length_nil, add_zero, inBase] at ha
        simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
        exact vz a (by omega)
    · simp only [proPost, stepsOK_cons, stepsOK_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact StepsOK.val' W _ _ _ 64 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          (by rw [v4, v5]; omega) (by rw [v4, v5]; omega) h
      · exact StepsOK.auto W _ _ (by simp)
      · intro h
        refine StepsOK.val' W _ _ _ 128 (lt_of_le_of_lt (by omega) (lt_of_le_of_lt (le_growL _ _) hW))
          ?_ ?_ h <;>
        simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, v2, v4, v5] <;> omega
  exact ((hpre.seq ((hloop.pre (fun r hr => ⟨rfl, hr⟩)).seq hpost))).cost (by simp [proCost])
theorem bound_M' (x : List ℤ) : 32 * x.length + 128 ≤ 2 ^ (bitSize x + 8) := by
  have h1 := length_le_bitSize x
  have h2 : bitSize x < 2 ^ bitSize x := Nat.lt_two_pow_self
  rw [pow_add]; norm_num; omega
theorem prologue_any (I : List ℤ) (W : ℕ) (hM : growL proPre (2 ^ (bitSize I + 8)) < 2 ^ W) :
    HT W prologue (fun r => InputAt I r ∧ AbsLe (2 ^ (bitSize I + 8)) r) (ProDone I)
      (proCost I.length) := by
  rcases I with _ | ⟨z, I'⟩
  · exact prologue_nil_ht _ W (by have := bound_M' []; simp at this ⊢; omega) hM
  · exact prologue_ht _ _ W (by simp) (bound_M' _) hM
def xferB : List Instr := [.copy 16 10, .copy 17 11, .copy 18 12]
def mainCodeB (S : St) : Code := .seq prologue (.seq (Code.ofList xferB) (.seq S.code emit))
theorem main_ht' (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T) :
    HT W (mainCodeB S) (fun r => InputAt x r ∧ AbsLe (2 ^ (bitSize x + 8)) r) (EmPost out)
      (proCost x.length + 3 + T + emCost out.length) := by
  have hp := prologue_any x W hM
  have hxf : HT W (Code.ofList xferB) (ProDone x) (PreE x (inBase x.length)) 3 := by
    apply HT.of_forall
    rintro r0 ⟨h10, h11, h12, hin, hz⟩
    have hb := HT.ops W xferB r0 (by simp [xferB, HT.isDet, isBasic])
      (by simp only [xferB, stepsOK_cons, stepsOK_nil, and_true]
          exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
            StepsOK.auto W _ _ (by simp)⟩)
    refine hb.post ?_
    rintro r rfl
    have hinB : inBase x.length = 16 * x.length + 64 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
    · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
    · intro j hj
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hin j hj
    · intro a ha
      simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      exact hz a ha
  have hmain : HT W S.code (PreE x (inBase x.length)) (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) T := by
    apply HT.of_forall
    intro r0 hr0
    exact (hS r0 hr0).pre (fun r e j _ => by rw [e])
  have hem : HT W emit (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
    refine (emit_ht out W).pre ?_
    rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
    refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
    rw [← hA (B + 1 + i) (by omega), hbuf i hi]
  exact (hp.seq (hxf.seq (hmain.seq hem))).cost (by omega)
theorem readBlock_of_emPost' (out : List ℤ) (r : ℕ → ℤ) (h : EmPost out r) :
    readBlock r 0 (r 0).toNat = out := by
  obtain ⟨h0, h1⟩ := h
  rw [h0]; simp only [Int.toNat_natCast, readBlock]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  rw [show 0 + 1 + i = i + 1 by omega, h1 i hi2, List.getD_eq_getElem _ _ hi2]
theorem run_of_SHT (S : St) (x : List ℤ) (W T : ℕ) (out : List ℤ) (c : ℕ → Bool) (B extra : ℕ)
    (q : Polynomial ℕ) (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize x + extra))
    (hS : SHT W S (PreE x (inBase x.length)) (PostB W out) T)
    (hB : proCost x.length + 3 + T + emCost out.length ≤ B) :
    RunBounded ((mainCodeB S).compile 0) noOracle c x B q extra ∧
      outputAfter ((mainCodeB S).compile 0) noOracle c x B = out := by
  have hm := main_ht' S x W T out hM hS
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', e, hpost, hcost, _⟩ := hm c (initMS x) hpre
  have hσW : bitSize x ≤ W := by
    have h2 : 2 ^ (bitSize x + 8) ≤ growL proPre (2 ^ (bitSize x + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize x + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS x).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top e noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end TM2RAM


end T15RAp7

section T15RAp8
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


end T15RAp8

section T15RAp9
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def encFin : St := .asg vN (.sub (.sub (.v vP) (.v vIW)) (.c 1))
theorem length_encList_le (I : List ℤ) : (encList encIntBin I).length ≤ 3 * bitSize I := by
  induction I with
  | nil => simp
  | cons z I ih => rw [length_encList_cons]; simp only [bitSize, List.map_cons, List.sum_cons] at ih ⊢; omega
section det
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def detS (c d : ℕ) : St :=
  .seq (encSt false (2 * k + 102)) (.seq encFin (simTail e tm c d))
theorem detS_sht (c d : ℕ) (I out : List ℤ) (W : ℕ)
    (hcomp : tm.Computes (encList encIntBin I) (encList encIntBin out))
    (ht : ∃ u ≤ c * ((encList encIntBin I).length + 1) ^ d,
      (tm.runFrom (tm.initCfg (encList encIntBin I)) u).state = none)
    (hWe : inBase I.length + I.length + (2 * k + 102) + 8 + 2 * (encList encIntBin I).length +
      2 ^ (bitSize I + 1) < 2 ^ W)
    (hWt : 4 * 2 ^ tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) +
      4 * tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) + 64 +
      ((encList encIntBin I).length + 1) ^ d + c + m < 2 ^ W) :
    SHT W (detS e tm c d) (PreE I (inBase I.length)) (PostB W out)
      (encCost false (2 * k + 102) (bitSize I) I.length + (encFin.cost +
        tailCost e tm c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)))) := by
  set w := encList encIntBin I with hw
  set IW := inBase I.length + I.length + (2 * k + 102) with hIW
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have H1 := encSt_sht (W := W) false I (inBase I.length) (2 * k + 102) (by omega) hWe
  have H3 := simTail_sht (W := W) e tm c d w IW out (fun _ => True) (by omega) hcomp ht hWt
  have H2 : SHT W encFin (fun σ => ∃ σ0, PreE I (inBase I.length) σ0 ∧ EInv false IW I σ0 0 σ)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ True) encFin.cost := by
    refine SHT.of_wp rfl (fun σ ⟨σ0, _, hE⟩ => ?_) le_rfl
    obtain ⟨m', hm', _, hWS, _⟩ := hE
    have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
    rw [htk] at hWS
    simp only [WD, Bool.false_eq_true, if_false] at hWS
    obtain ⟨w1, w2, w3, w4, w5⟩ := hWS
    have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
    have h2 : 2 ^ (bitSize I + 1) ≥ 1 := Nat.one_le_two_pow
    simp only [encFin, wp, Ex.ok, Ex.eval, hv]
    refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
      ?_, ?_, ?_, trivial⟩
    · simp
    · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
    · refine ⟨?_, wordAt_upd w4 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w3
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w5 a ha
  exact H1.seq (H2.seq H3)
theorem tailE_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailE k c d n IW ≤ tailE k c d n' IW' := by
  unfold tailE; gcongr
theorem tailCost_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailCost e tm c d n IW ≤ tailCost e tm c d n' IW' := by
  have := tailE_mono (k := k) (c := c) (d := d) h1 h2
  unfold tailCost decCost frameCost; gcongr
end det
theorem encCost_mono {fr : Bool} {VB K K' L L' : ℕ} (h1 : K ≤ K') (h2 : L ≤ L') :
    encCost fr VB K L ≤ encCost fr VB K' L' := by
  unfold encCost encLoopCost intCost loopCost; gcongr
theorem emCost_le (n : ℕ) : emCost n ≤ 23 + 6 * n := by unfold emCost; omega
theorem proCost_le (n : ℕ) : proCost n ≤ 60 + 7 * n := by unfold proCost; omega
theorem eval_CX (A D x : ℕ) : (Polynomial.C A * (Polynomial.X + 1) ^ D).eval x = A * (x + 1) ^ D := by
  simp
theorem det_base (F : List ℤ → List ℤ)
    (hF : ComputableInPolyTime F (encList encIntBin) (encList encIntBin)) :
    ∃ (P : Program) (A D : ℕ), ∀ (I : List ℤ) (cs : ℕ → Bool) (B extra : ℕ),
      A * (bitSize I + 1) ^ D ≤ B →
      RunBounded P noOracle cs I B (Polynomial.C A * (Polynomial.X + 1) ^ D) extra ∧
        outputAfter P noOracle cs I B = F I := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hF
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((B + 8) * 2 ^ 55 + (20 * B + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * B + 1) ^ d + 2)) + c * (3 * B + 1) ^ d) + 4 * B + (3 * B + 1) ^ d + c + m + 20) +
      (63 + 7 * B + (encCost false (2 * k + 102) B B + (encFin.cost +
        tailCost e tm c d (3 * B) (17 * B + 64 + (2 * k + 102)))) + 23 + 6 * (c * (3 * B + 1) ^ d))) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨(mainCodeB (detS e tm c d)).compile 0, A, D, fun I cs B extra hB => ?_⟩
  set bs := bitSize I with hbs
  set w := encList encIntBin I with hw
  set n := w.length with hn
  set L := I.length with hLd
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hinB : inBase L = 16 * L + 64 := rfl
  set W := (bs + 8) * 2 ^ 55 + (20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d) + 4 * bs + (3 * bs + 1) ^ d + c + m + 20
    with hWd
  have hA1 := hAD bs extra
  have hA0 := hAD bs 0
  rw [eval_CX] at hA1 hA0
  simp only [add_zero] at hA0
  have hcomp := (htm I).1
  have hrt := (htm I).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd n
  have ht' : ∃ u ≤ c * (n + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none := ⟨t n, htn, hhalt⟩
  have hpow : (n + 1) ^ d ≤ (3 * bs + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (n + 1) ^ d ≤ c * (3 * bs + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (F I)).length ≤ c * (n + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t n) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t n)).2 htn
  have hE : tailE k c d n (inBase L + L + (2 * k + 102)) ≤ 20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d := by
    unfold tailE
    have : k * (c * (n + 1) ^ d + 2) ≤ k * (c * (3 * bs + 1) ^ d + 2) := by gcongr
    omega
  have hWe : inBase L + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (bs + 1) < 2 ^ W := by
    have a1 : inBase L + L + (2 * k + 102) + 8 + 2 * n < 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n) :=
      Nat.lt_two_pow_self
    have a2 : 2 ^ (bs + 1) < 2 ^ (bs + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have a3 := pow_add_lt a1 a2
    have a4 : 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n + (bs + 2) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWt : 4 * 2 ^ tailE k c d n (inBase L + L + (2 * k + 102)) +
      4 * tailE k c d n (inBase L + L + (2 * k + 102)) + 64 + (n + 1) ^ d + c + m < 2 ^ W := by
    set E := tailE k c d n (inBase L + L + (2 * k + 102))
    have b1 : E < 2 ^ E := Nat.lt_two_pow_self
    have b2 : 4 * 2 ^ E + 4 * E + 64 < 2 ^ (E + 7) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]; omega
    have b3 : (3 * bs + 1) ^ d + c + m < 2 ^ ((3 * bs + 1) ^ d + c + m) := Nat.lt_two_pow_self
    have b4 := pow_add_lt b2 b3
    have b5 : 2 ^ (E + 7 + ((3 * bs + 1) ^ d + c + m) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : growL proPre (2 ^ (bs + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bs + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bs + 8) * 2 ^ 55 < W := by rw [hWd]; omega
    have c2 : 2 ^ ((bs + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hS := detS_sht e tm c d I (F I) W hcomp ht' hWe hWt
  have hWq : W ≤ (Polynomial.C (A : ℕ) * (Polynomial.X + 1) ^ D).eval (bs + extra) := by
    rw [eval_CX]; exact le_trans (Nat.le_add_right W _) hA1
  refine run_of_SHT _ I W _ (F I) cs B extra _ hM hWq hS ?_
  have d1 := encCost_mono (fr := false) (VB := 2 * k + 102) (le_refl bs) hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hn3
    (show inBase L + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (F I).length
  have d4 := proCost_le L
  have d5 := length_le_encList (F I)
  show proCost L + 3 + (encCost false (2 * k + 102) bs L + (encFin.cost +
    tailCost e tm c d n (inBase L + L + (2 * k + 102)))) + emCost (F I).length ≤ B
  omega
end TM2RAM


end T15RAp9

section T15RAp10
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
def CHT (W : ℕ) (c : ℕ → Bool) (a : Code) (P Q : ℕ → (ℕ → ℤ) → Prop) (T : ℕ) : Prop :=
  ∀ m : MS, P m.coinsRead m.reg →
    ∃ m', Exec W c a m m' ∧ Q m'.coinsRead m'.reg ∧ m'.cost ≤ m.cost + T
namespace CHT
variable {W : ℕ} {c : ℕ → Bool}
theorem of_HT {a : Code} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : HT W a P Q T) (j : ℕ) :
    CHT W c a (fun i r => i = j ∧ P r) (fun i r => i = j ∧ Q r) T := by
  rintro m ⟨rfl, hP⟩
  obtain ⟨m', e, hQ, hc, hk⟩ := h c m hP
  exact ⟨m', e, ⟨hk, hQ⟩, hc⟩
theorem mono {a : Code} {P P' Q Q' : ℕ → (ℕ → ℤ) → Prop} {T T' : ℕ} (h : CHT W c a P Q T)
    (hP : ∀ j r, P' j r → P j r) (hQ : ∀ j r, Q j r → Q' j r) (hT : T ≤ T') : CHT W c a P' Q' T' := by
  intro m hm
  obtain ⟨m', e, hq, hc⟩ := h m (hP _ _ hm)
  exact ⟨m', e, hQ _ _ hq, by omega⟩
theorem seq {a b : Code} {P R Q : ℕ → (ℕ → ℤ) → Prop} {T1 T2 : ℕ} (h1 : CHT W c a P R T1)
    (h2 : CHT W c b R Q T2) : CHT W c (.seq a b) P Q (T1 + T2) := by
  intro m hm
  obtain ⟨m1, e1, r1, c1⟩ := h1 m hm
  obtain ⟨m2, e2, r2, c2⟩ := h2 m1 r1
  exact ⟨m2, .seq a b m m1 m2 e1 e2, r2, by omega⟩
theorem skip (P : ℕ → (ℕ → ℤ) → Prop) : CHT W c .skip P P 0 := fun m hm =>
  ⟨m, .skip m, hm, by omega⟩
theorem op (i : Instr) (hi : isBasic i = true)
    {P Q : ℕ → (ℕ → ℤ) → Prop}
    (h : ∀ m : MS, P m.coinsRead m.reg → (AllBnd W m.reg → AllBnd W (opApply c i m).reg) ∧
      Q (opApply c i m).coinsRead (opApply c i m).reg)
    (hcost : ∀ m : MS, (opApply c i m).cost = m.cost + 1) : CHT W c (.op i) P Q 1 := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  exact ⟨opApply c i m, .op i m hi h1, h2, by rw [hcost]⟩
theorem loop {x y : ℕ} {body : Code} (Inv : ℕ → ℕ → (ℕ → ℤ) → Prop) {Tb : ℕ}
    (hstop : ∀ j r, Inv 0 j r → ¬ r x ≤ r y) (hgo : ∀ k j r, Inv (k + 1) j r → r x ≤ r y)
    (hbody : ∀ k, CHT W c body (Inv (k + 1)) (Inv k) Tb) :
    ∀ k, CHT W c (.loop x y body) (Inv k) (Inv 0) (k * (Tb + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    exact ⟨m.tick.tick, .loopF x y body m (hstop _ _ hm), hm, by simp [MS.tick]⟩
  | succ k ih =>
    intro m hm
    obtain ⟨m1, e1, r1, c1⟩ := hbody k m.tick hm
    obtain ⟨m2, e2, r2, c2⟩ := ih m1.tick r1
    refine ⟨m2, .loopT x y body m m1 m2 (hgo _ _ _ hm) e1 e2, r2, ?_⟩
    simp only [MS.tick] at c1 c2
    have : (k + 1) * (Tb + 2) = k * (Tb + 2) + Tb + 2 := by ring
    omega
end CHT
def vX : ℕ := 44
def vV2 : ℕ := 45
def vNC : ℕ := 46
def vCI : ℕ := 47
def coinBody : Code :=
  Code.ofList [.coin 0, .const 1 1, .add 0 0 1, .store vP 0, .add vP vP 1, .add vCI vCI 1]
def coinLoop : Code := .loop vCI vNC coinBody
def coinCode (b : Bool) : ℤ := if b then 2 else 1
def CInv (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (k j : ℕ) (r : ℕ → ℤ) : Prop :=
  k ≤ N ∧ j = N - k ∧ r vNC = N ∧ r vCI = ((N - k : ℕ) : ℤ) + 1 ∧ r vP = ((Cb + (N - k) : ℕ) : ℤ) ∧
    (∀ i, i < N - k → r (Cb + i) = coinCode (c i)) ∧
    ∀ a, 16 ≤ a → a ≠ vP → a ≠ vCI → (a < Cb ∨ Cb + (N - k) ≤ a) → r a = r0 a
theorem coinBody_cht {W : ℕ} (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (hCb : 50 ≤ Cb)
    (hW : Cb + N + 4 < 2 ^ W) (k : ℕ) :
    CHT W c coinBody (CInv c N Cb r0 (k + 1)) (CInv c N Cb r0 k) 6 := by
  intro m ⟨hk, hj, hNC, hCI, hP, hcells, hfr⟩
  have hP' : m.reg 41 = ((Cb + (N - (k + 1)) : ℕ) : ℤ) := hP
  have hCI' : m.reg 47 = ((N - (k + 1) : ℕ) : ℤ) + 1 := hCI
  have hb : ∀ (v : ℤ) (B : ℕ), B ≤ Cb + N + 4 → -(B : ℤ) ≤ v → v ≤ B → ∀ (r : ℕ → ℤ) (d : ℕ),
      AllBnd W r → AllBnd W (Function.update r d v) :=
    fun v B hB h1 h2 r d => StepsOK.val' W r d v B (by omega) h1 h2
  have hc01 : (0 : ℤ) ≤ (if c m.coinsRead then 1 else 0) ∧ (if c m.coinsRead then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  refine ⟨_, Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.skip _)))))), ?_, ?_⟩
  · intro h; exact hb _ 1 (by omega) (by omega) (by omega) _ _ h
  · intro h; exact hb _ 1 (by omega) (by norm_num) (by norm_num) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    exact hb _ 2 (by omega) (by simp; omega) (by simp; omega) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    exact hb _ 2 (by omega) (by simp; omega) (by simp; omega) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    refine hb _ (Cb + N) (by omega) ?_ ?_ _ _ h <;> simp [vP, hP'] <;> omega
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    refine hb _ (N + 1) (by omega) ?_ ?_ _ _ h <;> simp [vP, vCI, hCI'] <;> omega
  · set A := Cb + (N - (k + 1)) with hAd
    have hfin : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 41 → a ≠ 47 → a ≠ A →
        (opApply c (.add vCI vCI 1) (opApply c (.add vP vP 1) (opApply c (.store vP 0)
          (opApply c (.add 0 0 1) (opApply c (.const 1 1) (opApply c (.coin 0) m)))))).reg a = m.reg a := by
      intro a h0 h1 h41 h47 hA
      simp [opApply, MS.set, Function.update_apply, vP, vCI, h0, h1, h41, h47, hP', hA]
    have hA0 : A ≠ 0 := by omega
    have hA1 : A ≠ 1 := by omega
    have hA41 : A ≠ 41 := by omega
    have hA47 : A ≠ 47 := by omega
    have hA46 : A ≠ 46 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [opApply, MS.set]; omega
    · rw [hfin vNC (by simp [vNC]) (by simp [vNC]) (by simp [vNC]) (by simp [vNC]) (by simp [vNC]; omega), hNC]
    · simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hCI', hA47.symm]
      omega
    · simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hA41.symm]
      omega
    · intro i hi
      by_cases hiA : i < N - (k + 1)
      · rw [hfin (Cb + i) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hcells i hiA
      · have hiA' : Cb + i = A := by omega
        rw [hiA']
        simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hA0, hA1, hA41, hA47, coinCode]
        have : m.coinsRead = i := by omega
        subst this
        split_ifs <;> norm_num
    · intro a h16 hP1 hC1 ha
      rw [hfin a (by omega) (by omega) (by simpa [vP] using hP1) (by simpa [vCI] using hC1) (by omega)]
      exact hfr a h16 hP1 hC1 (by omega)
  · simp only [opApply, MS.set]; omega
theorem coinLoop_cht {W : ℕ} (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (hCb : 50 ≤ Cb)
    (hW : Cb + N + 4 < 2 ^ W) :
    CHT W c coinLoop (CInv c N Cb r0 N) (CInv c N Cb r0 0) (N * (6 + 2) + 2) :=
  CHT.loop (CInv c N Cb r0)
    (fun j r ⟨_, _, hNC, hCI, _⟩ => by simp only [vCI, vNC] at hNC hCI ⊢; rw [hNC, hCI]; omega)
    (fun k j r ⟨hk, _, hNC, hCI, _⟩ => by simp only [vCI, vNC] at hNC hCI ⊢; rw [hNC, hCI]; omega)
    (fun k => coinBody_cht c N Cb r0 hCb hW k) N
end TM2RAM


end T15RAp10

section T15RAp11
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def hornerSt (cs : List ℕ) : St :=
  sq (cs.map fun a : ℕ => St.asg vV2 (.add (.mul (.v vV2) (.v vX)) (.c ((a : ℕ) : ℤ))))
def hfold (x : ℕ) (v0 : ℕ) (cs : List ℕ) : ℕ := cs.foldl (fun v a => v * x + a) v0
theorem hfold_le (x : ℕ) : ∀ (cs : List ℕ) (v0 : ℕ),
    hfold x v0 cs ≤ (v0 + cs.sum) * (x + 1) ^ cs.length
  | [], v0 => by simp [hfold]
  | a :: cs, v0 => by
    have ih := hfold_le x cs (v0 * x + a)
    simp only [hfold, List.foldl_cons] at ih ⊢
    calc _ ≤ (v0 * x + a + cs.sum) * (x + 1) ^ cs.length := ih
      _ ≤ (v0 + (a :: cs).sum) * (x + 1) * (x + 1) ^ cs.length := by
          apply Nat.mul_le_mul_right; simp only [List.sum_cons]
          have : (v0 + (a + cs.sum)) * (x + 1) = v0 * x + a + cs.sum + (v0 + a * x + cs.sum * x) := by ring
          omega
      _ = _ := by simp [pow_succ]; ring
theorem hfold_range (x : ℕ) (f : ℕ → ℕ) : ∀ (n v0 : ℕ),
    hfold x v0 ((List.range n).reverse.map f) = v0 * x ^ n + ∑ i ∈ Finset.range n, f i * x ^ i
  | 0, v0 => by simp [hfold]
  | n + 1, v0 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    simp only [hfold, List.foldl_cons] at *
    have := hfold_range x f n (v0 * x + f n)
    simp only [hfold] at this
    rw [this, Finset.sum_range_succ]; ring
def rcs (r : Polynomial ℕ) : List ℕ := (List.range (r.natDegree + 1)).reverse.map r.coeff
theorem hfold_rcs (r : Polynomial ℕ) (x : ℕ) : hfold x 0 (rcs r) = r.eval x := by
  rw [rcs, hfold_range, Polynomial.eval_eq_sum_range]; simp
def rBound (r : Polynomial ℕ) (B : ℕ) : ℕ := (rcs r).sum * (B + 1) ^ (r.natDegree + 1)
theorem eval_le_rBound (r : Polynomial ℕ) (x : ℕ) : r.eval x ≤ rBound r x := by
  have := hfold_le x (rcs r) 0
  rw [hfold_rcs] at this
  simpa [rBound, rcs] using this
theorem horner_wp {W : ℕ} (x : ℕ) : ∀ (cs : List ℕ) (v0 : ℕ) (σ : ℕ → ℤ) (Q : (ℕ → ℤ) → Prop),
    σ vX = x → σ vV2 = v0 → (v0 + cs.sum) * (x + 1) ^ cs.length < 2 ^ W →
    (∀ σ', σ' vV2 = ((hfold x v0 cs : ℕ) : ℤ) → (∀ a, a ≠ vV2 → σ' a = σ a) → Q σ') →
    wp W (hornerSt cs) Q σ
  | [], v0, σ, Q, _, hV, _, hQ => by
    simp only [hornerSt, List.map_nil, sq, List.foldr_nil, wp]
    exact hQ σ (by simp [hfold, hV]) (fun _ _ => rfl)
  | a :: cs, v0, σ, Q, hX, hV, hW, hQ => by
    simp only [hornerSt, List.map_cons, sq, List.foldr_cons, wp]
    have hb : (v0 * x + a + cs.sum) * (x + 1) ^ cs.length ≤ (v0 + (a :: cs).sum) * (x + 1) ^ (a :: cs).length := by
      simp only [List.sum_cons, List.length_cons, pow_succ]
      have : v0 * x + a + cs.sum ≤ (v0 + (a + cs.sum)) * (x + 1) := by
        have : (v0 + (a + cs.sum)) * (x + 1) = v0 * x + a + cs.sum + (v0 + a * x + cs.sum * x) := by ring
        omega
      calc _ ≤ (v0 + (a + cs.sum)) * (x + 1) * (x + 1) ^ cs.length := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have h1 : 1 ≤ (x + 1) ^ cs.length := Nat.one_le_pow _ _ (by omega)
    have hvx : v0 * x + a ≤ (v0 * x + a + cs.sum) * (x + 1) ^ cs.length :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ h1)
    have hvx' : v0 * x ≤ v0 * x + a := by omega
    simp only [Ex.ok, Ex.eval, hX, hV]
    refine ⟨by simp [vV2], ⟨⟨⟨by simp [vV2], by simp [vX], ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · have : ((v0 : ℤ) * (x : ℤ)).natAbs = v0 * x := by rw [← Nat.cast_mul, Int.natAbs_natCast]
      rw [this]; omega
    · simp only [Int.natAbs_natCast]; omega
    · have : ((v0 : ℤ) * (x : ℤ) + (a : ℤ)).natAbs = v0 * x + a := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast]
      rw [this]; omega
    · refine horner_wp x cs (v0 * x + a) _ Q ?_ ?_ (by omega) (fun σ' h1 h2 => hQ σ' h1 (fun b hb => ?_))
      · rw [Function.update_of_ne (by simp [vX, vV2])]; exact hX
      · rw [Function.update_self]; push_cast; ring
      · rw [h2 b hb, Function.update_of_ne hb]
theorem length_encList_eq (I : List ℤ) :
    (encList encIntBin I).length = 2 * bitSize I + I.length := by
  induction I with
  | nil => simp [bitSize]
  | cons z I ih =>
    rw [length_encList_cons]; simp only [bitSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega
theorem frame_eq_WD (w : List Bool) : frame w = WD true w ++ WD false [false] := by
  simp [frame, WD]
theorem length_rcs (r : Polynomial ℕ) : (rcs r).length = r.natDegree + 1 := by simp [rcs]
def bsEx : Ex := .div (.sub (.div (.sub (.sub (.v vP) (.v vIW)) (.c 2)) (.c 2)) (.v 16)) (.c 2)
def S1b (r : Polynomial ℕ) : St :=
  .seq (emitS false (.c 1)) (.seq (.asg vX bsEx) (.seq (.asg vV2 (.c 0))
    (.seq (hornerSt (rcs r)) (.seq (.asg vNC (.v vV2)) (.asg vCI (.c 1))))))
def S1 (VB : ℕ) (r : Polynomial ℕ) : St := .seq (encSt true VB) (S1b r)
def Mid (I : List ℤ) (IW N : ℕ) (σ : ℕ → ℤ) : Prop :=
  WS IW (frame (encList encIntBin I)) σ ∧ σ vNC = N ∧ σ vCI = 1
theorem dok_hornerSt (cs : List ℕ) : (hornerSt cs).dok = true := by
  unfold hornerSt
  apply dok_sq
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨a, _, rfl⟩ := hs
  rfl
theorem dok_S1b (r : Polynomial ℕ) : (S1b r).dok = true := by
  simp only [S1b, St.dok, dok_hornerSt, Bool.and_true, Bool.true_and]
  decide
theorem S1_sht {W : ℕ} (VB : ℕ) (r : Polynomial ℕ) (I : List ℤ) (hVB : 50 ≤ VB)
    (hWe : inBase I.length + I.length + VB + 8 + 2 * (encList encIntBin I).length +
      2 ^ (bitSize I + 1) < 2 ^ W)
    (hWr : rBound r (bitSize I) < 2 ^ W) :
    SHT W (S1 VB r) (PreE I (inBase I.length))
      (Mid I (inBase I.length + I.length + VB) (r.eval (bitSize I)))
      (encCost true VB (bitSize I) I.length + (S1b r).cost) := by
  set IW := inBase I.length + I.length + VB with hIW
  set n := (encList encIntBin I).length with hn
  set bs := bitSize I with hbs
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have hn2 : n = 2 * bs + I.length := length_encList_eq I
  have hpos := Nat.one_le_two_pow (n := bs + 1)
  refine (encSt_sht (W := W) true I (inBase I.length) VB (by omega) hWe).seq
    (SHT.of_wp (dok_S1b r) (fun σ ⟨σ0, hP0, hE⟩ => ?_) le_rfl)
  obtain ⟨m', hm', _, hWS, hag⟩ := hE
  have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
  rw [htk] at hWS
  have h16 : σ 16 = I.length := by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA]) (by simp [vIW])]
    exact hP0.1
  have hlenWD : (WD true (encList encIntBin I)).length = 2 * n := by simp [WD]; omega
  simp only [S1b, wp]
  refine emitS_wp false (.c 1) false hWS (by omega) (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have h16' : σ1 16 = I.length := by rw [h1' 16 (by omega) (by simp [vP]), h16]
  obtain ⟨g1, g2, g3, g4, g5⟩ := h1
  have hlen1 : (WD true (encList encIntBin I) ++ WD false [false]).length = 2 * n + 1 := by
    rw [List.length_append, hlenWD]; simp [WD]
  rw [hlen1] at g2 g5
  have hv : σ1 vP - σ1 vIW - 2 = 2 * (n : ℤ) := by rw [g1, g2]; push_cast; ring
  have hbsE : Ex.eval σ1 bsEx = bs := by
    simp only [bsEx, Ex.eval, hv, h16']; omega
  have hokE : bsEx.ok W σ1 := by
    simp only [bsEx, Ex.ok, Ex.eval, h16', g1, g2]
    constructorm* _ ∧ _
    all_goals first | (simp [vP, vIW]; done) | (show 2 < 2 ^ W; omega) | (push_cast; omega) | omega
  refine ⟨by simp [vX], hokE, ?_⟩
  rw [hbsE]
  refine ⟨by simp [vV2], by show 0 < 2 ^ W; omega, ?_⟩
  refine horner_wp (W := W) bs (rcs r) 0 _ _ (by rw [Function.update_of_ne (by simp [vV2, vX])]; simp)
    (by simp [Ex.eval]) (by rw [length_rcs]; simpa [rBound] using hWr) (fun σ2 h2 h2' => ?_)
  rw [hfold_rcs] at h2
  have hev := eval_le_rBound r bs
  simp only [wp, Ex.ok, Ex.eval, h2]
  refine ⟨by simp [vNC], by simp [vV2], by simp [vCI], by show 1 < 2 ^ W; omega, ?_, ?_, ?_⟩
  · rw [frame_eq_WD]
    have hW1 : WS IW (WD true (encList encIntBin I) ++ WD false [false]) σ2 := by
      have hupd : ∀ a, a ≠ vV2 → a ≠ vX → σ2 a = σ1 a := fun a ha hb => by
        rw [h2' a ha, Function.update_of_ne ha, Function.update_of_ne hb]
      refine ⟨by rw [hupd vIW (by simp [vIW, vV2]) (by simp [vIW, vX]), g1], ?_, ?_, ?_, ?_⟩
      · rw [hupd vP (by simp [vP, vV2]) (by simp [vP, vX]), g2, hlen1]
      · rw [hupd IW (by simp [vV2]; omega) (by simp [vX]; omega), g3]
      · intro j hj; rw [hupd _ (by simp [vV2]; omega) (by simp [vX]; omega), g4 j hj]
      · intro a ha; rw [hlen1] at ha
        rw [hupd a (by simp [vV2]; omega) (by simp [vX]; omega), g5 a ha]
    exact WS_upd (WS_upd hW1 vNC _ (by simp [vNC]; omega) (by simp [vNC, vIW]) (by simp [vNC, vP]))
      vCI _ (by simp [vCI]; omega) (by simp [vCI, vIW]) (by simp [vCI, vP])
  · simp [vNC, vCI]
  · simp
end TM2RAM


end T15RAp11

section T15RAp12
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def Pre2 (w : List Bool) (IW : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ vIW = IW ∧ σ vP = ((IW + 1 + w.length : ℕ) : ℤ) ∧ WS0 IW w σ
section rand
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def S2 (c d : ℕ) : St := .seq encFin (simTail e tm c d)
theorem S2_sht {W : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ) (hIW : 102 + 2 * k ≤ IW)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hWt : 4 * 2 ^ tailE k c d w.length IW + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (S2 e tm c d) (Pre2 w IW) (PostB W out) (encFin.cost + tailCost e tm c d w.length IW) := by
  have H3 := simTail_sht (W := W) e tm c d w IW out (fun _ => True) hIW hcomp ht hWt
  have hE : IW + w.length ≤ tailE k c d w.length IW := by unfold tailE; omega
  have hE2 : tailE k c d w.length IW < 2 ^ tailE k c d w.length IW := Nat.lt_two_pow_self
  refine SHT.seq (SHT.of_wp rfl (fun σ ⟨w1, w2, w3⟩ => ?_) le_rfl) H3
  have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
  simp only [encFin, wp, Ex.ok, Ex.eval, hv]
  refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
    ?_, ?_, ?_, trivial⟩
  · simp
  · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
  · obtain ⟨z1, z2, z3⟩ := w3
    refine ⟨?_, wordAt_upd z2 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z1
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z3 a ha
noncomputable def mainCodeR (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) : Code :=
  .seq (.seq prologue (.seq (Code.ofList xferB) (S1 VB r).code))
    (.seq coinLoop (.seq (S2 e tm c d).code emit))
end rand
theorem xfer_ht (W : ℕ) (x : List ℤ) : HT W (Code.ofList xferB) (ProDone x) (PreE x (inBase x.length)) 3 := by
  apply HT.of_forall
  rintro r0 ⟨h10, h11, h12, hin, hz⟩
  have hb := HT.ops W xferB r0 (by simp [xferB, HT.isDet, isBasic])
    (by simp only [xferB, stepsOK_cons, stepsOK_nil, and_true]
        exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
          StepsOK.auto W _ _ (by simp)⟩)
  refine hb.post ?_
  rintro r rfl
  have hinB : inBase x.length = 16 * x.length + 64 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
  · intro j hj
    simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne]
    exact hin j hj
  · intro a ha
    simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne]
    exact hz a ha
theorem HT_of_SHT {W : ℕ} {S : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : SHT W S P Q T) :
    HT W S.code P (fun r => ∃ σ', Q σ' ∧ A16 σ' r) T := by
  apply HT.of_forall
  intro r0 hr0
  exact (h r0 hr0).pre (fun r e j _ => by rw [e])
theorem coin_phase {W : ℕ} (c : ℕ → Bool) (I : List ℤ) (IW N : ℕ) (hIW : 50 ≤ IW)
    (hW : IW + 1 + (frame (encList encIntBin I)).length + N + 4 < 2 ^ W) :
    CHT W c coinLoop (fun j r => j = 0 ∧ ∃ σ', Mid I IW N σ' ∧ A16 σ' r)
      (fun j r => j = N ∧ Pre2 (frame (encList encIntBin I) ++ List.ofFn (fun i : Fin N => c i)) IW r)
      (N * (6 + 2) + 2) := by
  rintro m0 ⟨hj, σ', ⟨⟨g1, g2, g3, g4, g5⟩, h3, h4⟩, hA⟩
  set u := frame (encList encIntBin I) with hu
  set Cb := IW + 1 + u.length with hCb
  have hr : ∀ a, 16 ≤ a → m0.reg a = σ' a := fun a ha => (hA a ha).symm
  have hI : CInv c N Cb m0.reg N m0.coinsRead m0.reg := by
    refine ⟨le_rfl, by omega, ?_, ?_, ?_, fun i hi => by omega, fun a _ _ _ _ => rfl⟩
    · rw [hr vNC (by simp [vNC]), h3]
    · rw [hr vCI (by simp [vCI]), h4]; simp
    · rw [hr vP (by simp [vP]), g2]; simp [hCb]
  obtain ⟨m1, ex, ⟨_, hj1, _, _, hP1, hcells, hfr⟩, hc⟩ := coinLoop_cht c N Cb m0.reg (by omega) hW m0 hI
  refine ⟨m1, ex, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, hc⟩
  · rw [hfr vIW (by simp [vIW]) (by simp [vIW, vP]) (by simp [vIW, vCI]) (Or.inl (by simp [vIW]; omega)),
      hr vIW (by simp [vIW]), g1]
  · rw [hP1]; simp [hCb]; omega
  · rw [hfr IW (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inl (by omega)),
      hr IW (by omega), g3]
  · rw [wordAt_append]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hfr _ (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inl (by omega)),
        hr _ (by omega), g4 j hj]
    · simp only [List.length_ofFn] at hj
      rw [show IW + 1 + u.length + j = Cb + j by omega, hcells j (by omega)]
      simp only [List.getElem_ofFn]
      cases c j <;> rfl
  · intro a ha
    simp only [List.length_append, List.length_ofFn] at ha
    rw [hfr a (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inr (by omega)),
      hr a (by omega), g5 a (by omega)]
theorem emit_ht' (W : ℕ) (out : List ℤ) :
    HT W emit (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
  refine (emit_ht out W).pre ?_
  rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
  refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
  rw [← hA (B + 1 + i) (by omega), hbuf i hi]
section rand
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
theorem run_rand (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) (I : List ℤ) (cs : ℕ → Bool)
    (W T1 T2 : ℕ) (out : List ℤ) (B extra : ℕ) (q : Polynomial ℕ) (hVB : 50 ≤ VB)
    (hM : growL proPre (2 ^ (bitSize I + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize I + extra))
    (h1 : SHT W (S1 VB r) (PreE I (inBase I.length))
      (Mid I (inBase I.length + I.length + VB) (r.eval (bitSize I))) T1)
    (hWc : inBase I.length + I.length + VB + 1 + (frame (encList encIntBin I)).length +
      r.eval (bitSize I) + 4 < 2 ^ W)
    (h2 : SHT W (S2 e tm c d) (Pre2 (frame (encList encIntBin I) ++
      List.ofFn (fun i : Fin (r.eval (bitSize I)) => cs i)) (inBase I.length + I.length + VB))
      (PostB W out) T2)
    (hB : proCost I.length + (3 + T1) + (r.eval (bitSize I) * (6 + 2) + 2 + (T2 + emCost out.length)) ≤ B) :
    RunBounded ((mainCodeR e tm VB r c d).compile 0) noOracle cs I B q extra ∧
      outputAfter ((mainCodeR e tm VB r c d).compile 0) noOracle cs I B = out := by
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have C1 := CHT.of_HT (c := cs) ((prologue_any I W hM).seq ((xfer_ht W I).seq (HT_of_SHT h1))) 0
  have C2 := coin_phase (W := W) cs I (inBase I.length + I.length + VB) (r.eval (bitSize I)) (by omega) hWc
  have C3 := CHT.of_HT (c := cs) ((HT_of_SHT h2).seq (emit_ht' W out)) (r.eval (bitSize I))
  have Call := C1.seq (C2.seq C3)
  have hpre : InputAt I (initMS I).reg ∧ AbsLe (2 ^ (bitSize I + 8)) (initMS I).reg := by
    refine ⟨inputAt_init I, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd I)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', ex, ⟨_, hpost⟩, hcost⟩ := Call (initMS I) ⟨rfl, hpre⟩
  have hσW : bitSize I ≤ W := by
    have h2 : 2 ^ (bitSize I + 8) ≤ growL proPre (2 ^ (bitSize I + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize I + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS I).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top ex noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  unfold mainCodeR
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end rand
end TM2RAM


end T15RAp12

section T15RAp13
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
theorem rand_base (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) :
    ∃ (P : Program) (A D : ℕ), (∀ x, r.eval x ≤ A * (x + 1) ^ D) ∧
      ∀ (I : List ℤ) (cs : ℕ → Bool) (B extra : ℕ), A * (bitSize I + 1) ^ D ≤ B →
      RunBounded P noOracle cs I B (Polynomial.C A * (Polynomial.X + 1) ^ D) extra ∧
        outputAfter P noOracle cs I B = G (I, List.ofFn (fun i : Fin (r.eval (bitSize I)) => cs i)) := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hG
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((B + 8) * 2 ^ 55 + (17 * B + 66 + (2 * k + 102) + (6 * B + 1 + rBound r B) +
      2 * (k * (c * ((6 * B + 1 + rBound r B) + 1) ^ d + 2)) + c * ((6 * B + 1 + rBound r B) + 1) ^ d) +
      4 * B + ((6 * B + 1 + rBound r B) + 1) ^ d + c + m + rBound r B + 20) +
      (63 + 7 * B + (encCost true (2 * k + 102) B B + (S1b r).cost) + (rBound r B * 8 + 2) +
        (encFin.cost + tailCost e tm c d (6 * B + 1 + rBound r B) (17 * B + 64 + (2 * k + 102))) + 23 +
        6 * (c * ((6 * B + 1 + rBound r B) + 1) ^ d) + rBound r B)) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE, rBound]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨(mainCodeR e tm (2 * k + 102) r c d).compile 0, A, D, fun x => ?_,
    fun I cs B extra hB => ?_⟩
  · have := hAD x 0
    rw [eval_CX] at this
    have := eval_le_rBound r x
    simp only [add_zero] at *
    omega
  set bs := bitSize I with hbs
  set n := (encList encIntBin I).length with hn
  set L := I.length with hLd
  set N := r.eval bs with hN
  set coins := List.ofFn (fun i : Fin N => cs i) with hcoins
  set w := frame (encList encIntBin I) ++ coins with hw
  have hwP : w = encPair (encList encIntBin) encBits (I, coins) := rfl
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hNr : N ≤ rBound r bs := eval_le_rBound r bs
  have hinB : inBase L = 16 * L + 64 := rfl
  have hwl : w.length = 2 * n + 1 + N := by
    simp only [hw, List.length_append, TM2RAM.length_frame, hcoins, List.length_ofFn]; omega
  set nb := 6 * bs + 1 + rBound r bs with hnb
  have hwnb : w.length ≤ nb := by omega
  set W := (bs + 8) * 2 ^ 55 + (17 * bs + 66 + (2 * k + 102) + nb +
      2 * (k * (c * (nb + 1) ^ d + 2)) + c * (nb + 1) ^ d) +
      4 * bs + (nb + 1) ^ d + c + m + rBound r bs + 20 with hWd
  have hA1 := hAD bs extra
  have hA0 := hAD bs 0
  rw [eval_CX] at hA1 hA0
  simp only [add_zero] at hA0
  rw [← hnb] at hA0 hA1
  have hcomp : tm.Computes w (encList encIntBin (G (I, coins))) := (htm (I, coins)).1
  have hrt : tm.RunsInTime w (t w.length) := (htm (I, coins)).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd w.length
  have ht' : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none :=
    ⟨t w.length, htn, hhalt⟩
  have hpow : (w.length + 1) ^ d ≤ (nb + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (w.length + 1) ^ d ≤ c * (nb + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (G (I, coins))).length ≤ c * (w.length + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t w.length) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t w.length)).2 htn
  have hE : tailE k c d w.length (inBase L + L + (2 * k + 102)) ≤ 17 * bs + 66 + (2 * k + 102) + nb +
      2 * (k * (c * (nb + 1) ^ d + 2)) + c * (nb + 1) ^ d := by
    unfold tailE
    have : k * (c * (w.length + 1) ^ d + 2) ≤ k * (c * (nb + 1) ^ d + 2) := by gcongr
    omega
  have hWe : inBase L + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (bs + 1) < 2 ^ W := by
    have a1 : inBase L + L + (2 * k + 102) + 8 + 2 * n < 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n) :=
      Nat.lt_two_pow_self
    have a2 : 2 ^ (bs + 1) < 2 ^ (bs + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have a3 := pow_add_lt a1 a2
    have a4 : 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n + (bs + 2) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWr : rBound r bs < 2 ^ W := by
    have a1 : rBound r bs < 2 ^ rBound r bs := Nat.lt_two_pow_self
    have a2 : 2 ^ rBound r bs ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWc : inBase L + L + (2 * k + 102) + 1 + (frame (encList encIntBin I)).length + N + 4 < 2 ^ W := by
    rw [TM2RAM.length_frame]
    have a1 : inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4 <
        2 ^ (inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4) := Nat.lt_two_pow_self
    have a2 : 2 ^ (inBase L + L + (2 * k + 102) + 1 + (2 * n + 1) + N + 4) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWt : 4 * 2 ^ tailE k c d w.length (inBase L + L + (2 * k + 102)) +
      4 * tailE k c d w.length (inBase L + L + (2 * k + 102)) + 64 + (w.length + 1) ^ d + c + m < 2 ^ W := by
    set E := tailE k c d w.length (inBase L + L + (2 * k + 102))
    have b1 : E < 2 ^ E := Nat.lt_two_pow_self
    have b2 : 4 * 2 ^ E + 4 * E + 64 < 2 ^ (E + 7) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]; omega
    have b3 : (nb + 1) ^ d + c + m < 2 ^ ((nb + 1) ^ d + c + m) := Nat.lt_two_pow_self
    have b4 := pow_add_lt b2 b3
    have b5 : 2 ^ (E + 7 + ((nb + 1) ^ d + c + m) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : growL proPre (2 ^ (bs + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bs + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bs + 8) * 2 ^ 55 < W := by rw [hWd]; omega
    have c2 : 2 ^ ((bs + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hWq : W ≤ (Polynomial.C (A : ℕ) * (Polynomial.X + 1) ^ D).eval (bs + extra) := by
    rw [eval_CX]; exact le_trans (Nat.le_add_right W _) hA1
  have h1 := S1_sht (W := W) (2 * k + 102) r I (by omega) hWe hWr
  have h2 := S2_sht (W := W) e tm c d w (inBase L + L + (2 * k + 102)) (G (I, coins)) (by omega)
    hcomp ht' hWt
  refine run_rand e tm (2 * k + 102) r c d I cs W _ _ (G (I, coins)) B extra _ (by omega) hM hWq h1
    hWc h2 ?_
  have d1 := encCost_mono (fr := true) (VB := 2 * k + 102) (le_refl bs) hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hwnb
    (show inBase L + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (G (I, coins)).length
  have d4 := proCost_le L
  have d5 := length_le_encList (G (I, coins))
  show proCost L + (3 + (encCost true (2 * k + 102) bs L + (S1b r).cost)) +
    (N * (6 + 2) + 2 + (encFin.cost + tailCost e tm c d w.length (inBase L + L + (2 * k + 102)) +
      emCost (G (I, coins)).length)) ≤ B
  omega
theorem bridge_rand (G : List ℤ × List Bool → List ℤ)
    (hG : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin))
    (r : Polynomial ℕ) :
    ∃ (P : CongruencyTU.Program) (p q : Polynomial ℕ), (∀ x, r.eval x ≤ p.eval x) ∧
      ∀ (I : List ℤ) (c : ℕ → Bool),
        CongruencyTU.RunBounded P CongruencyTU.noOracle c I (p.eval (CongruencyTU.bitSize I)) q 0 ∧
        CongruencyTU.outputAfter P CongruencyTU.noOracle c I (p.eval (CongruencyTU.bitSize I)) =
          G (I, List.ofFn (fun i : Fin (r.eval (CongruencyTU.bitSize I)) => c i)) := by
  obtain ⟨P, A, D, hr, h⟩ := rand_base G hG r
  refine ⟨P, Polynomial.C A * (Polynomial.X + 1) ^ D, Polynomial.C A * (Polynomial.X + 1) ^ D,
    fun x => by rw [eval_CX]; exact hr x, fun I c => ?_⟩
  exact h I c _ 0 (by rw [eval_CX])
end TM2RAM


end T15RAp13

section T15RAp14
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
namespace RecGaussColoring.Main.T15R
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
def nOf (l : List ℤ) : ℕ := (l.headD 0).toNat
def wf (l : List ℤ) : Bool := decide (l.length = nOf l * nOf l + 1)
def nP (l : List ℤ) : ℕ := min (nOf l) l.length
def adjR (l : List ℤ) (n : ℕ) : List (List Bool) :=
  (List.range n).map fun i => (List.range n).map fun j => decide (l.getD (1 + i * n + j) 0 ≠ 0)
def getB (A : List (List Bool)) (i j : ℕ) : Bool := (A.getD i []).getD j false
def edgeR (A : List (List Bool)) (i j : ℕ) : Bool :=
  decide (i ≠ j) && (getB A i j || getB A j i)
def slotsR (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter fun j => decide (i < j)).map fun j => (i, j)
def mR (n : ℕ) : ℕ := (slotsR n).length
def yAt (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ := y.getD (sl.idxOf (i, j)) 0
def gramE (A : List (List Bool)) (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ :=
  if i = j then 1
  else if edgeR A i j = true then -1 / 2
  else if i < j then yAt sl y i j
  else if j < i then yAt sl y j i
  else 0
def shiftedRaw (n : ℕ) (A : List (List Bool)) (sl : List (ℕ × ℕ)) (y : List ℚ) : RawMat :=
  mk n fun i j => gramE A sl y i j + (if i = j then T15.eta n else 0)
def cutVecRaw (A : List (List Bool)) (sl : List (ℕ × ℕ)) (x : List ℚ) : List ℚ :=
  sl.map fun l => if edgeR A l.1 l.2 = true then 0 else 2 * getV x l.1 * getV x l.2
def initRadSqR (n : ℕ) : ℚ := 4 * (mR n : ℚ) + 4
def volRatioR (n : ℕ) : ℚ := initRadSqR n / T15.ballRad n ^ 2
def halvingsR (n : ℕ) : ℕ := mR n * (Nat.log 2 ⌈volRatioR n⌉₊ + 1)
def itersR (n : ℕ) : ℕ := (2 * mR n + 2) * halvingsR n
def precR (n : ℕ) : ℕ := 2 * itersR n + 16 + 5 * mR n
def bndR (n : ℕ) : ℕ := 64 * (n + 2) * (precR n + 2 * n + 12)
def LsR (n : ℕ) : ℕ := 2 ^ (precR n + 1) * ((n + 1) ^ 2 + 1)
def HsR (n : ℕ) : ℕ := 2 ^ (precR n + 1) * ((4 ^ (itersR n + 1) * (4 * mR n + 4) + 4) * (n + 1) ^ 2 + 1)
abbrev EStR := List ℚ × RawMat × Bool × List ℚ
def initER (n : ℕ) : EStR :=
  (mkV (mR n) fun _ => 0, mk (mR n) (fun i j => if i = j then initRadSqR n else 0), false, [])
def stepER (n : ℕ) (A : List (List Bool)) (sl : List (ℕ × ℕ)) (b p : ℕ) (st : EStR) : EStR :=
  if st.2.2.1 = true then st else
  match psdRaw b (shiftedRaw n A sl st.1) with
  | none => (st.1, st.2.1, true, st.1)
  | some x =>
    ((cutR p sl.length st.1 st.2.1 (cutVecRaw A sl x)).1.map (clip b),
      (cutR p sl.length st.1 st.2.1 (cutVecRaw A sl x)).2.map (List.map (clip b)), false, [])
def sdpStateR (n : ℕ) (A : List (List Bool)) : EStR :=
  (stepER n A (slotsR n) (bndR n) (precR n))^[itersR n] (initER n)
def sdpCoordsR (n : ℕ) (A : List (List Bool)) : List ℚ :=
  if (sdpStateR n A).2.2.1 = true then (sdpStateR n A).2.2.2 else mkV (mR n) fun _ => 0
def sdpOutRaw (n : ℕ) (A : List (List Bool)) : RawMat :=
  mk n fun i j => (1 / (1 + T15.eta n)) * getE (shiftedRaw n A (slotsR n) (sdpCoordsR n A)) i j
def ldlStep (b : ℕ) (st : RawMat × List (ℚ × List ℚ)) : RawMat × List (ℚ × List ℚ) :=
  if st.1.length = 0 then st else
  if 0 < getE st.1 0 0 then
    (mk (st.1.length - 1) (fun i j => clip b (getE st.1 (i + 1) (j + 1) -
        getE st.1 (i + 1) 0 * getE st.1 0 (j + 1) / getE st.1 0 0)),
      st.2 ++ [(getE st.1 0 0, mkV (st.1.length - 1) fun i => getE st.1 (i + 1) 0 / getE st.1 0 0)])
  else
    (mk (st.1.length - 1) (fun i j => getE st.1 (i + 1) (j + 1)),
      st.2 ++ [(0, mkV (st.1.length - 1) fun _ => 0)])
def ldlRaw (b : ℕ) (W : RawMat) : RawMat × List ℚ :=
  let fin := (ldlStep b)^[W.length] (mk W.length (fun i j => clip b (getE W i j)), [])
  (mk W.length (fun i k => if i < k then 0 else if i = k then 1 else
      getV (fin.2.getD k (0, [])).2 (i - k - 1)),
    mkV W.length fun k => (fin.2.getD k (0, [])).1)
def factorRaw (b : ℕ) (LD : RawMat × List ℚ) : RawMat :=
  mk LD.1.length fun i k =>
    (if getE LD.1 i k < 0 then -1 else 1) * sqrtLowR b (getE LD.1 i k ^ 2 * getV LD.2 k)
def thrStepR (c : ℚ) (n : ℕ) (s : ℚ × ℚ) : ℚ × ℚ :=
  if T15.thrTest c n ((s.1 + s.2) / 2) = true then ((s.1 + s.2) / 2, s.2) else (s.1, (s.1 + s.2) / 2)
def threshR (c : ℚ) (n : ℕ) : ℚ :=
  ((thrStepR c n)^[T15.thrSteps n] (0, (T15.thrRad n : ℚ))).1
def gaussVecR (n b : ℕ) (w : List Bool) (off : ℕ) : List ℚ :=
  mkV n fun k => SamplerPT.samplerW ((List.range b).map fun j => w.getD (off + k * b + j) false)
def pairsR (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)
def isMatchedR (M : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  M.any fun e => decide (e.1 = i) || decide (e.2 = i)
def getBV (v : List Bool) (i : ℕ) : Bool := v.getD i false
def greedyR (n : ℕ) (A : List (List Bool)) (sel : List Bool) : List (ℕ × ℕ) :=
  (pairsR n).foldl
    (fun M e =>
      if decide (e.1 < e.2) && getBV sel e.1 && getBV sel e.2 && edgeR A e.1 e.2 &&
          !isMatchedR M e.1 && !isMatchedR M e.2 then M ++ [e] else M) []
def kmsRaw (n : ℕ) (A : List (List Bool)) (sel : List Bool) : List Bool :=
  (List.range n).map fun i => getBV sel i && !isMatchedR (greedyR n A sel) i
def trialSetRaw (n : ℕ) (A : List (List Bool)) (M : RawMat) (t : ℚ) (b : ℕ) (w : List Bool)
    (off : ℕ) : List Bool :=
  kmsRaw n A ((List.range n).map fun i =>
    decide (t ≤ ((List.range n).map fun k => getE M i k * getV (gaussVecR n b w off) k).sum))
def countR (v : List Bool) : ℕ := v.count true
def trialsRaw (n : ℕ) (A : List (List Bool)) (M : RawMat) (t : ℚ) (w : List Bool) : List ℤ :=
  ((List.range (T15.numTrials n)).foldl
    (fun acc r =>
      if countR acc < countR (trialSetRaw n A M t (T15.sampBits n) w (r * T15.trialCoins n))
      then trialSetRaw n A M t (T15.sampBits n) w (r * T15.trialCoins n) else acc)
    (List.replicate n false)).map fun b => if b = true then 1 else 0
def algCoreRaw (c : ℚ) (n : ℕ) (A : List (List Bool)) (w : List Bool) : List ℤ :=
  trialsRaw n A (factorRaw (T15.sampBits n) (ldlRaw (bndR n) (sdpOutRaw n A))) (threshR c n) w
def algR (c : ℚ) (x : List ℤ × List Bool) : List ℤ :=
  if wf x.1 = true then algCoreRaw c (nP x.1) (adjR x.1 (nP x.1)) x.2 else []
end RecGaussColoring.Main.T15R


end T15RAp14

section T15RAp15
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Matrix
namespace RecGaussColoring.Main.T15R
namespace SDPEQ
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
theorem mem_slotsR {n : ℕ} {ij : ℕ × ℕ} : ij ∈ slotsR n ↔ ij.1 < n ∧ ij.2 < n ∧ ij.1 < ij.2 := by
  obtain ⟨i, j⟩ := ij
  simp only [slotsR, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
    exact ⟨ha, hb, hab⟩
  · rintro ⟨hi, hj, hij⟩
    exact ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩
theorem slotsR_nodup (n : ℕ) : (slotsR n).Nodup := by
  unfold slotsR
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine ((List.nodup_range).filter _).map ?_
    intro a b h; simpa using h
  · refine (List.nodup_range).imp ?_
    intro a b hab
    simp only [Function.onFun]
    rw [List.disjoint_left]
    intro x hx hy
    simp only [List.mem_map, List.mem_filter] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hy
    exact hab (congrArg Prod.fst h).symm
def pp {n : ℕ} (p : T15.Pair n) : ℕ × ℕ := (p.1.1.val, p.1.2.val)
theorem pp_inj {n : ℕ} : Function.Injective (pp : T15.Pair n → ℕ × ℕ) := by
  intro a b h
  simp only [pp, Prod.mk.injEq] at h
  apply Subtype.ext
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
def mkP {n : ℕ} (ij : ℕ × ℕ) (h : ij.1 < n ∧ ij.2 < n ∧ ij.1 < ij.2) : T15.Pair n :=
  ⟨(⟨ij.1, h.1⟩, ⟨ij.2, h.2.1⟩), h.2.2⟩
def es (n : ℕ) : List (T15.Pair n) := (slotsR n).pmap mkP (fun _ h => mem_slotsR.1 h)
theorem es_map_pp (n : ℕ) : (es n).map pp = slotsR n := by
  unfold es
  rw [List.map_pmap]
  exact List.pmap_eq_self.2 (fun _ _ => rfl)
theorem es_nodup (n : ℕ) : (es n).Nodup := by
  have h := slotsR_nodup n
  rw [← es_map_pp] at h
  exact h.of_map _
theorem es_mem {n : ℕ} (p : T15.Pair n) : p ∈ es n := by
  unfold es
  rw [List.mem_pmap]
  exact ⟨pp p, mem_slotsR.2 ⟨p.1.1.2, p.1.2.2, p.2⟩, rfl⟩
theorem es_length (n : ℕ) : (es n).length = mR n := by
  simp [es, mR]
theorem dimP_eq (n : ℕ) : T15.dimP n = mR n := by
  rw [T15.dimP, SPT.Cut.card_eq (es n) (es_nodup n) es_mem, es_length]
theorem slotsR_length (n : ℕ) : (slotsR n).length = (es n).length := by
  rw [← es_map_pp, List.length_map]
theorem getD_idxOf_map {α β γ : Type} [BEq β] [LawfulBEq β] (l : List α) (f : α → β)
    (hf : Function.Injective f) (y : α → γ) (d : γ) (a : α) (ha : a ∈ l) :
    (l.map y).getD ((l.map f).idxOf (f a)) d = y a := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hb : b = a
    · subst hb; simp
    · have hne : (f b == f a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hb (hf h)
      rw [hne]
      simp only [cond_false, List.getD_cons_succ]
      exact ih (by simpa [Ne.symm hb] using ha)
theorem yAt_es {n : ℕ} (y : T15.Pair n → ℚ) (p : T15.Pair n) :
    yAt (slotsR n) ((es n).map y) p.1.1.val p.1.2.val = y p := by
  unfold yAt
  rw [← es_map_pp]
  exact getD_idxOf_map (es n) pp pp_inj y 0 p (es_mem p)
section Graph
variable {n : ℕ} {adj : Fin n → Fin n → Bool} {A : List (List Bool)}
  (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩)
include hA
theorem edgeR_eq (i j : Fin n) : edgeR A i j = T15.edge adj i j := by
  simp [edgeR, T15.edge, hA, Fin.val_inj]
theorem gramE_eq (y : T15.Pair n → ℚ) (i j : Fin n) :
    gramE A (slotsR n) ((es n).map y) i j = T15.gram adj y i j := by
  unfold gramE T15.gram
  rw [edgeR_eq hA]
  by_cases h1 : i = j
  · subst h1; simp
  · have h1' : (i : ℕ) ≠ j := fun h => h1 (Fin.ext h)
    rw [if_neg h1', if_neg h1]
    by_cases h2 : T15.edge adj i j = true
    · simp [h2]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : i < j
      · have h3' : (i : ℕ) < j := h3
        rw [if_pos h3', dif_pos h3]; exact yAt_es y ⟨(i, j), h3⟩
      · have h3' : ¬ (i : ℕ) < j := h3
        rw [if_neg h3', dif_neg h3]
        have h4 : j < i := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm h1)
        rw [if_pos (show (j : ℕ) < i from h4), dif_pos h4]; exact yAt_es y ⟨(j, i), h4⟩
theorem cutVecRaw_eq (v : Fin n → ℚ) :
    cutVecRaw A (slotsR n) (List.ofFn v) = (es n).map (T15.cutVec adj v) := by
  rw [cutVecRaw, ← es_map_pp, List.map_map]
  apply List.map_congr_left
  intro p _
  have he := edgeR_eq hA p.1.1 p.1.2
  simp only [Function.comp_apply, pp, T15.cutVec, he]
  rw [SPT.PsdRef.getV_ofFn v _ p.1.1.2, SPT.PsdRef.getV_ofFn v _ p.1.2.2]
end Graph
theorem mk_eq_rawMat {n : ℕ} (g : ℕ → ℕ → ℚ) (M : Matrix (Fin n) (Fin n) ℚ)
    (h : ∀ i j : Fin n, g i j = M i j) : mk n g = rawMat M := by
  unfold mk rawMat
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  apply List.ext_getElem (by simp)
  intro j h3 h4
  simp only [List.length_map, List.length_range] at h1 h3
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, h1⟩ ⟨j, h3⟩
theorem getE_rawMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    getE (rawMat M) i j = M i j := by
  unfold getE rawMat; simp
theorem shiftedRaw_eq {n : ℕ} {adj : Fin n → Fin n → Bool} {A : List (List Bool)}
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩)
    (y : T15.Pair n → ℚ) :
    shiftedRaw n A (slotsR n) ((es n).map y) = rawMat (T15.shifted adj y) := by
  unfold shiftedRaw
  apply mk_eq_rawMat
  intro i j
  rw [gramE_eq hA]
  simp [T15.shifted, Matrix.add_apply, Matrix.one_apply, Fin.val_inj]
theorem mkV_eq_map {σ : Type} (l : List σ) (f : σ → ℚ) (g : ℕ → ℚ)
    (h : ∀ i (hi : i < l.length), g i = f l[i]) : mkV l.length g = l.map f := by
  apply List.ext_getElem (by simp [mkV])
  intro i h1 h2
  simp only [mkV, List.getElem_map, List.getElem_range]
  simp [mkV] at h1
  exact h i h1
theorem mk_eq_rmE {σ : Type} (l : List σ) (Q : Matrix σ σ ℚ) (g : ℕ → ℕ → ℚ)
    (h : ∀ i j (hi : i < l.length) (hj : j < l.length), g i j = Q l[i] l[j]) :
    mk l.length g = SPT.rmE l Q := by
  apply List.ext_getElem (by simp [mk, SPT.rmE])
  intro i h1 h2
  simp only [mk, SPT.rmE, List.getElem_map, List.getElem_range]
  simp [mk] at h1
  apply List.ext_getElem (by simp)
  intro j h3 h4
  simp at h3
  simp only [List.getElem_map, List.getElem_range]
  exact h i j h1 h3
def rS {n : ℕ} (st : T15.EState n) : EStR :=
  ((es n).map st.c, SPT.rmE (es n) st.Q, st.found.isSome,
    match st.found with
    | some y => (es n).map y
    | none => [])
theorem initRadSqR_eq (n : ℕ) : initRadSqR n = T15.initRadSq n := by
  unfold initRadSqR T15.initRadSq; rw [dimP_eq]
theorem volRatioR_eq (n : ℕ) : volRatioR n = T15.volRatio n := by
  unfold volRatioR T15.volRatio; rw [initRadSqR_eq]
theorem itersR_eq (n : ℕ) : itersR n = T15.iters n := by
  unfold itersR halvingsR T15.iters T15.halvings; rw [volRatioR_eq, dimP_eq]
theorem precR_eq (n : ℕ) : precR n = T15.prec n := by
  unfold precR T15.prec; rw [itersR_eq, dimP_eq]
theorem initER_eq (n : ℕ) : initER n = rS (T15.initE n) := by
  unfold initER rS T15.initE
  rw [← es_length]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
  · exact mkV_eq_map _ _ _ (fun i hi => by simp)
  · apply mk_eq_rmE
    intro i j hi hj
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hinj : (es n)[i] = (es n)[j] ↔ i = j := (List.Nodup.getElem_inj_iff (es_nodup n))
    by_cases hij : i = j
    · subst hij; simp [initRadSqR_eq]
    · rw [if_neg hij, if_neg (fun e => hij (hinj.1 e))]; simp
theorem map_clip {b : ℕ} {σ : Type} (l : List σ) (f : σ → ℚ) (h : ∀ x, SPT.small b (f x)) :
    (l.map f).map (clip b) = l.map f := by
  rw [List.map_map]; apply List.map_congr_left; intro x _; exact SPT.PsdRef.clip_of_small (h x)
theorem rmE_clip {b : ℕ} {σ : Type} (l : List σ) (Q : Matrix σ σ ℚ)
    (h : ∀ x y, SPT.small b (Q x y)) :
    (SPT.rmE l Q).map (List.map (clip b)) = SPT.rmE l Q := by
  unfold SPT.rmE; rw [List.map_map]; apply List.map_congr_left; intro x _
  simp only [Function.comp_apply]; rw [List.map_map]; apply List.map_congr_left; intro y _
  exact SPT.PsdRef.clip_of_small (h x y)
theorem stepER_eq {n : ℕ} {adj : Fin n → Fin n → Bool} {A : List (List Bool)}
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩)
    (b p : ℕ) (st : T15.EState n)
    (hT : SPT.TraceAll (SPT.small b) n (T15.shifted adj st.c))
    (hv : ∀ v, psdWitness n (T15.shifted adj st.c) = some v → ∀ i, SPT.small b (v i))
    (hc : ∀ l, SPT.small b ((T15.sdpStep adj p st).c l))
    (hQ : ∀ l l', SPT.small b ((T15.sdpStep adj p st).Q l l')) :
    stepER n A (slotsR n) b p (rS st) = rS (T15.sdpStep adj p st) := by
  obtain ⟨c, Q, found⟩ := st
  cases found with
  | some y =>
    simp [stepER, rS, T15.sdpStep]
  | none =>
    have hP := SPT.psdRaw_rawMat b n _ hT hv
    simp only at hP hc hQ
    unfold stepER
    simp only [rS, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [shiftedRaw_eq hA, hP]
    rcases hw : psdWitness n (T15.shifted adj c) with _ | v
    · simp [T15.sdpStep, hw]
    · have hstep : T15.sdpStep adj p ⟨c, Q, none⟩ =
          ⟨(cutUpdate p c Q (T15.cutVec adj v)).1, (cutUpdate p c Q (T15.cutVec adj v)).2, none⟩ := by
        simp [T15.sdpStep, hw]
      rw [hstep] at hc hQ ⊢
      simp only [Option.map_some]
      rw [cutVecRaw_eq hA, slotsR_length, SPT.cutR_eq (es n) (es_nodup n) es_mem]
      simp only [Option.isSome_none]
      rw [map_clip _ _ hc, rmE_clip _ _ hQ]
end SDPEQ
end RecGaussColoring.Main.T15R
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Matrix
namespace RecGaussColoring.Main.T15R
namespace SDPEQ
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
open SPT.Bnd
section Inv
variable {n : ℕ} (adj : Fin n → Fin n → Bool)
lemma step_cases (p : ℕ) (st : T15.EState n) : ∃ a,
    (T15.sdpStep adj p st).c = (cutUpdate p st.c st.Q a).1 ∧
    (T15.sdpStep adj p st).Q = (cutUpdate p st.c st.Q a).2 ∧
    ((T15.sdpStep adj p st).found = st.found ∨ (T15.sdpStep adj p st).found = some st.c) := by
  have h0 : ∀ (c : T15.Pair n → ℚ) (Q : Matrix (T15.Pair n) (T15.Pair n) ℚ),
      cutUpdate p c Q 0 = (c, Q) := fun c Q => cutUpdate_triv p c Q 0 (by simp)
  obtain ⟨c, Q, found⟩ := st
  cases found with
  | some y => exact ⟨0, by simp [T15.sdpStep, h0], by simp [T15.sdpStep, h0], Or.inl rfl⟩
  | none =>
    rcases hw : psdWitness n (T15.shifted adj c) with _ | x
    · exact ⟨0, by simp [T15.sdpStep, hw, h0], by simp [T15.sdpStep, hw, h0],
        Or.inr (by simp [T15.sdpStep, hw])⟩
    · exact ⟨T15.cutVec adj x, by simp [T15.sdpStep, hw], by simp [T15.sdpStep, hw],
        Or.inl (by simp [T15.sdpStep, hw])⟩
lemma initRadSq_ge : (1 : ℚ) ≤ T15.initRadSq n := by
  unfold T15.initRadSq
  have : (0 : ℚ) ≤ (T15.dimP n : ℚ) := by positivity
  linarith
theorem inv_all (hN2 : 2 ≤ T15.dimP n) (T p : ℕ) (hp : p = 2 * T + 16 + 5 * T15.dimP n) :
    ∀ t, t ≤ T →
    ((T15.sdpStep adj p)^[t] (T15.initE n)).Qᵀ = ((T15.sdpStep adj p)^[t] (T15.initE n)).Q ∧
    (∀ x : T15.Pair n → ℝ, (T15.initRadSq n : ℝ) / 4 ^ t * (x ⬝ᵥ x) ≤
      x ⬝ᵥ castM ((T15.sdpStep adj p)^[t] (T15.initE n)).Q *ᵥ x) ∧
    (∀ i, |((T15.sdpStep adj p)^[t] (T15.initE n)).c i| ≤ 4 ^ t * T15.initRadSq n) ∧
    (∀ i, ((T15.sdpStep adj p)^[t] (T15.initE n)).Q i i ≤ 4 ^ t * T15.initRadSq n) ∧
    (∀ y, ((T15.sdpStep adj p)^[t] (T15.initE n)).found = some y →
      ∀ i, |y i| ≤ 4 ^ t * T15.initRadSq n ∧ y i * 2 ^ p ∈ ZR) ∧
    (∀ i, ((T15.sdpStep adj p)^[t] (T15.initE n)).c i * 2 ^ p ∈ ZR) ∧
    (∀ i j, ((T15.sdpStep adj p)^[t] (T15.initE n)).Q i j * 2 ^ p ∈ ZR) := by
  have hR1 := initRadSq_ge (n := n)
  have hR0 : (0 : ℚ) ≤ T15.initRadSq n := by linarith
  have hRint : T15.initRadSq n * 2 ^ p ∈ ZR := by
    rw [Subring.mem_bot]
    exact ⟨(4 * (T15.dimP n : ℤ) + 4) * 2 ^ p, by simp [T15.initRadSq]⟩
  intro t
  induction t with
  | zero =>
    intro _
    simp only [Function.iterate_zero, id, T15.initE, pow_zero, one_mul, div_one]
    refine ⟨by simp, ?_, fun i => by simp [hR0], fun i => by simp [hR0], fun y hy => by simp at hy,
      fun i => by simp, fun i j => ?_⟩
    · intro x
      have : castM (T15.initRadSq n • (1 : Matrix (T15.Pair n) (T15.Pair n) ℚ)) =
          (T15.initRadSq n : ℝ) • (1 : Matrix (T15.Pair n) (T15.Pair n) ℝ) := by
        ext i j; simp [castM, Matrix.one_apply]; split_ifs <;> simp
      rw [this]; simp [smul_mulVec, one_mulVec, dotProduct_smul]
    · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · simpa using hRint
      · simp
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    set st := (T15.sdpStep adj p)^[t] (T15.initE n) with hst
    obtain ⟨a, hca, hQa, hba⟩ := step_cases adj p st
    rw [hca, hQa]
    have hN : Fintype.card (T15.Pair n) = T15.dimP n := rfl
    have hA := prec_ok (T15.dimP n) T t (by omega) (by omega) (R2 := (T15.initRadSq n : ℝ))
      (by exact_mod_cast hR1)
    rw [← hp] at hA
    have hA' : (Fintype.card (T15.Pair n) : ℝ) * (1 / 2 ^ p) ≤
        (slack (Fintype.card (T15.Pair n)) : ℝ) * ((T15.initRadSq n : ℝ) / 4 ^ t / 4) := by
      rw [hN]; simpa [slack] using hA
    obtain ⟨g1, g2⟩ := cut_lower p st.c st.Q a (by rw [hN]; exact hN2) h1
      (ℓ := (T15.initRadSq n : ℝ) / 4 ^ t) (by positivity) h2 hA'
    have hpsd : ∀ x : T15.Pair n → ℚ, 0 ≤ x ⬝ᵥ st.Q *ᵥ x :=
      psd_of_lower st.Q (by positivity) h2
    have hB1 : (1 : ℚ) ≤ 4 ^ t * T15.initRadSq n := by
      have : (1 : ℚ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
      nlinarith
    obtain ⟨m1, m2⟩ := cut_mag p st.c st.Q a (by rw [hN]; exact hN2) h1 hpsd hB1 h3 h4
    obtain ⟨i1, i2⟩ := cut_int p st.c st.Q a h6 h7
    have e4 : (4 : ℚ) ^ (t + 1) * T15.initRadSq n = 4 * (4 ^ t * T15.initRadSq n) := by ring
    have hmono : 4 ^ t * T15.initRadSq n ≤ (4 : ℚ) ^ (t + 1) * T15.initRadSq n := by
      rw [e4]; linarith
    refine ⟨g1, fun x => ?_, fun i => by rw [e4]; exact m1 i, fun i => by rw [e4]; exact m2 i,
      ?_, i1, i2⟩
    · have := g2 x
      rw [pow_succ, ← div_div]; exact this
    · rcases hba with hb | hb <;> rw [hb] <;> intro y hy i
      · exact ⟨((h5 y hy i).1).trans hmono, (h5 y hy i).2⟩
      · cases hy; exact ⟨(h3 i).trans hmono, h6 i⟩
end Inv
lemma psd2 (adj : Fin 2 → Fin 2 → Bool) : psdWitness 2 (T15.shifted adj 0) = none := by
  have e : T15.edge adj 1 0 = T15.edge adj 0 1 := by simp [T15.edge, Bool.or_comm]
  cases h : T15.edge adj 0 1 <;>
    simp [psdWitness, T15.shifted, T15.gram, T15.eta, e, h, Matrix.one_apply] <;> norm_num
lemma iter2 (adj : Fin 2 → Fin 2 → Bool) (p : ℕ) : ∀ t,
    ((T15.sdpStep adj p)^[t] (T15.initE 2)).c = 0 ∧
    ((T15.sdpStep adj p)^[t] (T15.initE 2)).Q = T15.initRadSq 2 • 1 ∧
    (((T15.sdpStep adj p)^[t] (T15.initE 2)).found = none ∨
      ((T15.sdpStep adj p)^[t] (T15.initE 2)).found = some 0) := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, Or.inl rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    set st := (T15.sdpStep adj p)^[t] (T15.initE 2)
    obtain ⟨c, Q, found⟩ := st
    obtain ⟨hc, hQ, hf⟩ := ih
    simp only at hc hQ hf
    subst hc hQ
    rcases hf with hf | hf <;> subst hf
    · simp [T15.sdpStep, psd2]
    · simp [T15.sdpStep]
end SDPEQ
end RecGaussColoring.Main.T15R
namespace RecGaussColoring.Main.T15R
namespace SDPEQ
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
open SPT.Bnd
def Good {n : ℕ} (t p : ℕ) (st : T15.EState n) : Prop :=
  (∀ l, |st.c l| ≤ 4 ^ t * T15.initRadSq n ∧ st.c l * 2 ^ p ∈ ZR) ∧
  (∀ l l', |st.Q l l'| ≤ 4 ^ t * T15.initRadSq n ∧ st.Q l l' * 2 ^ p ∈ ZR) ∧
  (∀ y, st.found = some y → ∀ l, |y l| ≤ 4 ^ t * T15.initRadSq n ∧ y l * 2 ^ p ∈ ZR)
lemma dimP_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ T15.dimP n := by
  have h1 : (0 : ℕ) < 1 := by omega
  let a : T15.Pair n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  let b : T15.Pair n := ⟨(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def]⟩
  have hab : a ≠ b := by
    intro h; have := congrArg (fun l : T15.Pair n => (l.1.2 : ℕ)) h; simp [a, b] at this
  exact Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
lemma initRadSq_int (n p : ℕ) : T15.initRadSq n * 2 ^ p ∈ ZR := by
  rw [Subring.mem_bot]
  exact ⟨(4 * (T15.dimP n : ℤ) + 4) * 2 ^ p, by simp [T15.initRadSq]⟩
theorem good_all {n : ℕ} (adj : Fin n → Fin n → Bool) (t : ℕ) (ht : t ≤ T15.iters n) :
    Good t (T15.prec n) ((T15.sdpStep adj (T15.prec n))^[t] (T15.initE n)) := by
  have hR1 := initRadSq_ge (n := n)
  rcases lt_or_ge 2 n with h3 | h2
  · have hN2 := dimP_ge_two (n := n) (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv_all adj hN2 (T15.iters n) (T15.prec n) rfl t ht
    have h0 : (0 : ℝ) ≤ (T15.initRadSq n : ℝ) / 4 ^ t := by
      have : (0 : ℝ) ≤ (T15.initRadSq n : ℝ) := by exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
      positivity
    exact ⟨fun l => ⟨h3 l, h6 l⟩,
      fun l l' => ⟨abs_offdiag _ h1 (psd_of_lower _ h0 h2) h4 l l', h7 l l'⟩, h5⟩
  · rcases (by omega : n ≤ 1 ∨ n = 2) with h1 | rfl
    · have hE : IsEmpty (T15.Pair n) := ⟨fun p => by
        have h := p.2; have h' := p.1.2.2; rw [Fin.lt_def] at h; omega⟩
      exact ⟨fun l => hE.elim l, fun l => hE.elim l, fun _ _ l => hE.elim l⟩
    · obtain ⟨hc, hQ, hf⟩ := iter2 adj (T15.prec 2) t
      have hR0 : (0 : ℚ) ≤ T15.initRadSq 2 := by linarith
      have h4 : (1 : ℚ) ≤ 4 ^ t := one_le_pow₀ (by norm_num)
      have hle : T15.initRadSq 2 ≤ 4 ^ t * T15.initRadSq 2 := by nlinarith
      refine ⟨fun l => by rw [hc]; simp [hR0],
        fun l l' => ?_, fun y hy l => ?_⟩
      · rw [hQ]
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs
        · simp only [mul_one]
          exact ⟨by rw [abs_of_nonneg hR0]; exact hle, initRadSq_int 2 _⟩
        · simp only [mul_zero, abs_zero, zero_mul]
          exact ⟨by positivity, by simp⟩
      · rcases hf with hf | hf <;> rw [hf] at hy
        · cases hy
        · cases hy; simp [hR0]
lemma pow_bound {n m t T : ℕ} (ht : t ≤ T) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    4 ^ t * (4 * m + 4) ≤ 4 ^ T * (4 * n ^ 2 * m) := by
  have h1 : 4 ^ t ≤ 4 ^ T := Nat.pow_le_pow_right (by norm_num) ht
  have h2 : 4 * m + 4 ≤ 4 * n ^ 2 * m := by
    have : 4 ≤ n ^ 2 := by nlinarith
    nlinarith
  exact Nat.mul_le_mul h1 h2
lemma bnd_eq (n : ℕ) : 64 * (n + 2) * (T15.prec n + (n + 2) + n + 10) = bndR n := by
  unfold bndR; rw [precR_eq]; ring
lemma pair_n {n : ℕ} (l : T15.Pair n) : 2 ≤ n := by
  have h := l.2; have h' := l.1.2.2; rw [Fin.lt_def] at h; omega
lemma pair_m {n : ℕ} (l : T15.Pair n) : 1 ≤ T15.dimP n :=
  Fintype.card_pos_iff.mpr ⟨l⟩
theorem good_small {n : ℕ} {t : ℕ} (ht : t ≤ T15.iters n) {st : T15.EState n}
    (hg : Good t (T15.prec n) st) :
    (∀ l, SPT.small (bndR n) (st.c l)) ∧ (∀ l l', SPT.small (bndR n) (st.Q l l')) := by
  obtain ⟨sa1, sa2⟩ := small_arith n (T15.dimP n) (n + 2) (T15.iters n) (T15.prec n) rfl
  rw [bnd_eq] at sa1 sa2
  have key : ∀ l : T15.Pair n, 4 ^ t * T15.initRadSq n ≤ (2 : ℚ) ^ bndR n := by
    intro l
    have hb := pow_bound (n := n) (m := T15.dimP n) ht (pair_n l) (pair_m l)
    have : (4 : ℚ) ^ t * T15.initRadSq n = ((4 ^ t * (4 * T15.dimP n + 4) : ℕ) : ℚ) := by
      simp only [T15.initRadSq]; push_cast; ring
    rw [this]; exact_mod_cast hb.trans sa1
  exact ⟨fun l => small_of (hg.1 l).1 (key l) (hg.1 l).2 sa2,
    fun l l' => small_of (hg.2.1 l l').1 (key l) (hg.2.1 l l').2 sa2⟩
lemma shifted_cases {n : ℕ} (adj : Fin n → Fin n → Bool) (y : T15.Pair n → ℚ) (i j : Fin n) :
    T15.shifted adj y i j = 1 + T15.eta n ∨ T15.shifted adj y i j = -1 / 2 ∨
      (∃ l, T15.shifted adj y i j = y l) ∨ T15.shifted adj y i j = 0 := by
  have e : T15.shifted adj y i j = T15.gram adj y i j + T15.eta n * (if i = j then 1 else 0) := by
    simp [T15.shifted, Matrix.add_apply, Matrix.one_apply]
  rw [e]; unfold T15.gram
  by_cases h1 : i = j
  · left; simp [h1]
  · simp only [h1, if_false, mul_zero, add_zero]
    split_ifs
    · right; left; rfl
    · right; right; left; exact ⟨_, rfl⟩
    · right; right; left; exact ⟨_, rfl⟩
    · right; right; right; rfl
lemma zr_mul {q : ℚ} {p : ℕ} (h : q * 2 ^ p ∈ ZR) : ∃ w : ℤ, q * 2 ^ p = w := by
  rw [Subring.mem_bot] at h; obtain ⟨w, hw⟩ := h; exact ⟨w, hw.symm⟩
theorem shifted_LH {n : ℕ} (adj : Fin n → Fin n → Bool) (T p t : ℕ) (ht : t ≤ T)
    (y : T15.Pair n → ℚ) (hy : ∀ l, |y l| ≤ 4 ^ t * T15.initRadSq n ∧ y l * 2 ^ p ∈ ZR)
    (i j : Fin n) :
    ∃ z : ℤ, T15.shifted adj y i j * ((4 * (n + 1) ^ 2 * 2 ^ p : ℕ) : ℚ) = z ∧
      |z| ≤ ((4 * (n + 2 + 1) ^ 2 * 2 ^ p *
        (1 + (n + 2) * 4 ^ T * (4 * n ^ 2 * T15.dimP n)) : ℕ) : ℤ) := by
  set X : ℕ := 1 + (n + 2) * 4 ^ T * (4 * n ^ 2 * T15.dimP n) with hX
  have hX1 : (1 : ℚ) ≤ X := by
    rw [hX]; push_cast
    linarith [show (0:ℚ) ≤ (n+2) * 4 ^ T * (4 * n ^ 2 * T15.dimP n) by positivity]
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have hn1 : (0 : ℚ) < ((n : ℚ) + 1) ^ 2 := by positivity
  have hsq : ((n : ℚ) + 1) ^ 2 + 1 ≤ ((n : ℚ) + 2 + 1) ^ 2 := by
    have : (0:ℚ) ≤ n := by positivity
    nlinarith
  rcases shifted_cases adj y i j with h | h | ⟨l, h⟩ | h <;> rw [h]
  · refine ⟨4 * ((n + 1) ^ 2 + 1) * 2 ^ p, ?_, ?_⟩
    · unfold T15.eta; push_cast; field_simp; try ring
    · have : (|((4 * ((n + 1) ^ 2 + 1) * 2 ^ p : ℤ) : ℚ)|) ≤
          ((4 * (n + 2 + 1) ^ 2 * 2 ^ p * X : ℕ) : ℚ) := by
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : 4 * (((n:ℚ) + 1) ^ 2 + 1) * 2 ^ p ≤ 4 * ((n:ℚ) + 2 + 1) ^ 2 * 2 ^ p := by
          gcongr
        nlinarith [show (0:ℚ) ≤ 4 * ((n:ℚ) + 2 + 1) ^ 2 * 2 ^ p by positivity]
      exact_mod_cast this
  · refine ⟨-(2 * (n + 1) ^ 2 * 2 ^ p), ?_, ?_⟩
    · push_cast; ring
    · have : (|((-(2 * (n + 1) ^ 2 * 2 ^ p) : ℤ) : ℚ)|) ≤
          ((4 * (n + 2 + 1) ^ 2 * 2 ^ p * X : ℕ) : ℚ) := by
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        have : 2 * (((n:ℚ) + 1) ^ 2) * 2 ^ p ≤ 4 * ((n:ℚ) + 2 + 1) ^ 2 * 2 ^ p := by
          gcongr <;> nlinarith
        nlinarith [show (0:ℚ) ≤ 4 * ((n:ℚ) + 2 + 1) ^ 2 * 2 ^ p by positivity]
      exact_mod_cast this
  · obtain ⟨w, hw⟩ := zr_mul (hy l).2
    refine ⟨w * (4 * (n + 1) ^ 2), ?_, ?_⟩
    · push_cast; rw [← hw]; ring
    · have hb := pow_bound (n := n) (m := T15.dimP n) ht (pair_n l) (pair_m l)
      have hbq : (4 : ℚ) ^ t * T15.initRadSq n ≤ X := by
        have e : (4 : ℚ) ^ t * T15.initRadSq n = ((4 ^ t * (4 * T15.dimP n + 4) : ℕ) : ℚ) := by
          simp only [T15.initRadSq]; push_cast; ring
        rw [e]
        have : 4 ^ t * (4 * T15.dimP n + 4) ≤ X := by
          rw [hX]
          have : 4 ^ T * (4 * n ^ 2 * T15.dimP n) ≤ (n + 2) * 4 ^ T * (4 * n ^ 2 * T15.dimP n) := by
            calc 4 ^ T * (4 * n ^ 2 * T15.dimP n)
                ≤ (n + 2) * (4 ^ T * (4 * n ^ 2 * T15.dimP n)) := Nat.le_mul_of_pos_left _ (by omega)
              _ = (n + 2) * 4 ^ T * (4 * n ^ 2 * T15.dimP n) := by ring
          exact (hb.trans this).trans (Nat.le_add_left _ _)
        exact_mod_cast this
      have hwb : |(w : ℚ)| ≤ 4 ^ t * T15.initRadSq n * 2 ^ p := by
        rw [← hw, abs_mul, abs_of_pos h2p]
        exact mul_le_mul_of_nonneg_right (hy l).1 h2p.le
      have : |((w * (4 * (n + 1) ^ 2) : ℤ) : ℚ)| ≤ ((4 * (n + 2 + 1) ^ 2 * 2 ^ p * X : ℕ) : ℚ) := by
        push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ 4 * ((n:ℚ) + 1) ^ 2)]
        have hsq2 : 4 * ((n:ℚ) + 1) ^ 2 ≤ 4 * ((n:ℚ) + 2 + 1) ^ 2 := by nlinarith
        calc |(w : ℚ)| * (4 * ((n:ℚ) + 1) ^ 2)
            ≤ (X * 2 ^ p) * (4 * ((n:ℚ) + 2 + 1) ^ 2) := by
              apply mul_le_mul _ hsq2 (by positivity) (by positivity)
              exact hwb.trans (mul_le_mul_of_nonneg_right hbq h2p.le)
          _ = 4 * ((n:ℚ) + 2 + 1) ^ 2 * 2 ^ p * X := by ring
      exact_mod_cast this
  · exact ⟨0, by simp, by simp only [abs_zero]; positivity⟩
theorem LH_arith (n : ℕ) :
    (n + 2) ^ (4 * n + 8) * ((4 * (n + 1) ^ 2 * 2 ^ T15.prec n) *
      (4 * (n + 2 + 1) ^ 2 * 2 ^ T15.prec n *
        (1 + (n + 2) * 4 ^ T15.iters n * (4 * n ^ 2 * T15.dimP n))) + 1) ^ (8 * n + 16) ≤
      2 ^ bndR n := by
  have h := final_arith n (T15.dimP n) (n + 2) (T15.iters n) (T15.prec n) rfl
  rw [bnd_eq] at h
  refine le_trans ?_ h
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by omega) 2
theorem trace_ok {n : ℕ} (adj : Fin n → Fin n → Bool) {t : ℕ} (ht : t ≤ T15.iters n)
    {st : T15.EState n} (hg : Good t (T15.prec n) st) :
    SPT.TraceAll (SPT.small (bndR n)) n (T15.shifted adj st.c) ∧
      ∀ v, psdWitness n (T15.shifted adj st.c) = some v → ∀ i, SPT.small (bndR n) (v i) := by
  apply SPT.psd_small n _ _ _ _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
    (shifted_LH adj (T15.iters n) (T15.prec n) t ht st.c hg.1) (LH_arith n)
theorem hiter {n : ℕ} {adj : Fin n → Fin n → Bool} {A : List (List Bool)}
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) :
    ∀ t, t ≤ T15.iters n →
      (stepER n A (slotsR n) (bndR n) (T15.prec n))^[t] (initER n) =
        rS ((T15.sdpStep adj (T15.prec n))^[t] (T15.initE n)) := by
  intro t
  induction t with
  | zero => intro _; exact initER_eq n
  | succ t ih =>
    intro ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    have hg := good_all adj t (by omega)
    obtain ⟨hT, hv⟩ := trace_ok adj (by omega : t ≤ T15.iters n) hg
    have hg1 := good_all adj (t + 1) ht
    obtain ⟨hc1, hQ1⟩ := good_small ht hg1
    rw [Function.iterate_succ_apply'] at hc1 hQ1
    exact stepER_eq hA _ _ _ hT hv hc1 hQ1
theorem sdpCoordsR_eq {n : ℕ} {adj : Fin n → Fin n → Bool} {A : List (List Bool)}
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) :
    sdpCoordsR n A = (es n).map (T15.sdpCoords n adj) := by
  have h := hiter hA (T15.iters n) le_rfl
  unfold sdpCoordsR sdpStateR T15.sdpCoords
  rw [itersR_eq, precR_eq, h]
  unfold rS
  rcases hf : ((T15.sdpStep adj (T15.prec n))^[T15.iters n] (T15.initE n)).found with _ | y
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.getD_none]
    rw [← es_length]
    exact mkV_eq_map _ _ _ (fun i hi => by simp)
  · simp
end SDPEQ
open SDPEQ in
theorem sdpOut_eq (n : ℕ) (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) :
    sdpOutRaw n A = rawMat (T15.sdpOut n adj) := by
  unfold sdpOutRaw
  rw [sdpCoordsR_eq hA, shiftedRaw_eq hA]
  apply mk_eq_rawMat
  intro i j
  rw [getE_rawMat]
  simp [T15.sdpOut]
open SDPEQ SPT.Bnd in
theorem sdpOut_scaled (n : ℕ) (adj : Fin n → Fin n → Bool) :
    ∀ i j, ∃ z : ℤ, T15.sdpOut n adj i j * (LsR n : ℚ) = z ∧ |z| ≤ (HsR n : ℤ) := by
  intro i j
  set p := T15.prec n
  set T := T15.iters n
  have hp : precR n = p := precR_eq n
  have hT : itersR n = T := itersR_eq n
  have hm : mR n = T15.dimP n := (dimP_eq n).symm
  have hg := good_all adj T le_rfl
  set y := T15.sdpCoords n adj with hy_def
  have hy : ∀ l, |y l| ≤ 4 ^ T * T15.initRadSq n ∧ y l * 2 ^ p ∈ ZR := by
    intro l
    rw [hy_def, T15.sdpCoords]
    rcases hf : ((T15.sdpStep adj (T15.prec n))^[T15.iters n] (T15.initE n)).found with _ | w
    · simp only [Option.getD_none, Pi.zero_apply, abs_zero, zero_mul]
      refine ⟨by have := initRadSq_ge (n := n); positivity, by simp⟩
    · exact hg.2.2 w hf l
  have hη : (1 : ℚ) + T15.eta n = (((n : ℚ) + 1) ^ 2 + 1) / ((n : ℚ) + 1) ^ 2 := by
    unfold T15.eta; field_simp
  have hn1 : (0 : ℚ) < ((n : ℚ) + 1) ^ 2 := by positivity
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have hS : T15.sdpOut n adj i j * (LsR n : ℚ) =
      T15.shifted adj y i j * (2 ^ (p + 1) * ((n : ℚ) + 1) ^ 2) := by
    unfold T15.sdpOut LsR
    rw [← hy_def, hp, Matrix.smul_apply, smul_eq_mul, hη]
    push_cast
    field_simp
  rw [hS]
  unfold HsR
  rw [hp, hT, hm]
  set R := 4 ^ (T + 1) * (4 * T15.dimP n + 4) + 4 with hR
  have hRq : (4 : ℚ) ^ T * T15.initRadSq n * 2 ≤ R := by
    rw [hR]; push_cast; unfold T15.initRadSq; rw [pow_succ]
    have : (0 : ℚ) ≤ 4 ^ T * (4 * (T15.dimP n : ℚ) + 4) := by positivity
    nlinarith
  rcases shifted_cases adj y i j with h | h | ⟨l, h⟩ | h <;> rw [h]
  · refine ⟨2 ^ (p + 1) * ((n + 1) ^ 2 + 1), ?_, ?_⟩
    · rw [hη]; push_cast; field_simp
    · have : |((2 ^ (p + 1) * ((n + 1) ^ 2 + 1) : ℤ) : ℚ)| ≤
          ((2 ^ (p + 1) * (R * (n + 1) ^ 2 + 1) : ℕ) : ℚ) := by
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have hR1 : (1 : ℚ) ≤ R := by
          rw [hR]; push_cast
          have : (0:ℚ) ≤ 4 ^ (T + 1) * (4 * (T15.dimP n:ℚ) + 4) := by positivity
          linarith
        gcongr
        nlinarith
      exact_mod_cast this
  · refine ⟨-(2 ^ p * (n + 1) ^ 2), ?_, ?_⟩
    · push_cast; ring
    · have : |((-(2 ^ p * (n + 1) ^ 2) : ℤ) : ℚ)| ≤
          ((2 ^ (p + 1) * (R * (n + 1) ^ 2 + 1) : ℕ) : ℚ) := by
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity), show (2:ℚ) ^ (p + 1) = 2 ^ p * 2 from pow_succ 2 p]
        have hR1 : (1 : ℚ) ≤ R := by
          rw [hR]; push_cast
          have : (0:ℚ) ≤ 4 ^ (T + 1) * (4 * (T15.dimP n:ℚ) + 4) := by positivity
          linarith
        have : (0:ℚ) ≤ 2 ^ p * ((n:ℚ) + 1) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hR1 this, h2p.le]
      exact_mod_cast this
  · obtain ⟨w, hw⟩ := zr_mul (hy l).2
    refine ⟨w * (2 * (n + 1) ^ 2), ?_, ?_⟩
    · push_cast; rw [pow_succ, ← hw]; ring
    · have hwb : |(w : ℚ)| ≤ 4 ^ T * T15.initRadSq n * 2 ^ p := by
        rw [← hw, abs_mul, abs_of_pos h2p]
        exact mul_le_mul_of_nonneg_right (hy l).1 h2p.le
      have : |((w * (2 * (n + 1) ^ 2) : ℤ) : ℚ)| ≤
          ((2 ^ (p + 1) * (R * (n + 1) ^ 2 + 1) : ℕ) : ℚ) := by
        push_cast
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ 2 * ((n:ℚ) + 1) ^ 2),
          show (2:ℚ) ^ (p + 1) = 2 ^ p * 2 from pow_succ 2 p]
        calc |(w : ℚ)| * (2 * ((n:ℚ) + 1) ^ 2)
            ≤ (4 ^ T * T15.initRadSq n * 2 ^ p) * (2 * ((n:ℚ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hwb (by positivity)
          _ = (4 ^ T * T15.initRadSq n * 2) * (2 ^ p * ((n:ℚ) + 1) ^ 2) := by ring
          _ ≤ R * (2 ^ p * ((n:ℚ) + 1) ^ 2) := mul_le_mul_of_nonneg_right hRq (by positivity)
          _ ≤ 2 ^ p * 2 * (R * ((n:ℚ) + 1) ^ 2 + 1) := by
              have : (0:ℚ) ≤ 2 ^ p * ((n:ℚ) + 1) ^ 2 := by positivity
              have hR0 : (0:ℚ) ≤ R := by positivity
              nlinarith
      exact_mod_cast this
  · exact ⟨0, by simp, by simp only [abs_zero]; positivity⟩
end RecGaussColoring.Main.T15R


end T15RAp15

section T15RAp16
set_option autoImplicit false
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)
namespace RecGaussColoring.Main.T15R.SDPPT
open SPT (getE getV mk mkV clip psdRaw cutR)
open SPT.PT (encM)
abbrev encA : List (List Bool) ↪ List Bool := encList (encList encBool)
abbrev encX : ℕ × List (List Bool) ↪ List Bool := encPair encUnary encA
abbrev encSl : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)
theorem getB_pt : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => getB p.1 p.2.1 p.2.2)
    (encPair encA (encPair encUnary encUnary)) encBool := by
  unfold getB; fun_prop
@[fun_prop] theorem getB_pt' {α : Type} {input : α ↪ List Bool} {A : α → List (List Bool)} {f g : α → ℕ}
    (hA : ComputableInPolyTime A input encA)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => getB (A a) (f a) (g a)) input encBool :=
  getB_pt.comp (g := fun a => (A a, f a, g a)) (hA.prod (hf.prod hg))
theorem edgeR_pt : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => edgeR p.1 p.2.1 p.2.2)
    (encPair encA (encPair encUnary encUnary)) encBool := by
  unfold edgeR; fun_prop
@[fun_prop] theorem edgeR_pt' {α : Type} {input : α ↪ List Bool} {A : α → List (List Bool)} {f g : α → ℕ}
    (hA : ComputableInPolyTime A input encA)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => edgeR (A a) (f a) (g a)) input encBool :=
  edgeR_pt.comp (g := fun a => (A a, f a, g a)) (hA.prod (hf.prod hg))
theorem slotsR_pt : ComputableInPolyTime slotsR encUnary encSl := by
  unfold slotsR; fun_prop
@[fun_prop] theorem slotsR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => slotsR (f a)) input encSl :=
  slotsR_pt.comp hf
theorem mR_pt : ComputableInPolyTime mR encUnary encUnary := by
  unfold mR; exact (length_list _).comp slotsR_pt
@[fun_prop] theorem mR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => mR (f a)) input encUnary :=
  mR_pt.comp hf
theorem beqProd_eq : (instBEqProd : BEq (ℕ × ℕ)) = instBEqOfDecidableEq := by
  have : ∀ a b : ℕ × ℕ, (instBEqProd.beq a b) = (instBEqOfDecidableEq.beq a b) := by
    intro a b
    rw [show (instBEqOfDecidableEq.beq a b) = decide (a = b) from rfl]
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    show (a1 == b1 && a2 == b2) = _
    simp [Prod.ext_iff]; rfl
  cases h1 : (instBEqProd : BEq (ℕ × ℕ)) with
  | mk f =>
    cases h2 : (instBEqOfDecidableEq : BEq (ℕ × ℕ)) with
    | mk g =>
      congr; funext a b; have := this a b; rw [h1, h2] at this; exact this
theorem yAt_pt : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => yAt p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encRat := by
  unfold yAt
  have hi : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1.idxOf (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encUnary := by
    have h1 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1)
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encSl := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
      fun_prop
    rw [beqProd_eq]
    exact .of_tidy (ComputableTidilyInPolyTime.idxOfWithInput h1.tidy h2.tidy)
  fun_prop
@[fun_prop] theorem yAt_pt' {α : Type} {input : α ↪ List Bool} {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hsl : ComputableInPolyTime sl input encSl) (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => yAt (sl a) (y a) (g a) (h a)) input encRat :=
  yAt_pt.comp (g := fun a => ((sl a, y a), g a, h a)) ((hsl.prod hy).prod (hg.prod hh))
abbrev encG : List (List Bool) × List (ℕ × ℕ) × List ℚ ↪ List Bool :=
  encPair encA (encPair encSl (encList encRat))
theorem gramE_pt : ComputableInPolyTime
    (fun p : (List (List Bool) × List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => gramE p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair encG (encPair encUnary encUnary)) encRat := by
  unfold gramE; fun_prop
@[fun_prop] theorem gramE_pt' {α : Type} {input : α ↪ List Bool} {A : α → List (List Bool)}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hA : ComputableInPolyTime A input encA) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => gramE (A a) (sl a) (y a) (g a) (h a)) input encRat :=
  gramE_pt.comp (g := fun a => ((A a, sl a, y a), g a, h a)) ((hA.prod (hsl.prod hy)).prod (hg.prod hh))
@[fun_prop] theorem unaryCast_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => (f a : ℚ)) input encRat :=
  rat_natCast' ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hf)
theorem eta_pt : ComputableInPolyTime T15.eta encUnary encRat := by
  unfold T15.eta; fun_prop
@[fun_prop] theorem eta_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => T15.eta (f a)) input encRat :=
  eta_pt.comp hf
abbrev encS : ℕ × List (List Bool) × List (ℕ × ℕ) × List ℚ ↪ List Bool := encPair encUnary encG
theorem shiftedRaw_pt : ComputableInPolyTime
    (fun p : ℕ × List (List Bool) × List (ℕ × ℕ) × List ℚ => shiftedRaw p.1 p.2.1 p.2.2.1 p.2.2.2)
    encS encM := by
  unfold shiftedRaw SPT.mk; fun_prop
@[fun_prop] theorem shiftedRaw_pt' {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {A : α → List (List Bool)}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hn : ComputableInPolyTime n input encUnary) (hA : ComputableInPolyTime A input encA)
    (hsl : ComputableInPolyTime sl input encSl) (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => shiftedRaw (n a) (A a) (sl a) (y a)) input encM :=
  shiftedRaw_pt.comp (g := fun a => (n a, A a, sl a, y a)) (hn.prod (hA.prod (hsl.prod hy)))
theorem cutVecRaw_pt : ComputableInPolyTime
    (fun p : List (List Bool) × List (ℕ × ℕ) × List ℚ => cutVecRaw p.1 p.2.1 p.2.2) encG (encList encRat) := by
  unfold cutVecRaw
  refine mapWithInput (encA := encPair encUnary encUnary) (by fun_prop) ?_
  fun_prop
@[fun_prop] theorem cutVecRaw_pt' {α : Type} {input : α ↪ List Bool} {A : α → List (List Bool)}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hA : ComputableInPolyTime A input encA) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => cutVecRaw (A a) (sl a) (y a)) input (encList encRat) :=
  cutVecRaw_pt.comp (g := fun a => (A a, sl a, y a)) (hA.prod (hsl.prod hy))
theorem natCeil_pt : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  have h : ComputableInPolyTime (fun q : ℚ => (-⌊-q⌋).toNat) encRat encNat :=
    intBin_toNat.comp (.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp (rat_floor' (rat_neg' id')).tidy))
  refine h.of_enc_eq fun q => ?_
  rw [Int.floor_neg, neg_neg, Int.ceil_toNat]
theorem initRadSqR_pt : ComputableInPolyTime initRadSqR encUnary encRat := by
  unfold initRadSqR; fun_prop
theorem volRatioR_pt : ComputableInPolyTime volRatioR encUnary encRat := by
  have := initRadSqR_pt
  unfold volRatioR T15.ballRad; fun_prop
theorem logv_pt : ComputableInPolyTime (fun n => Nat.log 2 ⌈volRatioR n⌉₊) encUnary encUnary :=
  binary_log_two.comp (natCeil_pt.comp volRatioR_pt)
theorem itersR_pt : ComputableInPolyTime itersR encUnary encUnary := by
  have := logv_pt
  unfold itersR halvingsR; fun_prop
theorem precR_pt : ComputableInPolyTime precR encUnary encUnary := by
  have := itersR_pt
  unfold precR; fun_prop
theorem bndR_pt : ComputableInPolyTime bndR encUnary encUnary := by
  have := precR_pt
  unfold bndR; fun_prop
@[fun_prop] theorem psdRaw_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → RawMat}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encM) :
    ComputableInPolyTime (fun a => psdRaw (f a) (g a)) input (encOption (encList encRat)) :=
  SPT.psdRaw_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)
@[fun_prop] theorem cutR_pt' {α : Type} {input : α ↪ List Bool} {p d : α → ℕ} {c a : α → List ℚ}
    {Q : α → RawMat}
    (hp : ComputableInPolyTime p input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hc : ComputableInPolyTime c input (encList encRat)) (hQ : ComputableInPolyTime Q input encM)
    (ha : ComputableInPolyTime a input (encList encRat)) :
    ComputableInPolyTime (fun x => cutR (p x) (d x) (c x) (Q x) (a x)) input
      (encPair (encList encRat) encM) :=
  SPT.cutR_pt.comp (g := fun x => ((p x, d x), c x, Q x, a x)) ((hp.prod hd).prod (hc.prod (hQ.prod ha)))
abbrev encES : EStR ↪ List Bool := encPair (encList encRat) (encPair encM (encPair encBool (encList encRat)))
theorem initER_pt : ComputableInPolyTime initER encUnary encES := by
  have := initRadSqR_pt
  unfold initER SPT.mk mkV; fun_prop
abbrev encP : ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encA (encPair encSl (encPair encUnary encUnary)))
def stepE2 (n : ℕ) (A : List (List Bool)) (sl : List (ℕ × ℕ)) (b p : ℕ) (st : EStR) : EStR :=
  if st.2.2.1 = true then st else
  if (psdRaw b (shiftedRaw n A sl st.1)).isSome = true then
    ((cutR p sl.length st.1 st.2.1 (cutVecRaw A sl ((psdRaw b (shiftedRaw n A sl st.1)).getD []))).1.map (clip b),
      (cutR p sl.length st.1 st.2.1
        (cutVecRaw A sl ((psdRaw b (shiftedRaw n A sl st.1)).getD []))).2.map (List.map (clip b)), false, [])
  else (st.1, st.2.1, true, st.1)
theorem stepE2_eq (n : ℕ) (A : List (List Bool)) (sl : List (ℕ × ℕ)) (b p : ℕ) (st : EStR) :
    stepE2 n A sl b p st = stepER n A sl b p st := by
  unfold stepE2 stepER
  rcases hq : psdRaw b (shiftedRaw n A sl st.1) with _ | x <;> simp
theorem stepER_pt : ComputableInPolyTime
    (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      stepER q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
    (encPair encP encES) encES := by
  have hg : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
        psdRaw q.1.2.2.2.1 (shiftedRaw q.1.1 q.1.2.1 q.1.2.2.1 q.2.1))
      (encPair encP encES) (encOption (encList encRat)) := by fun_prop
  have hd : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      q.1.2.2.1.length) (encPair encP encES) encUnary := (length_list _).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      q.1.2.2.2.2) (encPair encP encES) encUnary := by fun_prop
  have hb : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      q.1.2.2.2.1) (encPair encP encES) encUnary := by fun_prop
  have hc0 : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR => q.2.1)
    (encPair encP encES) (encList encRat) := by fun_prop
  have hQ : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR => q.2.2.1)
    (encPair encP encES) encM := by fun_prop
  have hv := optionGetDWithInput hg (const (encIn := encPair encP encES) ([] : List ℚ))
  have hc : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
        cutVecRaw q.1.2.1 q.1.2.2.1 ((psdRaw q.1.2.2.2.1 (shiftedRaw q.1.1 q.1.2.1 q.1.2.2.1 q.2.1)).getD []))
      (encPair encP encES) (encList encRat) := cutVecRaw_pt' (by fun_prop) (by fun_prop) hv
  have hA := cutR_pt' hp hd hc0 hQ hc
  have hpost : ComputableInPolyTime (fun r : ℕ × (List ℚ × RawMat) =>
      ((r.2.1.map (clip r.1), r.2.2.map (List.map (clip r.1)), false, []) : EStR))
      (encPair encUnary (encPair (encList encRat) encM)) encES := by fun_prop
  have hA' := hpost.comp (hb.prod hA)
  have hF : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      ((q.2.1, q.2.2.1, true, q.2.1) : EStR)) (encPair encP encES) encES := by fun_prop
  have hI := ite' (optionIsSome hg) hA' hF
  have hfl : ComputableInPolyTime (fun q : (ℕ × List (List Bool) × List (ℕ × ℕ) × ℕ × ℕ) × EStR =>
      q.2.2.2.1) (encPair encP encES) encBool := by fun_prop
  have h := ite' hfl (snd _ _) hI
  refine h.of_enc_eq fun q => ?_
  rw [← stepE2_eq]
  simp only [stepE2, Function.comp_apply]
def BL (d E : ℕ) (l : List ℚ) : Prop := l.length ≤ d ∧ ∀ q ∈ l, (encRat q).length ≤ E
def BM (d E : ℕ) (M : RawMat) : Prop := M.length ≤ d ∧ ∀ r ∈ M, BL d E r
theorem BL_len {d E : ℕ} {l : List ℚ} (h : BL d E l) : (encList encRat l).length ≤ d * (2 * E + 1) :=
  (length_encList_le _ _ h.2).trans (Nat.mul_le_mul_right _ h.1)
theorem BM_len {d E : ℕ} {M : RawMat} (h : BM d E M) :
    (encM M).length ≤ d * (2 * (d * (2 * E + 1)) + 1) :=
  (length_encList_le _ _ (fun r hr => BL_len (h.2 r hr))).trans (Nat.mul_le_mul_right _ h.1)
def ER (n : ℕ) : ℕ := 5 * bndR n + 6 + (encRat (initRadSqR n)).length
theorem ER_pt : ComputableInPolyTime ER encUnary encUnary := by
  have h1 := bndR_pt
  have h2 : ComputableInPolyTime (fun n => (encRat (initRadSqR n)).length) encUnary encUnary :=
    (encoding_length encRat).comp initRadSqR_pt
  unfold ER; fun_prop
def RInv (n : ℕ) (st : EStR) : Prop :=
  BL (mR n) (ER n) st.1 ∧ BM (mR n) (ER n) st.2.1 ∧ BL (mR n) (ER n) st.2.2.2
theorem clip_le (n : ℕ) (q : ℚ) : (encRat (clip (bndR n) q)).length ≤ ER n := by
  have := SPT.PT.small_len (SPT.PT.small_clip (bndR n) q); unfold ER; omega
theorem RInv_init (n : ℕ) : RInv n (initER n) := by
  have h0 : (encRat 0).length ≤ ER n := by
    have := SPT.PT.small_len (SPT.PT.small_zero (bndR n)); unfold ER; omega
  have hz : BL (mR n) (ER n) (mkV (mR n) fun _ => 0) :=
    ⟨by simp [mkV], fun q hq => by simp only [mkV, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact h0⟩
  unfold RInv initER
  refine ⟨hz, ⟨by simp [SPT.mk], fun r hr => ?_⟩, ⟨by simp, by simp⟩⟩
  simp only [SPT.mk, List.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  refine ⟨by simp, fun q hq => ?_⟩
  simp only [List.mem_map] at hq
  obtain ⟨j, _, rfl⟩ := hq
  split_ifs
  · unfold ER; omega
  · exact h0
theorem cutR_fst {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ} (hc : c.length ≤ d) :
    (cutR p d c Q a).1.length ≤ d := by
  unfold cutR; split_ifs
  · exact hc
  · simp [mkV]
theorem cutR_snd {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ}
    (hQ : Q.length ≤ d ∧ ∀ r ∈ Q, r.length ≤ d) :
    (cutR p d c Q a).2.length ≤ d ∧ ∀ r ∈ (cutR p d c Q a).2, r.length ≤ d := by
  unfold cutR; split_ifs
  · exact hQ
  · refine ⟨by simp [SPT.mk], fun r hr => ?_⟩
    simp only [SPT.mk, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp
theorem RInv_step (n : ℕ) (A : List (List Bool)) (st : EStR) (h : RInv n st) :
    RInv n (stepER n A (slotsR n) (bndR n) (precR n) st) := by
  rw [← stepE2_eq]
  obtain ⟨h1, h2, h3⟩ := h
  unfold stepE2
  split_ifs
  · exact ⟨h1, h2, h3⟩
  · set a := cutVecRaw A (slotsR n) ((psdRaw (bndR n) (shiftedRaw n A (slotsR n) st.1)).getD [])
    have hs := cutR_snd (p := precR n) (c := st.1) (a := a)
      (d := (slotsR n).length) ⟨h2.1, fun r hr => (h2.2 r hr).1⟩
    refine ⟨⟨by rw [List.length_map]; exact cutR_fst h1.1, fun q hq => ?_⟩,
      ⟨by rw [List.length_map]; exact hs.1, fun r hr => ?_⟩, ⟨by simp, by simp⟩⟩
    · simp only [List.mem_map] at hq
      obtain ⟨q, _, rfl⟩ := hq
      exact clip_le n q
    · simp only [List.mem_map] at hr
      obtain ⟨r, hr, rfl⟩ := hr
      refine ⟨by rw [List.length_map]; exact hs.2 r hr, fun q hq => ?_⟩
      simp only [List.mem_map] at hq
      obtain ⟨q, _, rfl⟩ := hq
      exact clip_le n q
  · exact ⟨h1, h2, h1⟩
def SR (n : ℕ) : ℕ :=
  8 * (mR n * (2 * ER n + 1) + mR n * (2 * (mR n * (2 * ER n + 1)) + 1) + 4)
theorem RInv_size (n : ℕ) (st : EStR) (h : RInv n st) : (encES st).length ≤ SR n := by
  have h1 := BL_len h.1
  have h2 := BM_len h.2.1
  have h3 := BL_len h.2.2
  have hb : (encBool st.2.2.1).length = 1 := rfl
  simp only [encES, length_encPair, SR]
  omega
theorem SR_pb : PolyBounded (fun x : ℕ × List (List Bool) => (encX x).length) (fun x => SR x.1) := by
  have h1 := ER_pt
  have h : ComputableInPolyTime (fun x : ℕ × List (List Bool) => SR x.1) encX encUnary := by
    have h2 : ComputableInPolyTime (fun x : ℕ × List (List Bool) => ER x.1) encX encUnary := h1.comp (fst _ _)
    unfold SR; fun_prop
  exact h.polyBounded
theorem par_pt : ComputableInPolyTime
    (fun x : ℕ × List (List Bool) => (x.1, x.2, slotsR x.1, bndR x.1, precR x.1)) encX encP := by
  have := bndR_pt; have := precR_pt
  fun_prop
theorem sdpStateR_pt : ComputableInPolyTime (fun x : ℕ × List (List Bool) => sdpStateR x.1 x.2) encX encES :=
  (iterateWith_spec (par := fun x : ℕ × List (List Bool) => (x.1, x.2, slotsR x.1, bndR x.1, precR x.1))
    (step := fun q st => stepER q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 st)
    (count := fun x => itersR x.1) (init := fun x => initER x.1)
    par_pt (itersR_pt.comp (fst _ _)) (initER_pt.comp (fst _ _)) stepER_pt
    (fun x _ st => RInv x.1 st) (fun x => RInv_init x.1) (fun x _ st _ h => RInv_step x.1 x.2 st h)
    SR_pb (fun x _ st _ h => RInv_size x.1 st h)).1
theorem sdpCoordsR_pt : ComputableInPolyTime (fun x : ℕ × List (List Bool) => sdpCoordsR x.1 x.2)
    encX (encList encRat) := by
  have h := sdpStateR_pt
  unfold sdpCoordsR mkV; fun_prop
end RecGaussColoring.Main.T15R.SDPPT
namespace RecGaussColoring.Main.T15R
open SPT (getE getV mkV clip psdRaw cutR)
theorem sdpOut_pt : ComputableInPolyTime (fun z : ℕ × List (List Bool) => sdpOutRaw z.1 z.2)
    (encPair encUnary (encList (encList encBool))) encRawMat := by
  have h := SDPPT.sdpCoordsR_pt
  have h2 := SDPPT.eta_pt
  unfold sdpOutRaw SPT.mk encRawMat; fun_prop
end RecGaussColoring.Main.T15R


end T15RAp16

section T15RAp17
open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
namespace RecGaussColoring.Main.T15R
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
namespace LDLF
lemma sq_succ_le (n : ℕ) : (n + 1) ^ 2 + 1 ≤ 2 ^ (2 * n + 2) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, pow_add]
    nlinarith
lemma sq_le (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (2 * n + 2) := le_trans (Nat.le_succ _) (sq_succ_le n)
lemma lin_le (m : ℕ) : 4 * m + 8 ≤ 2 ^ (m + 3) := by
  induction m with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega
lemma np2_le (n : ℕ) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega
end LDLF
theorem bnd_arith (n : ℕ) :
    (n + 2) ^ (4 * n + 8) * (LsR n * HsR n + 1) ^ (8 * n + 16) ≤ 2 ^ bndR n := by
  unfold bndR LsR HsR
  set T := itersR n
  set m := mR n
  have hp : precR n = 2 * T + 16 + 5 * m := rfl
  set p := precR n
  have hA : (n + 1) ^ 2 + 1 ≤ 2 ^ (2 * n + 2) := LDLF.sq_succ_le n
  have hX : 4 ^ (T + 1) * (4 * m + 4) + 4 ≤ 2 ^ (2 * T + 2) * 2 ^ (m + 3) := by
    have h4 : 4 ^ (T + 1) = 2 ^ (2 * T + 2) := by
      rw [show 2 * T + 2 = 2 * (T + 1) by ring, pow_mul]; norm_num
    have h1 : 1 ≤ 2 ^ (2 * T + 2) := Nat.one_le_two_pow
    have := LDLF.lin_le m
    rw [h4]
    nlinarith
  have hB : (4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1 ≤
      2 ^ (2 * T + 2) * 2 ^ (m + 3) * 2 ^ (2 * n + 2) * 2 := by
    have := LDLF.sq_le n
    have h1 : 1 ≤ 2 ^ (2 * T + 2) * 2 ^ (m + 3) * 2 ^ (2 * n + 2) := by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1
        ≤ (2 ^ (2 * T + 2) * 2 ^ (m + 3)) * 2 ^ (2 * n + 2) + 2 ^ (2 * T + 2) * 2 ^ (m + 3) *
            2 ^ (2 * n + 2) := by
          have := Nat.mul_le_mul hX this; nlinarith
      _ = _ := by ring
  have hE : 2 ^ (p + 1) * ((n + 1) ^ 2 + 1) *
      (2 ^ (p + 1) * ((4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1)) + 1 ≤
      2 ^ (4 * (p + n + 4)) := by
    have hpos : 1 ≤ 2 ^ (p + 1) * ((n + 1) ^ 2 + 1) *
        (2 ^ (p + 1) * ((4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1)) := by
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 2 ^ (p + 1) * ((n + 1) ^ 2 + 1) *
          (2 ^ (p + 1) * ((4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1)) + 1
        ≤ 2 * (2 ^ (p + 1) * ((n + 1) ^ 2 + 1) *
          (2 ^ (p + 1) * ((4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1))) := by omega
      _ ≤ 2 * (2 ^ (p + 1) * 2 ^ (2 * n + 2) *
          (2 ^ (p + 1) * (2 ^ (2 * T + 2) * 2 ^ (m + 3) * 2 ^ (2 * n + 2) * 2))) := by
          gcongr
      _ = 2 ^ (2 * p + 2 * T + m + 4 * n + 13) := by
          rw [show 2 * p + 2 * T + m + 4 * n + 13 =
            1 + (p + 1) + (2 * n + 2) + (p + 1) + (2 * T + 2) + (m + 3) + (2 * n + 2) + 1 by ring]
          simp only [pow_add, pow_one]; ring
      _ ≤ 2 ^ (4 * (p + n + 4)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : (n + 2) ^ (4 * n + 8) ≤ 2 ^ ((n + 1) * (4 * n + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (LDLF.np2_le n) _
  calc (n + 2) ^ (4 * n + 8) * (2 ^ (p + 1) * ((n + 1) ^ 2 + 1) *
        (2 ^ (p + 1) * ((4 ^ (T + 1) * (4 * m + 4) + 4) * (n + 1) ^ 2 + 1)) + 1) ^ (8 * n + 16)
      ≤ 2 ^ ((n + 1) * (4 * n + 8)) * (2 ^ (4 * (p + n + 4))) ^ (8 * n + 16) :=
        Nat.mul_le_mul hN (Nat.pow_le_pow_left hE _)
    _ = 2 ^ ((n + 1) * (4 * n + 8) + 4 * (p + n + 4) * (8 * n + 16)) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (64 * (n + 2) * (p + 2 * n + 12)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
namespace LDLF
open Matrix
def LTr (P : ℚ → Prop) : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Prop
  | 0, _ => True
  | m + 1, A => (∀ i j, P (A i j)) ∧
      (0 < A 0 0 → LTr P m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)) ∧
      (¬ 0 < A 0 0 → LTr P m (fun i j => A i.succ j.succ))
lemma ltr_entries {P : ℚ → Prop} : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ},
    LTr P m A → ∀ i j, P (A i j)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => h.1
lemma ltr_mono {P Q : ℚ → Prop} (hPQ : ∀ q, P q → Q q) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), LTr P m A → LTr Q m A
  | 0, _, _ => trivial
  | m + 1, A, h => ⟨fun i j => hPQ _ (h.1 i j), fun ha => ltr_mono hPQ m _ (h.2.1 ha),
      fun ha => ltr_mono hPQ m _ (h.2.2 ha)⟩
theorem ltr_ht {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (K : ℕ)
    (hent : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {s : ℕ} {σ : Fin s → Fin N}
      {e : Fin m → Fin N} {D : ℚ}, SPT.Edm.Inv A0 A s σ e D → s + m ≤ N →
        ∀ i j, SPT.Edm.Ht K (A i j)) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (s : ℕ) (σ : Fin s → Fin N) (e : Fin m → Fin N)
      (D : ℚ), SPT.Edm.Inv A0 A s σ e D → s + m ≤ N → LTr (SPT.Edm.Ht K) m A
  | 0, _, _, _, _, _, _, _ => trivial
  | m+1, A, s, σ, e, D, h, hs =>
    ⟨hent h hs, fun ha => ltr_ht A0 K hent m _ (s+1) _ _ _ (SPT.Edm.inv_piv h ha.ne') (by omega),
      fun _ => ltr_ht A0 K hent m _ s σ _ D (SPT.Edm.inv_del h) (by omega)⟩
theorem ltr_small (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (L H b : ℕ) (hL : 1 ≤ L)
    (hA : ∀ i j, ∃ z : ℤ, A i j * L = z ∧ |z| ≤ H)
    (hb : (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) ≤ 2 ^ b) :
    LTr (SPT.small b) m A := by
  set K := (L*H+1) * m.factorial * (H+1)^m with hKdef
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK3 : K ≤ K^3 := Nat.le_self_pow (by norm_num) K
  have hKK : K ≤ 4 * K^3 := by omega
  have hbig : 4 * K^3 ≤ 2^b := (SPT.Edm.arith m L H hL).trans hb
  have htr : LTr (SPT.Edm.Ht K) m A :=
    ltr_ht A K (fun h hs i j => SPT.Edm.inv_entry A L H hL hA h hs i j) m A 0 Fin.elim0 id 1
      (SPT.Edm.inv_init A) (by simp)
  exact ltr_mono (fun q hq => (hq.mono hKK).small hbig) m A htr
lemma clip_of_small {b : ℕ} {q : ℚ} (h : SPT.small b q) : clip b q = q := by
  simp [clip, h.1, h.2]
lemma getE_mk (N : ℕ) (g : ℕ → ℕ → ℚ) (i j : ℕ) (hi : i < N) (hj : j < N) :
    getE (mk N g) i j = g i j := by
  simp [getE, SPT.mk, hi, hj]
lemma getV_mkV (N : ℕ) (g : ℕ → ℚ) (i : ℕ) (hi : i < N) : getV (mkV N g) i = g i := by
  simp [getV, mkV, hi]
lemma getE_rawMat {m : ℕ} (W : Matrix (Fin m) (Fin m) ℚ) (i j : ℕ) (hi : i < m) (hj : j < m) :
    getE (rawMat W) i j = W ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [getE, rawMat, hi, hj]
lemma length_rawMat {m : ℕ} (W : Matrix (Fin m) (Fin m) ℚ) : (rawMat W).length = m := by
  simp [rawMat]
lemma mk_eq_rawMat {m : ℕ} (g : ℕ → ℕ → ℚ) (A : Matrix (Fin m) (Fin m) ℚ)
    (h : ∀ i j : Fin m, g i j = A i j) : mk m g = rawMat A := by
  apply List.ext_getElem
  · simp [SPT.mk, rawMat]
  · intro i h1 h2
    apply List.ext_getElem
    · simp [SPT.mk, rawMat]
    · intro j h3 h4
      have hi : i < m := by simpa [SPT.mk] using h1
      have hj : j < m := by simpa [SPT.mk] using h3
      have := h ⟨i, hi⟩ ⟨j, hj⟩
      simpa [SPT.mk, rawMat] using this
lemma mkV_eq_ofFn {m : ℕ} (g : ℕ → ℚ) (v : Fin m → ℚ) (h : ∀ i : Fin m, g i = v i) :
    mkV m g = List.ofFn v := by
  apply List.ext_getElem
  · simp [mkV]
  · intro i h1 h2
    simp only [mkV, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simp only [mkV, List.length_map, List.length_range] at h1
    exact h ⟨i, h1⟩
theorem ldl_lower : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (i k : Fin m),
    ((i : ℕ) < k → (T15.ldl m A).1 i k = 0) ∧ (i = k → (T15.ldl m A).1 i k = 1)
  | 0, _, i, _ => i.elim0
  | m + 1, A, i, k => by
    have IH := ldl_lower m
    unfold T15.ldl
    split_ifs with hpos
    · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k
      · simp
      · simp [Fin.ext_iff]
      · simp
      · simp only [Fin.cons_succ, Fin.val_succ, Fin.succ_inj]
        exact ⟨fun h => (IH _ i' k').1 (by omega), fun h => (IH _ i' k').2 h⟩
    · refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun k' => ?_) k
      · simp
      · simp [Fin.ext_iff]
      · simp
      · simp only [Fin.cons_succ, Fin.val_succ, Fin.succ_inj]
        exact ⟨fun h => (IH _ i' k').1 (by omega), fun h => (IH _ i' k').2 h⟩
section LdlEqs
variable {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
lemma ldlP_D0 (h : 0 < A 0 0) : (T15.ldl (m+1) A).2 0 = A 0 0 := by
  rw [T15.ldl, if_pos h]; simp
lemma ldlP_Ds (h : 0 < A 0 0) (k : Fin m) : (T15.ldl (m+1) A).2 k.succ =
    (T15.ldl m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)).2 k := by
  rw [T15.ldl, if_pos h]; simp
lemma ldlP_L0 (h : 0 < A 0 0) (i : Fin m) : (T15.ldl (m+1) A).1 i.succ 0 = A i.succ 0 / A 0 0 := by
  rw [T15.ldl, if_pos h]; simp
lemma ldlP_Ls (h : 0 < A 0 0) (i k : Fin m) : (T15.ldl (m+1) A).1 i.succ k.succ =
    (T15.ldl m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)).1 i k := by
  rw [T15.ldl, if_pos h]; simp
lemma ldlN_D0 (h : ¬ 0 < A 0 0) : (T15.ldl (m+1) A).2 0 = 0 := by
  rw [T15.ldl, if_neg h]; simp
lemma ldlN_Ds (h : ¬ 0 < A 0 0) (k : Fin m) : (T15.ldl (m+1) A).2 k.succ =
    (T15.ldl m (fun i j => A i.succ j.succ)).2 k := by
  rw [T15.ldl, if_neg h]; simp
lemma ldlN_L0 (h : ¬ 0 < A 0 0) (i : Fin m) : (T15.ldl (m+1) A).1 i.succ 0 = 0 := by
  rw [T15.ldl, if_neg h]; simp
lemma ldlN_Ls (h : ¬ 0 < A 0 0) (i k : Fin m) : (T15.ldl (m+1) A).1 i.succ k.succ =
    (T15.ldl m (fun i j => A i.succ j.succ)).1 i k := by
  rw [T15.ldl, if_neg h]; simp
end LdlEqs
theorem iter (b : ℕ) : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (B : RawMat)
    (acc : List (ℚ × List ℚ)), LTr (SPT.small b) m A → B.length = m →
    (∀ (i j : ℕ) (hi : i < m) (hj : j < m), getE B i j = A ⟨i, hi⟩ ⟨j, hj⟩) →
    ((ldlStep b)^[m] (B, acc)).2.length = acc.length + m ∧
    (∀ k < acc.length, ((ldlStep b)^[m] (B, acc)).2.getD k (0, []) = acc.getD k (0, [])) ∧
    ∀ k : Fin m, (((ldlStep b)^[m] (B, acc)).2.getD (acc.length + k) (0, [])).1 =
        (T15.ldl m A).2 k ∧
      ∀ i : Fin m, (k : ℕ) < i →
        getV (((ldlStep b)^[m] (B, acc)).2.getD (acc.length + k) (0, [])).2 (i - k - 1) =
          (T15.ldl m A).1 i k
  | 0, A, B, acc, _, _, _ => by
    refine ⟨by simp, fun k _ => by simp, fun k => k.elim0⟩
  | m + 1, A, B, acc, hT, hBl, hB => by
    have h00 : getE B 0 0 = A 0 0 := hB 0 0 (by omega) (by omega)
    rw [Function.iterate_succ_apply]
    by_cases hpos : 0 < A 0 0
    · 
      set A' : Matrix (Fin m) (Fin m) ℚ :=
        fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 with hA'
      set x : ℚ × List ℚ := (getE B 0 0, mkV m fun i => getE B (i + 1) 0 / getE B 0 0) with hx
      have hstep : ldlStep b (B, acc) = (mk m (fun i j => clip b (getE B (i + 1) (j + 1) -
          getE B (i + 1) 0 * getE B 0 (j + 1) / getE B 0 0)), acc ++ [x]) := by
        unfold ldlStep
        rw [if_neg (by simp [hBl]), if_pos (by rw [h00]; exact hpos)]
        simp [hBl, hx]
      have hT' : LTr (SPT.small b) m A' := hT.2.1 hpos
      have hB' : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
          getE (mk m (fun i j => clip b (getE B (i + 1) (j + 1) -
            getE B (i + 1) 0 * getE B 0 (j + 1) / getE B 0 0))) i j = A' ⟨i, hi⟩ ⟨j, hj⟩ := by
        intro i j hi hj
        rw [getE_mk _ _ _ _ hi hj, hB _ _ (by omega) (by omega), hB _ _ (by omega) (by omega),
          hB _ _ (by omega) (by omega), h00]
        have := ltr_entries hT' ⟨i, hi⟩ ⟨j, hj⟩
        rw [hA'] at this ⊢
        exact clip_of_small this
      rw [hstep]
      obtain ⟨I1, I2, I3⟩ := iter b m A' _ (acc ++ [x]) hT' (by simp [SPT.mk]) hB'
      simp only [List.length_append, List.length_singleton] at I1 I2 I3
      refine ⟨by rw [I1]; ring, fun k hk => ?_, fun k => ?_⟩
      · rw [I2 k (by omega), List.getD_append _ _ _ _ hk]
      · refine Fin.cases ?_ (fun k' => ?_) k
        · have e0 : ((ldlStep b)^[m] (mk m (fun i j => clip b (getE B (i + 1) (j + 1) -
              getE B (i + 1) 0 * getE B 0 (j + 1) / getE B 0 0)), acc ++ [x])).2.getD
              (acc.length + ((0 : Fin (m+1)) : ℕ)) (0, []) = x := by
            rw [Fin.val_zero, add_zero, I2 acc.length (by omega)]
            simp [List.getD_eq_getElem?_getD]
          rw [e0]
          refine ⟨?_, fun i hi => ?_⟩
          · rw [ldlP_D0 A hpos]; simp [hx, h00]
          · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred (by
                intro h; rw [h] at hi; simp at hi), by simp⟩
            simp only [Fin.val_succ, Fin.val_zero] at hi ⊢
            rw [show i'.val + 1 - 0 - 1 = i'.val by omega, hx, getV_mkV _ _ _ i'.isLt,
              hB _ _ (by omega) (by omega), h00, ldlP_L0 A hpos]
            rfl
        · have := I3 k'
          rw [show acc.length + ((Fin.succ k' : Fin (m+1)) : ℕ) = acc.length + 1 + k' by
            simp; ring]
          refine ⟨?_, fun i hi => ?_⟩
          · rw [this.1, ldlP_Ds A hpos]
          · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred (by
                intro h; rw [h] at hi; simp at hi), by simp⟩
            simp only [Fin.val_succ] at hi ⊢
            rw [show i'.val + 1 - (k'.val + 1) - 1 = i'.val - k'.val - 1 by omega,
              this.2 i' (by omega), ldlP_Ls A hpos]
    · 
      set A' : Matrix (Fin m) (Fin m) ℚ := fun i j => A i.succ j.succ with hA'
      set x : ℚ × List ℚ := (0, mkV m fun _ => 0) with hx
      have hstep : ldlStep b (B, acc) = (mk m (fun i j => getE B (i + 1) (j + 1)), acc ++ [x]) := by
        unfold ldlStep
        rw [if_neg (by simp [hBl]), if_neg (by rw [h00]; exact hpos)]
        simp [hBl, hx]
      have hT' : LTr (SPT.small b) m A' := hT.2.2 hpos
      have hB' : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
          getE (mk m (fun i j => getE B (i + 1) (j + 1))) i j = A' ⟨i, hi⟩ ⟨j, hj⟩ := by
        intro i j hi hj
        rw [getE_mk _ _ _ _ hi hj, hB _ _ (by omega) (by omega)]
        rfl
      rw [hstep]
      obtain ⟨I1, I2, I3⟩ := iter b m A' _ (acc ++ [x]) hT' (by simp [SPT.mk]) hB'
      simp only [List.length_append, List.length_singleton] at I1 I2 I3
      refine ⟨by rw [I1]; ring, fun k hk => ?_, fun k => ?_⟩
      · rw [I2 k (by omega), List.getD_append _ _ _ _ hk]
      · refine Fin.cases ?_ (fun k' => ?_) k
        · have e0 : ((ldlStep b)^[m] (mk m (fun i j => getE B (i + 1) (j + 1)),
              acc ++ [x])).2.getD (acc.length + ((0 : Fin (m+1)) : ℕ)) (0, []) = x := by
            rw [Fin.val_zero, add_zero, I2 acc.length (by omega)]
            simp [List.getD_eq_getElem?_getD]
          rw [e0]
          refine ⟨?_, fun i hi => ?_⟩
          · rw [ldlN_D0 A hpos]
          · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred (by
                intro h; rw [h] at hi; simp at hi), by simp⟩
            simp only [Fin.val_succ, Fin.val_zero] at hi ⊢
            rw [show i'.val + 1 - 0 - 1 = i'.val by omega, hx, getV_mkV _ _ _ i'.isLt,
              ldlN_L0 A hpos]
        · have := I3 k'
          rw [show acc.length + ((Fin.succ k' : Fin (m+1)) : ℕ) = acc.length + 1 + k' by
            simp; ring]
          refine ⟨?_, fun i hi => ?_⟩
          · rw [this.1, ldlN_Ds A hpos]
          · obtain ⟨i', rfl⟩ : ∃ i', i = Fin.succ i' := ⟨i.pred (by
                intro h; rw [h] at hi; simp at hi), by simp⟩
            simp only [Fin.val_succ] at hi ⊢
            rw [show i'.val + 1 - (k'.val + 1) - 1 = i'.val - k'.val - 1 by omega,
              this.2 i' (by omega), ldlN_Ls A hpos]
end LDLF
theorem ldl_eq (m : ℕ) (W : Matrix (Fin m) (Fin m) ℚ) (L H b : ℕ) (hL : 1 ≤ L)
    (hW : ∀ i j, ∃ z : ℤ, W i j * L = z ∧ |z| ≤ H)
    (hb : (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) ≤ 2 ^ b) :
    ldlRaw b (rawMat W) = (rawMat (T15.ldl m W).1, List.ofFn (T15.ldl m W).2) := by
  have hT := LDLF.ltr_small m W L H b hL hW hb
  have hlen := LDLF.length_rawMat W
  unfold ldlRaw
  rw [hlen]
  have hB : ∀ (i j : ℕ) (hi : i < m) (hj : j < m),
      getE (mk m (fun i j => clip b (getE (rawMat W) i j))) i j = W ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro i j hi hj
    rw [LDLF.getE_mk _ _ _ _ hi hj, LDLF.getE_rawMat W i j hi hj]
    exact LDLF.clip_of_small (LDLF.ltr_entries hT _ _)
  obtain ⟨-, -, I3⟩ := LDLF.iter b m W _ [] hT (by simp [SPT.mk]) hB
  simp only [List.length_nil, zero_add] at I3
  refine Prod.ext ?_ ?_
  · refine LDLF.mk_eq_rawMat _ _ (fun i k => ?_)
    have hl := LDLF.ldl_lower m W i k
    by_cases h1 : (i : ℕ) < k
    · rw [if_pos h1, hl.1 h1]
    · rw [if_neg h1]
      by_cases h2 : (i : ℕ) = k
      · rw [if_pos h2, hl.2 (Fin.ext h2)]
      · rw [if_neg h2]
        exact (I3 k).2 i (by omega)
  · exact LDLF.mkV_eq_ofFn _ _ (fun k => (I3 k).1)
namespace LDLPT
open Turing.MultiTapeTM.ComputableInPolyTime
open Encoding (encRat)
open SPT.PT (SL SM encM)
lemma small_mono {b b' : ℕ} (h : b ≤ b') {q : ℚ} (hq : SPT.small b q) : SPT.small b' q := by
  have h2 : (2 : ℚ) ^ b ≤ 2 ^ b' := pow_le_pow_right₀ (by norm_num) h
  exact ⟨hq.1.trans h2, hq.2.trans h2⟩
lemma num_bound {b : ℕ} {q : ℚ} (hq : SPT.small b q) : |(q.num : ℚ)| ≤ 2 ^ (2 * b) := by
  have e : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  rw [e, abs_mul, show (2 : ℚ) ^ (2 * b) = 2 ^ b * 2 ^ b by rw [← pow_add]; ring_nf]
  have hd : |(q.den : ℚ)| = q.den := abs_of_nonneg (by positivity)
  rw [hd]
  exact mul_le_mul hq.1 hq.2 (by positivity) (by positivity)
lemma small_div {b : ℕ} {a c : ℚ} (ha : SPT.small b a) (hc : SPT.small b c) :
    SPT.small (3 * b) (a / c) := by
  by_cases hc0 : c = 0
  · rw [hc0, div_zero]; exact SPT.PT.small_zero _
  have hcn : c.num ≠ 0 := Rat.num_ne_zero.mpr hc0
  refine SPT.Edm.Ht.small (K := 2 ^ (3 * b)) le_rfl ⟨a.num * c.den, a.den * c.num,
    mul_ne_zero (by exact_mod_cast a.den_nz) hcn, ?_, ?_, ?_⟩
  · have hcq : (c.num : ℚ) ≠ 0 := by exact_mod_cast hcn
    have hadq : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
    have hcdq : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
    have key : ∀ (p1 p2 q1 q2 : ℚ), q1 ≠ 0 → q2 ≠ 0 → p2 ≠ 0 →
        (p1 / q1) / (p2 / q2) * (q1 * p2) = p1 * q2 := by
      intro p1 p2 q1 q2 h1 h2 h3; field_simp
    have := key a.num c.num a.den c.den hadq hcdq hcq
    rw [Rat.num_div_den, Rat.num_div_den] at this
    push_cast
    exact this
  · have h1 := num_bound ha
    have h2 := hc.2
    have : |((a.num * c.den : ℤ) : ℚ)| ≤ ((2 ^ (3 * b) : ℕ) : ℚ) := by
      push_cast
      rw [abs_mul, show (2 : ℚ) ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b by rw [← pow_add]; ring_nf,
        abs_of_nonneg (show (0 : ℚ) ≤ c.den by positivity)]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  · have h1 := num_bound hc
    have h2 := ha.2
    have : |((a.den * c.num : ℤ) : ℚ)| ≤ ((2 ^ (3 * b) : ℕ) : ℚ) := by
      push_cast
      rw [abs_mul, show (2 : ℚ) ^ (3 * b) = 2 ^ b * 2 ^ (2 * b) by rw [← pow_add]; ring_nf,
        abs_of_nonneg (show (0 : ℚ) ≤ a.den by positivity)]
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    exact_mod_cast this
abbrev LState := RawMat × List (ℚ × List ℚ)
abbrev encS : LState ↪ List Bool := encPair encM (encList (encPair encRat (encList encRat)))
def LInv (b N i : ℕ) (st : LState) : Prop :=
  SM b N st.1 ∧ st.2.length ≤ i ∧ ∀ e ∈ st.2, SPT.small (3 * b) e.1 ∧ SL (3 * b) N e.2
lemma step_inv {b N i : ℕ} {st : LState} (h : LInv b N i st) : LInv b N (i + 1) (ldlStep b st) := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold ldlStep
  split_ifs with hl hp
  · exact ⟨h1, by omega, h3⟩
  · refine ⟨SPT.PT.mk_SM (by have := h1.1; omega) fun i j => SPT.PT.small_clip _ _,
      by simp; omega, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h3 e he
    · refine ⟨small_mono (by omega) (SPT.PT.getE_small h1 _ _),
        SPT.PT.mkV_SL (by have := h1.1; omega) fun j =>
          small_div (SPT.PT.getE_small h1 _ _) (SPT.PT.getE_small h1 _ _)⟩
  · refine ⟨SPT.PT.mk_SM (by have := h1.1; omega) fun i j => SPT.PT.getE_small h1 _ _,
      by simp; omega, fun e he => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h3 e he
    · exact ⟨SPT.PT.small_zero _, SPT.PT.mkV_SL (by have := h1.1; omega)
        fun _ => SPT.PT.small_zero _⟩
def ldlInit (b : ℕ) (W : RawMat) : LState := (mk W.length (fun i j => clip b (getE W i j)), [])
lemma init_inv (b : ℕ) (W : RawMat) : LInv b W.length 0 (ldlInit b W) :=
  ⟨SPT.PT.mk_SM le_rfl fun _ _ => SPT.PT.small_clip _ _, by simp [ldlInit], by simp [ldlInit]⟩
def sizeL (b N : ℕ) : ℕ :=
  2 * (N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
    N * (2 * (2 * (5 * (3 * b) + 6) + 1 + N * (2 * (5 * (3 * b) + 6) + 1)) + 1)
lemma inv_size {b N i : ℕ} {st : LState} (h : LInv b N i st) (hi : i ≤ N) :
    (encS st).length ≤ sizeL b N := by
  obtain ⟨h2, h3, h4⟩ := h
  have hB : (encM st.1).length ≤ N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1) :=
    (length_encList_le _ _ (fun r hr => SPT.PT.SL_len (h2.2 r hr))).trans
      (Nat.mul_le_mul_right _ h2.1)
  have hL : (encList (encPair encRat (encList encRat)) st.2).length ≤
      N * (2 * (2 * (5 * (3 * b) + 6) + 1 + N * (2 * (5 * (3 * b) + 6) + 1)) + 1) := by
    refine (length_encList_le _ _ (fun e he => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rw [length_encPair]
    have := SPT.PT.small_len (h4 e he).1
    have := SPT.PT.SL_len (h4 e he).2
    omega
  simp only [encS, length_encPair, sizeL]
  omega
theorem step_pt : ComputableInPolyTime (fun p : ℕ × LState => ldlStep p.1 p.2)
    (encPair encUnary encS) encS := by
  unfold ldlStep SPT.mk SPT.mkV
  fun_prop
theorem init_pt : ComputableInPolyTime (fun z : ℕ × RawMat => ldlInit z.1 z.2)
    (encPair encUnary encM) encS := by
  unfold ldlInit SPT.mk
  fun_prop
theorem sizeL_pb : PolyBounded (fun z : ℕ × RawMat => (encPair encUnary encM z).length)
    (fun z => sizeL z.1 z.2.length) := by
  have h : ComputableInPolyTime (fun z : ℕ × RawMat => sizeL z.1 z.2.length)
      (encPair encUnary encM) encUnary := by
    unfold sizeL; fun_prop
  exact h.polyBounded
theorem iter_pt : ComputableInPolyTime
    (fun z : ℕ × RawMat => (ldlStep z.1)^[z.2.length] (ldlInit z.1 z.2))
    (encPair encUnary encM) encS :=
  (iterateWith_spec (par := fun z : ℕ × RawMat => z.1) (fst _ _) (by fun_prop) init_pt step_pt
    (fun z i st => LInv z.1 z.2.length i st) (fun z => init_inv z.1 z.2)
    (fun z i st _ h => step_inv h) sizeL_pb (fun z i st hi h => inv_size h hi)).1
def ldlPost (n : ℕ) (fin : LState) : RawMat × List ℚ :=
  (mk n (fun i k => if i < k then 0 else if i = k then 1 else
      getV (fin.2.getD k (0, [])).2 (i - k - 1)),
    mkV n fun k => (fin.2.getD k (0, [])).1)
theorem post_pt : ComputableInPolyTime (fun p : ℕ × LState => ldlPost p.1 p.2)
    (encPair encUnary encS) (encPair encM (encList encRat)) := by
  unfold ldlPost SPT.mk SPT.mkV
  fun_prop
end LDLPT
theorem ldl_pt : ComputableInPolyTime (fun z : ℕ × RawMat => ldlRaw z.1 z.2)
    (encPair encUnary encRawMat) (encPair encRawMat (encList Encoding.encRat)) := by
  have h := LDLPT.post_pt.comp
    (g := fun z : ℕ × RawMat => (z.2.length, (ldlStep z.1)^[z.2.length] (LDLPT.ldlInit z.1 z.2)))
    ((by fun_prop : ComputableInPolyTime (fun z : ℕ × RawMat => z.2.length)
      (encPair encUnary SPT.PT.encM) encUnary).prod LDLPT.iter_pt)
  exact h
end RecGaussColoring.Main.T15R


end T15RAp17

section T15RAp18
open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)
namespace RecGaussColoring.Main.T15R
namespace THR
theorem thrBisect_iterate (c : ℚ) (n k : ℕ) :
    T15.thrBisect c n k = (thrStepR c n)^[k] (0, (T15.thrRad n : ℚ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl
theorem size_eq_min (n : ℕ) : Nat.size n = min n (Nat.log 2 n + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hs := Nat.size_pos.mpr hn
    have hlog : Nat.log 2 n = Nat.size n - 1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.lt_size.mp (by omega)
      · simpa only [Nat.sub_add_cancel hs] using Nat.lt_size_self n
    have := Nat.size_le_self n
    omega
theorem size_pt : ComputableInPolyTime Nat.size encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => min n (Nat.log 2 n + 1)) encUnary encUnary := by
    have := ComputableTidilyInPolyTime.unary_log_two
    fun_prop
  simpa only [← size_eq_min] using h
theorem thrRad_pt : ComputableInPolyTime T15.thrRad encUnary encUnary := by
  unfold T15.thrRad
  have := size_pt
  fun_prop
theorem thrTerms_pt : ComputableInPolyTime T15.thrTerms encUnary encUnary := by
  unfold T15.thrTerms
  have := size_pt
  have := thrRad_pt
  fun_prop
theorem thrSteps_pt : ComputableInPolyTime T15.thrSteps encUnary encUnary := by
  unfold T15.thrSteps
  have := size_pt
  have := thrRad_pt
  fun_prop
abbrev encNQ : ℕ × ℚ ↪ List Bool := encPair encUnary encRat
theorem tailApprox_pt : ComputableInPolyTime (fun p : ℕ × ℚ => T15.tailApprox p.1 p.2) encNQ encRat := by
  unfold T15.tailApprox
  have hn : ComputableInPolyTime (fun p : ℕ × ℚ => p.1) encNQ encUnary :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hx : ComputableInPolyTime (fun p : ℕ × ℚ => p.2) encNQ encRat :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hL := thrTerms_pt.comp hn
  have hT := SamplerPT.natUnary_rat (thrRad_pt.comp hn)
  have hS1 := SamplerPT.taylorS_pt.comp (g := fun p : ℕ × ℚ => (T15.thrTerms p.1, p.2)) (hL.prod hx)
  have hS2 := SamplerPT.taylorS_pt.comp
    (g := fun p : ℕ × ℚ => (T15.thrTerms p.1, (T15.thrRad p.1 : ℚ))) (hL.prod hT)
  have h1 : ComputableInPolyTime (fun _ : ℕ × ℚ => (1 : ℚ)) encNQ encRat := ComputableInPolyTime.const _
  have h2 : ComputableInPolyTime (fun _ : ℕ × ℚ => (2 : ℚ)) encNQ encRat := ComputableInPolyTime.const _
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' h1 (ComputableInPolyTime.rat_div' hS1 hS2)) h2
theorem thrTest_pt (c : ℚ) : ComputableInPolyTime (fun p : ℕ × ℚ => T15.thrTest c p.1 p.2) encNQ encBool := by
  unfold T15.thrTest
  have hn : ComputableInPolyTime (fun p : ℕ × ℚ => p.1) encNQ encUnary :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hnq := SamplerPT.natUnary_rat hn
  have hd : ComputableInPolyTime (fun _ : ℕ × ℚ => c.den) encNQ encUnary := ComputableInPolyTime.const _
  have hE : ComputableInPolyTime (fun _ : ℕ × ℚ => T15.thrExp c) encNQ encUnary := ComputableInPolyTime.const _
  have h0 : ComputableInPolyTime (fun _ : ℕ × ℚ => (0 : ℚ)) encNQ encRat := ComputableInPolyTime.const _
  have h1 : ComputableInPolyTime (fun _ : ℕ × ℚ => (1 : ℚ)) encNQ encRat := ComputableInPolyTime.const _
  have hm := ComputableInPolyTime.rat_max' h0 tailApprox_pt
  have hp1 := SamplerPT.rat_pow_pt.comp (g := fun p : ℕ × ℚ => ((p.1 : ℚ), c.den)) (hnq.prod hd)
  have hp2 := SamplerPT.rat_pow_pt.comp
    (g := fun p : ℕ × ℚ => (max 0 (T15.tailApprox p.1 p.2), T15.thrExp c)) (hm.prod hE)
  exact ComputableInPolyTime.rat_le' h1 (ComputableInPolyTime.rat_mul' hp1 hp2)
theorem thrStepR_pt (c : ℚ) : ComputableInPolyTime (fun p : ℕ × (ℚ × ℚ) => thrStepR c p.1 p.2)
    (encPair encUnary (encPair encRat encRat)) (encPair encRat encRat) := by
  unfold thrStepR
  have hn : ComputableInPolyTime (fun p : ℕ × (ℚ × ℚ) => p.1) (encPair encUnary (encPair encRat encRat)) encUnary :=
    ComputableInPolyTime.fst' ComputableInPolyTime.id'
  have hlo : ComputableInPolyTime (fun p : ℕ × (ℚ × ℚ) => p.2.1) (encPair encUnary (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have hhi : ComputableInPolyTime (fun p : ℕ × (ℚ × ℚ) => p.2.2) (encPair encUnary (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
  have h2 : ComputableInPolyTime (fun _ : ℕ × (ℚ × ℚ) => (2 : ℚ)) (encPair encUnary (encPair encRat encRat)) encRat :=
    ComputableInPolyTime.const _
  have hm := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' hlo hhi) h2
  have ht := (thrTest_pt c).comp (g := fun p : ℕ × (ℚ × ℚ) => (p.1, (p.2.1 + p.2.2) / 2)) (hn.prod hm)
  exact ComputableInPolyTime.ite' ht (hm.prod hhi) (hlo.prod hm)
def dInv (T i : ℕ) (s : ℚ × ℚ) : Prop :=
  ∃ A B : ℤ, s = ((A : ℚ) / (2 : ℚ) ^ i, (B : ℚ) / (2 : ℚ) ^ i) ∧ A.natAbs ≤ T * 2 ^ i ∧ B.natAbs ≤ T * 2 ^ i
lemma dInv_zero (T : ℕ) : dInv T 0 (0, (T : ℚ)) :=
  ⟨0, T, by simp, by simp, by simp⟩
lemma dInv_step (T i : ℕ) (c : ℚ) (n : ℕ) (s : ℚ × ℚ) (h : dInv T i s) :
    dInv T (i + 1) (thrStepR c n s) := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have hm : ((A : ℚ) / 2 ^ i + (B : ℚ) / 2 ^ i) / 2 = ((A + B : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2A : (A : ℚ) / 2 ^ i = ((2 * A : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have h2B : (B : ℚ) / 2 ^ i = ((2 * B : ℤ) : ℚ) / 2 ^ (i + 1) := by
    push_cast; rw [pow_succ]; field_simp
  have hAB : (A + B).natAbs ≤ T * 2 ^ (i + 1) := by
    have := Int.natAbs_add_le A B; rw [pow_succ]; nlinarith
  have hA2 : (2 * A).natAbs ≤ T * 2 ^ (i + 1) := by
    rw [Int.natAbs_mul, pow_succ]; simp; nlinarith
  have hB2 : (2 * B).natAbs ≤ T * 2 ^ (i + 1) := by
    rw [Int.natAbs_mul, pow_succ]; simp; nlinarith
  unfold thrStepR
  simp only
  rw [hm]
  split_ifs
  · exact ⟨A + B, 2 * B, by rw [h2B], hAB, hB2⟩
  · exact ⟨2 * A, A + B, by rw [h2A], hA2, hAB⟩
lemma length_dInv (T i : ℕ) (s : ℚ × ℚ) (h : dInv T i s) :
    (encPair encRat encRat s).length ≤ 9 * (T + i) + 20 := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have h1 := SamplerPT.length_encRat_dyadic A i T hA
  have h2 := SamplerPT.length_encRat_dyadic B i T hB
  rw [length_encPair]
  dsimp only
  omega
lemma size_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le_self n
end THR
open THR in
theorem thresh_eq (c : ℚ) (n : ℕ) : threshR c n = T15.thresh c n := by
  unfold threshR T15.thresh
  rw [thrBisect_iterate]
open THR in
theorem thresh_pt (c : ℚ) : ComputableInPolyTime (threshR c) encUnary Encoding.encRat := by
  unfold threshR
  have hpar : ComputableTidilyInPolyTime (fun n : ℕ => n) encUnary encUnary := ComputableTidilyInPolyTime.id'
  have hcount : ComputableTidilyInPolyTime T15.thrSteps encUnary encUnary := thrSteps_pt.tidy
  have hT : ComputableInPolyTime (fun n : ℕ => (T15.thrRad n : ℚ)) encUnary encRat :=
    SamplerPT.natUnary_rat thrRad_pt
  have hinit : ComputableTidilyInPolyTime (fun n : ℕ => ((0 : ℚ), (T15.thrRad n : ℚ))) encUnary
      (encPair encRat encRat) :=
    ((ComputableInPolyTime.const (0 : ℚ)).prod hT).tidy
  have h := (ComputableTidilyInPolyTime.iterateWith_spec hpar hcount hinit (thrStepR_pt c).tidy
    (fun n i s => dInv (T15.thrRad n) i s)
    (fun n => dInv_zero _)
    (fun n i s _ hs => dInv_step _ _ _ _ _ hs)
    (size := fun n : ℕ => 9 * (T15.thrRad n + T15.thrSteps n) + 20)
    (PolyBounded.of_forall_le 200 1 (fun n => by
      have := size_le n
      simp only [encUnary_apply, T15.thrSteps, T15.thrRad, List.length_replicate, pow_one]
      omega))
    (fun n i s hi hs => (length_dInv _ _ _ hs).trans (by omega))).1
  exact ComputableInPolyTime.of_tidy ((ComputableTidilyInPolyTime.fst encRat encRat).comp h)
end RecGaussColoring.Main.T15R


end T15RAp18

section T15RAp19
open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)
namespace RecGaussColoring.Main.T15R
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
namespace TRI
abbrev encA : List (List Bool) ↪ List Bool := encList (encList encBool)
abbrev encPr : ℕ × ℕ ↪ List Bool := encPair encUnary encUnary
variable {γ : Type} {enc : γ ↪ List Bool}
theorem getB_pt : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => getB p.1 p.2.1 p.2.2)
    (encPair encA (encPair encUnary encUnary)) encBool := by
  unfold getB
  fun_prop
theorem edgeR_pt : ComputableInPolyTime (fun p : List (List Bool) × ℕ × ℕ => edgeR p.1 p.2.1 p.2.2)
    (encPair encA (encPair encUnary encUnary)) encBool := by
  unfold edgeR getB
  fun_prop
@[fun_prop] theorem edgeR_pt' {A : γ → List (List Bool)} {i j : γ → ℕ}
    (hA : ComputableInPolyTime A enc encA) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => edgeR (A x) (i x) (j x)) enc encBool :=
  edgeR_pt.comp (g := fun x => (A x, i x, j x)) (hA.prod (hi.prod hj))
theorem isMatchedR_pt : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => isMatchedR p.1 p.2)
    (encPair (encList encPr) encUnary) encBool := by
  unfold isMatchedR
  fun_prop
@[fun_prop] theorem isMatchedR_pt' {M : γ → List (ℕ × ℕ)} {i : γ → ℕ}
    (hM : ComputableInPolyTime M enc (encList encPr)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => isMatchedR (M x) (i x)) enc encBool :=
  isMatchedR_pt.comp (g := fun x => (M x, i x)) (hM.prod hi)
theorem getBV_pt : ComputableInPolyTime (fun p : List Bool × ℕ => getBV p.1 p.2)
    (encPair (encList encBool) encUnary) encBool := by
  unfold getBV
  fun_prop
@[fun_prop] theorem getBV_pt' {v : γ → List Bool} {i : γ → ℕ}
    (hv : ComputableInPolyTime v enc (encList encBool)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => getBV (v x) (i x)) enc encBool :=
  getBV_pt.comp (g := fun x => (v x, i x)) (hv.prod hi)
theorem pairsR_pt : ComputableInPolyTime (fun n : ℕ => pairsR n) encUnary (encList encPr) := by
  unfold pairsR
  fun_prop
theorem mem_pairsR {n : ℕ} {e : ℕ × ℕ} (h : e ∈ pairsR n) : e.1 < n ∧ e.2 < n := by
  unfold pairsR at h
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, j, hj, rfl⟩ := h
  exact ⟨hi, hj⟩
def gStep (_n : ℕ) (A : List (List Bool)) (sel : List Bool) (M : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    List (ℕ × ℕ) :=
  if decide (e.1 < e.2) && getBV sel e.1 && getBV sel e.2 && edgeR A e.1 e.2 &&
      !isMatchedR M e.1 && !isMatchedR M e.2 then M ++ [e] else M
theorem greedyR_eq (n : ℕ) (A : List (List Bool)) (sel : List Bool) :
    greedyR n A sel = (pairsR n).foldl (gStep n A sel) [] := rfl
theorem greedyR_pt {n : γ → ℕ} {A : γ → List (List Bool)} {sel : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encA)
    (hsel : ComputableInPolyTime sel enc (encList encBool)) :
    ComputableInPolyTime (fun x => greedyR (n x) (A x) (sel x)) enc (encList encPr) := by
  simp only [greedyR_eq]
  have hl : ComputableInPolyTime (fun x => pairsR (n x)) enc (encList encPr) := pairsR_pt.comp hn
  have hinit : ComputableInPolyTime (fun _ : γ => ([] : List (ℕ × ℕ))) enc (encList encPr) :=
    ComputableInPolyTime.const _
  have hstep : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      gStep (n p.1.1) (A p.1.1) (sel p.1.1) p.1.2 p.2)
      (encPair (encPair enc (encList encPr)) encPr) (encList encPr) := by
    unfold gStep
    have hA' : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => A p.1.1)
      (encPair (encPair enc (encList encPr)) encPr) encA := by fun_prop
    have hs' : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => sel p.1.1)
      (encPair (encPair enc (encList encPr)) encPr) (encList encBool) := by fun_prop
    have hM : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      (encPair (encPair enc (encList encPr)) encPr) (encList encPr) := by fun_prop
    have h1 : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1)
      (encPair (encPair enc (encList encPr)) encPr) encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2)
      (encPair (encPair enc (encList encPr)) encPr) encUnary := by fun_prop
    have he : ComputableInPolyTime (fun p : (γ × List (ℕ × ℕ)) × (ℕ × ℕ) => p.2)
      (encPair (encPair enc (encList encPr)) encPr) encPr := by fun_prop
    fun_prop
  have hg : ComputableInPolyTime (fun x => 6 * n x + 3) enc encUnary := by fun_prop
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encPr) (encL := encList encPr)
    (step := fun x M e => gStep (n x) (A x) (sel x) M e)
    hinit ⟨hl, hstep, inferInstance, inferInstance⟩ ⟨hg.polyBounded, fun x M e he => by
      have := mem_pairsR he
      unfold gStep
      split_ifs
      · simp only [encList_append, List.length_append, encList_cons, encList_nil, length_frame,
          encPair_apply, encUnary_apply, List.length_replicate, List.append_nil]
        omega
      · omega⟩
theorem kmsRaw_pt {n : γ → ℕ} {A : γ → List (List Bool)} {sel : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encA)
    (hsel : ComputableInPolyTime sel enc (encList encBool)) :
    ComputableInPolyTime (fun x => kmsRaw (n x) (A x) (sel x)) enc (encList encBool) := by
  unfold kmsRaw
  have hl : ComputableInPolyTime (fun x => List.range (n x)) enc (encList encUnary) := by fun_prop
  have hf : ComputableInPolyTime (fun p : γ × ℕ => getBV (sel p.1) p.2 && !isMatchedR (greedyR (n p.1) (A p.1) (sel p.1)) p.2)
      (encPair enc encUnary) encBool := by
    have hn' : ComputableInPolyTime (fun p : γ × ℕ => n p.1) (encPair enc encUnary) encUnary := by fun_prop
    have hA' : ComputableInPolyTime (fun p : γ × ℕ => A p.1) (encPair enc encUnary) encA := by fun_prop
    have hs' : ComputableInPolyTime (fun p : γ × ℕ => sel p.1) (encPair enc encUnary) (encList encBool) := by fun_prop
    have hg := greedyR_pt hn' hA' hs'
    fun_prop
  exact ComputableInPolyTime.mapWithInput (f := fun x i => getBV (sel x) i && !isMatchedR (greedyR (n x) (A x) (sel x)) i) hl hf
theorem word_pt {w : γ → List Bool} {off b : γ → ℕ}
    (hw : ComputableInPolyTime w enc encBits) (hoff : ComputableInPolyTime off enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => (List.range (b x)).map fun j => (w x).getD (off x + j) false) enc encBits := by
  have hl : ComputableInPolyTime (fun x => List.range (b x)) enc (encList encUnary) := by fun_prop
  have hf : ComputableInPolyTime (fun p : γ × ℕ => (w p.1).getD (off p.1 + p.2) false)
      (encPair enc encUnary) encBool := by
    have hw' : ComputableInPolyTime (fun p : γ × ℕ => w p.1) (encPair enc encUnary) encBits := by fun_prop
    have ho' : ComputableInPolyTime (fun p : γ × ℕ => off p.1 + p.2) (encPair enc encUnary) encUnary := by fun_prop
    have h0 : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD p.2 false) (encPair encBits encUnary) encBool := by
      fun_prop
    exact h0.comp (g := fun p : γ × ℕ => (w p.1, off p.1 + p.2)) (hw'.prod ho')
  have hm := ComputableInPolyTime.mapWithInput (f := fun x j => (w x).getD (off x + j) false) hl hf
  exact (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.listToBits).comp hm
theorem gaussVecR_pt {n b : γ → ℕ} {w : γ → List Bool} {off : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) (hoff : ComputableInPolyTime off enc encUnary) :
    ComputableInPolyTime (fun x => gaussVecR (n x) (b x) (w x) (off x)) enc (encList encRat) := by
  unfold gaussVecR mkV
  have hl : ComputableInPolyTime (fun x => List.range (n x)) enc (encList encUnary) := by fun_prop
  have hf : ComputableInPolyTime (fun p : γ × ℕ => SamplerPT.samplerW
      ((List.range (b p.1)).map fun j => (w p.1).getD (off p.1 + p.2 * b p.1 + j) false))
      (encPair enc encUnary) encRat := by
    have hw' : ComputableInPolyTime (fun p : γ × ℕ => w p.1) (encPair enc encUnary) encBits := by fun_prop
    have ho' : ComputableInPolyTime (fun p : γ × ℕ => off p.1 + p.2 * b p.1) (encPair enc encUnary) encUnary := by
      fun_prop
    have hb' : ComputableInPolyTime (fun p : γ × ℕ => b p.1) (encPair enc encUnary) encUnary := by fun_prop
    exact (ComputableInPolyTime.of_tidy SamplerPT.samplerW_pt).comp (word_pt hw' ho' hb')
  exact ComputableInPolyTime.mapWithInput hl hf
abbrev encM : RawMat ↪ List Bool := encList (encList encRat)
theorem trialSetRaw_pt {n : γ → ℕ} {A : γ → List (List Bool)} {M : γ → RawMat} {t : γ → ℚ}
    {b : γ → ℕ} {w : γ → List Bool} {off : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hA : ComputableInPolyTime A enc encA)
    (hM : ComputableInPolyTime M enc encM) (ht : ComputableInPolyTime t enc encRat)
    (hb : ComputableInPolyTime b enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) (hoff : ComputableInPolyTime off enc encUnary) :
    ComputableInPolyTime (fun x => trialSetRaw (n x) (A x) (M x) (t x) (b x) (w x) (off x)) enc
      (encList encBool) := by
  unfold trialSetRaw
  apply kmsRaw_pt hn hA
  have hg := gaussVecR_pt hn hb hw hoff
  have hl : ComputableInPolyTime (fun x => List.range (n x)) enc (encList encUnary) := by fun_prop
  have hf : ComputableInPolyTime (fun p : γ × ℕ => decide (t p.1 ≤ ((List.range (n p.1)).map fun k =>
      getE (M p.1) p.2 k * getV (gaussVecR (n p.1) (b p.1) (w p.1) (off p.1)) k).sum))
      (encPair enc encUnary) encBool := by
    have hg' : ComputableInPolyTime (fun p : γ × ℕ => gaussVecR (n p.1) (b p.1) (w p.1) (off p.1))
      (encPair enc encUnary) (encList encRat) := hg.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hM' : ComputableInPolyTime (fun p : γ × ℕ => M p.1) (encPair enc encUnary) encM := by fun_prop
    have ht' : ComputableInPolyTime (fun p : γ × ℕ => t p.1) (encPair enc encUnary) encRat := by fun_prop
    have hi : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair enc encUnary) encUnary := by fun_prop
    have hl' : ComputableInPolyTime (fun p : γ × ℕ => List.range (n p.1)) (encPair enc encUnary)
      (encList encUnary) := by fun_prop
    have hin : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
        getE (M q.1.1) q.1.2 q.2 * getV (gaussVecR (n q.1.1) (b q.1.1) (w q.1.1) (off q.1.1)) q.2)
        (encPair (encPair enc encUnary) encUnary) encRat := by
      have hM'' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => M q.1.1)
        (encPair (encPair enc encUnary) encUnary) encM := by fun_prop
      have hg'' : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => gaussVecR (n q.1.1) (b q.1.1) (w q.1.1) (off q.1.1))
        (encPair (encPair enc encUnary) encUnary) (encList encRat) :=
        hg'.comp (ComputableInPolyTime.fst' ComputableInPolyTime.id')
      have h1 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.1.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := by fun_prop
      have h2 : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => q.2)
        (encPair (encPair enc encUnary) encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.rat_mul' (SPT.PT.getE_pt' hM'' h1 h2) (SPT.PT.getV_pt' hg'' h2)
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun p k => getE (M p.1) p.2 k * getV (gaussVecR (n p.1) (b p.1) (w p.1) (off p.1)) k) hl' hin
    exact ComputableInPolyTime.rat_le' ht' (ComputableInPolyTime.rat_sum' hmap)
  exact ComputableInPolyTime.mapWithInput hl hf
theorem size_eq_min (n : ℕ) : Nat.size n = min n (Nat.log 2 n + 1) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hs := Nat.size_pos.mpr hn
    have hlog : Nat.log 2 n = Nat.size n - 1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact Nat.lt_size.mp (by omega)
      · simpa only [Nat.sub_add_cancel hs] using Nat.lt_size_self n
    have := Nat.size_le_self n
    omega
theorem size_pt : ComputableInPolyTime Nat.size encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => min n (Nat.log 2 n + 1)) encUnary encUnary := by
    have := ComputableTidilyInPolyTime.unary_log_two
    fun_prop
  simpa only [← size_eq_min] using h
theorem length_trialSetRaw (n : ℕ) (A : List (List Bool)) (M : RawMat) (t : ℚ) (b : ℕ) (w : List Bool)
    (off : ℕ) : (trialSetRaw n A M t b w off).length = n := by
  simp [trialSetRaw, kmsRaw]
theorem length_encBools (v : List Bool) : (encList encBool v).length = 3 * v.length := by
  rw [length_encList]
  induction v with
  | nil => simp
  | cons a v ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; simp [encBool_apply]; ring
abbrev EZ : (((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList (encList encBool))) (encPair encRawMat Encoding.encRat)) encBits
def tStep (z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) (acc : List Bool) (r : ℕ) : List Bool :=
  if countR acc < countR (trialSetRaw z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 (T15.sampBits z.1.1.1) z.2
      (r * T15.trialCoins z.1.1.1))
  then trialSetRaw z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 (T15.sampBits z.1.1.1) z.2 (r * T15.trialCoins z.1.1.1)
  else acc
theorem trials_fold_pt : ComputableInPolyTime
    (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      (List.range (T15.numTrials z.1.1.1)).foldl (tStep z) (List.replicate z.1.1.1 false))
    EZ (encList encBool) := by
  have hn : ComputableInPolyTime (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool => z.1.1.1)
    EZ encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      List.range (T15.numTrials z.1.1.1)) EZ (encList encUnary) := by
    unfold T15.numTrials; fun_prop
  have hinit : ComputableInPolyTime (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      List.replicate z.1.1.1 false) EZ (encList encBool) := by fun_prop
  have hstep : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      tStep p.1.1 p.1.2 p.2) (encPair (encPair EZ (encList encBool)) encUnary) (encList encBool) := by
    unfold tStep
    have hn' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.1.1.1.1) (encPair (encPair EZ (encList encBool)) encUnary) encUnary := by fun_prop
    have hA' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.1.1.1.2) (encPair (encPair EZ (encList encBool)) encUnary) encA := by fun_prop
    have hM' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.1.1.2.1) (encPair (encPair EZ (encList encBool)) encUnary) encM := by fun_prop
    have ht' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.1.1.2.2) (encPair (encPair EZ (encList encBool)) encUnary) encRat := by fun_prop
    have hw' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.1.2) (encPair (encPair EZ (encList encBool)) encUnary) encBits := by fun_prop
    have hacc : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.1.2) (encPair (encPair EZ (encList encBool)) encUnary) (encList encBool) := by fun_prop
    have hsz := size_pt.comp hn'
    have hb' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      T15.sampBits p.1.1.1.1.1) (encPair (encPair EZ (encList encBool)) encUnary) encUnary := by
      unfold T15.sampBits; fun_prop
    have ho' : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      p.2 * T15.trialCoins p.1.1.1.1.1) (encPair (encPair EZ (encList encBool)) encUnary) encUnary := by
      unfold T15.trialCoins; fun_prop
    have hts := trialSetRaw_pt hn' hA' hM' ht' hb' hw' ho'
    have hc1 : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      countR p.1.2) (encPair (encPair EZ (encList encBool)) encUnary) encUnary := by unfold countR; fun_prop
    have hc2 : ComputableInPolyTime (fun p : ((((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool) × List Bool) × ℕ =>
      countR (trialSetRaw p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 (T15.sampBits p.1.1.1.1.1) p.1.1.2
        (p.2 * T15.trialCoins p.1.1.1.1.1))) (encPair (encPair EZ (encList encBool)) encUnary) encUnary := by
      unfold countR; fun_prop
    exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.unary_lt' hc1 hc2) hts hacc
  have hg : ComputableInPolyTime (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool => 3 * z.1.1.1)
    EZ encUnary := by fun_prop
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := tStep) hinit ⟨hl, hstep, inferInstance, inferInstance⟩ ⟨hg.polyBounded, fun z acc r _ => by
      unfold tStep
      split_ifs
      · rw [length_encBools, length_encBools, length_trialSetRaw]; omega
      · omega⟩
theorem trials_pt_aux : ComputableInPolyTime
    (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      trialsRaw z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) EZ (encList encIntBin) := by
  have h := trials_fold_pt
  have e : (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      trialsRaw z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2) = fun z =>
      ((List.range (T15.numTrials z.1.1.1)).foldl (tStep z) (List.replicate z.1.1.1 false)).map
        (fun b => if b = true then (1 : ℤ) else 0) := by
    funext z; rfl
  rw [e]
  fun_prop
end TRI
namespace TRIE
def toN {n : ℕ} (e : Fin n × Fin n) : ℕ × ℕ := (e.1.val, e.2.val)
theorem range_eq_map (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  simp
theorem pairsR_eq (n : ℕ) : pairsR n = (T15.pairsList n).map toN := by
  unfold pairsR T15.pairsList
  rw [range_eq_map, List.flatMap_map, List.map_flatMap]
  congr 1
  funext i
  rw [List.map_map, List.map_map]
  rfl
theorem getBV_ofFn {n : ℕ} (f : Fin n → Bool) (i : Fin n) : getBV (List.ofFn f) i.val = f i := by
  unfold getBV
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem isMatchedR_map {n : ℕ} (M : List (Fin n × Fin n)) (i : Fin n) :
    isMatchedR (M.map toN) i.val = T15.isMatched M i := by
  unfold isMatchedR T15.isMatched
  rw [List.any_map]
  congr 1
  funext e
  simp [toN, Fin.val_inj]
theorem edgeR_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) (i j : Fin n) :
    edgeR A i.val j.val = T15.edge adj i j := by
  unfold edgeR T15.edge
  rw [hA _ _ i.isLt j.isLt, hA _ _ j.isLt i.isLt]
  simp [Fin.val_inj]
theorem greedyR_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) (sel : Fin n → Bool) :
    greedyR n A (List.ofFn sel) = (T15.greedyMatching adj sel).map toN := by
  unfold greedyR T15.greedyMatching
  rw [pairsR_eq, List.foldl_map]
  have key : ∀ (l : List (Fin n × Fin n)) (M : List (Fin n × Fin n)),
      l.foldl (fun (M' : List (ℕ × ℕ)) (e : Fin n × Fin n) =>
        if decide ((toN e).1 < (toN e).2) && getBV (List.ofFn sel) (toN e).1 &&
            getBV (List.ofFn sel) (toN e).2 && edgeR A (toN e).1 (toN e).2 &&
            !isMatchedR M' (toN e).1 && !isMatchedR M' (toN e).2 then M' ++ [toN e] else M')
        (M.map toN) =
      (l.foldl (fun M' e =>
        if decide (e.1 < e.2) && sel e.1 && sel e.2 && T15.edge adj e.1 e.2 &&
          !T15.isMatched M' e.1 && !T15.isMatched M' e.2 then M' ++ [e] else M') M).map toN := by
    intro l
    induction l with
    | nil => intro M; rfl
    | cons e l ih =>
      intro M
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      simp only [toN, getBV_ofFn, isMatchedR_map, edgeR_eq adj A hA, Fin.lt_def]
      split_ifs <;> first | contradiction | simp [toN]
  exact key _ []
theorem kmsRaw_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩) (sel : Fin n → Bool) :
    kmsRaw n A (List.ofFn sel) = List.ofFn (T15.kmsRound adj sel) := by
  unfold kmsRaw T15.kmsRound
  rw [greedyR_eq adj A hA, range_eq_map, List.map_map,
    List.ofFn_eq_map (f := fun i => sel i && !T15.isMatched (T15.greedyMatching adj sel) i)]
  congr 1
  funext i
  simp only [Function.comp, getBV_ofFn, isMatchedR_map]
theorem range_map_ofFn (b : ℕ) (g : ℕ → Bool) :
    (List.range b).map g = List.ofFn (fun j : Fin b => g j.val) := by
  rw [range_eq_map, List.map_map, List.ofFn_eq_map]
  rfl
theorem getV_gaussVecR (n b : ℕ) (w : List Bool) (off : ℕ) (k : Fin n) :
    getV (gaussVecR n b w off) k.val = T15.gaussVec n b (fun i => w.getD i false) off k := by
  unfold gaussVecR mkV getV T15.gaussVec
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_map, List.getElem_range]
  rw [range_map_ofFn, SamplerPT.samplerW_spec]
theorem getE_rawMat {n : ℕ} (Mt : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n) :
    getE (rawMat Mt) i.val k.val = Mt i k := by
  simp [getE, rawMat, List.getD_eq_getElem?_getD]
theorem list_sum_fin {n : ℕ} (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k.val := by
  rw [Fin.sum_univ_eq_sum_range f n]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem trialSetRaw_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩)
    (Mt : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) (b : ℕ) (w : List Bool) (off : ℕ) :
    trialSetRaw n A (rawMat Mt) t b w off =
      List.ofFn (T15.trialSet adj Mt t b (fun i => w.getD i false) off) := by
  unfold trialSetRaw T15.trialSet
  have hsel : ((List.range n).map fun i =>
      decide (t ≤ ((List.range n).map fun k => getE (rawMat Mt) i k * getV (gaussVecR n b w off) k).sum)) =
      List.ofFn (fun i : Fin n => decide (t ≤ ∑ k, Mt i k * T15.gaussVec n b (fun i => w.getD i false) off k)) := by
    rw [range_map_ofFn]
    congr 1
    funext i
    rw [list_sum_fin]
    simp only [getE_rawMat, getV_gaussVecR]
  rw [hsel, kmsRaw_eq adj A hA]
theorem countR_ofFn {n : ℕ} (f : Fin n → Bool) : countR (List.ofFn f) = T15.setCard f := by
  unfold countR T15.setCard
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, Fin.univ_def]
  simp [Finset.filter, List.countP_eq_length_filter]
  rfl
end TRIE
open TRIE in
theorem trials_eq (n : ℕ) (adj : Fin n → Fin n → Bool) (A : List (List Bool))
    (hA : ∀ (i j : ℕ) (hi : i < n) (hj : j < n), getB A i j = adj ⟨i, hi⟩ ⟨j, hj⟩)
    (Mt : Matrix (Fin n) (Fin n) ℚ) (t : ℚ) (w : List Bool) :
    trialsRaw n A (rawMat Mt) t w =
      (let best := (List.range (T15.numTrials n)).foldl
        (fun (acc : Fin n → Bool) r =>
          let S := T15.trialSet adj Mt t (T15.sampBits n) (fun i => w.getD i false)
            (r * T15.trialCoins n)
          if T15.setCard acc < T15.setCard S then S else acc) (fun _ => false)
      (List.finRange n).map fun i => if best i then 1 else 0) := by
  unfold trialsRaw
  have key : ∀ (l : List ℕ) (f : Fin n → Bool),
      l.foldl (fun acc r =>
        if countR acc < countR (trialSetRaw n A (rawMat Mt) t (T15.sampBits n) w (r * T15.trialCoins n))
        then trialSetRaw n A (rawMat Mt) t (T15.sampBits n) w (r * T15.trialCoins n) else acc)
        (List.ofFn f) =
      List.ofFn (l.foldl (fun (acc : Fin n → Bool) r =>
          if T15.setCard acc < T15.setCard (T15.trialSet adj Mt t (T15.sampBits n) (fun i => w.getD i false)
            (r * T15.trialCoins n))
          then T15.trialSet adj Mt t (T15.sampBits n) (fun i => w.getD i false) (r * T15.trialCoins n)
          else acc) f) := by
    intro l
    induction l with
    | nil => intro f; rfl
    | cons r l ih =>
      intro f
      simp only [List.foldl_cons]
      rw [← ih]
      congr 1
      rw [trialSetRaw_eq adj A hA, countR_ofFn, countR_ofFn]
      split_ifs <;> rfl
  have hinit : List.replicate n false = List.ofFn (fun _ : Fin n => false) := by
    simp
  rw [hinit, key]
  simp only [List.ofFn_eq_map, List.map_map]
  rfl
theorem trials_pt : ComputableInPolyTime
    (fun z : ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool =>
      trialsRaw z.1.1.1 z.1.1.2 z.1.2.1 z.1.2.2 z.2)
    (encPair (encPair (encPair encUnary (encList (encList encBool))) (encPair encRawMat Encoding.encRat))
      encBits) (encList encIntBin) :=
  TRI.trials_pt_aux
end RecGaussColoring.Main.T15R


end T15RAp19

section T15RAp20
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
namespace RecGaussColoring.Main.T15R
open SPT (getE getV mk mkV clip psdRaw cutR sqrtLowR)
namespace CMP
theorem unary_bin : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  .of_tidy ComputableTidilyInPolyTime.unary_to_binary
theorem slotsR_pt : ComputableInPolyTime slotsR encUnary (encList (encPair encUnary encUnary)) := by
  unfold slotsR
  fun_prop
theorem mR_pt : ComputableInPolyTime mR encUnary encUnary := by
  unfold mR; have := slotsR_pt; fun_prop
theorem sampBits_pt : ComputableInPolyTime T15.sampBits encUnary encUnary := by
  unfold T15.sampBits
  have h1 : ComputableInPolyTime (fun n : ℕ => n.size) encUnary encUnary := binary_size.comp unary_bin
  have h12 : ComputableInPolyTime (fun _ : ℕ => (12:ℕ)) encUnary encUnary := .const 12
  fun_prop
theorem unaryCast_pt : ComputableInPolyTime (fun n : ℕ => (n : ℚ)) encUnary Encoding.encRat :=
  rat_natCast' unary_bin
theorem natCeil_pt : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) Encoding.encRat encNat := by
  have h : ComputableInPolyTime (fun q : ℚ => (-⌊-q⌋).toNat) Encoding.encRat encNat :=
    intBin_toNat.comp (.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp (rat_floor' (rat_neg' id')).tidy))
  refine h.of_enc_eq fun q => ?_
  rw [Int.floor_neg, neg_neg, Int.ceil_toNat]
theorem volRatioR_eq (n : ℕ) : volRatioR n =
    (4 * (mR n : ℚ) + 4) * (4 * ((((n : ℚ) + 1) * ((n : ℚ) + 1)) * (((n : ℚ) + 1) * ((n : ℚ) + 1)))) := by
  unfold volRatioR initRadSqR T15.ballRad T15.eta
  have : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring
theorem volRatioR_pt : ComputableInPolyTime volRatioR encUnary Encoding.encRat := by
  have hm : ComputableInPolyTime (fun n : ℕ => (mR n : ℚ)) encUnary Encoding.encRat :=
    unaryCast_pt.comp mR_pt
  have h1 : ComputableInPolyTime (fun n : ℕ => (n : ℚ) + 1) encUnary Encoding.encRat :=
    rat_add' unaryCast_pt (.const 1)
  have h2 : ComputableInPolyTime (fun n : ℕ => ((n : ℚ) + 1) * ((n : ℚ) + 1)) encUnary Encoding.encRat :=
    rat_mul' h1 h1
  have h4 : ComputableInPolyTime (fun n : ℕ => 4 * ((((n : ℚ) + 1) * ((n : ℚ) + 1)) *
      (((n : ℚ) + 1) * ((n : ℚ) + 1)))) encUnary Encoding.encRat :=
    rat_mul' (.const 4) (rat_mul' h2 h2)
  have hA : ComputableInPolyTime (fun n : ℕ => 4 * (mR n : ℚ) + 4) encUnary Encoding.encRat :=
    rat_add' (rat_mul' (.const 4) hm) (.const 4)
  have h : volRatioR = fun n => (4 * (mR n : ℚ) + 4) *
      (4 * ((((n : ℚ) + 1) * ((n : ℚ) + 1)) * (((n : ℚ) + 1) * ((n : ℚ) + 1)))) := funext volRatioR_eq
  rw [h]
  exact rat_mul' hA h4
theorem bndR_pt : ComputableInPolyTime bndR encUnary encUnary := by
  have hl : ComputableInPolyTime (fun n => Nat.log 2 ⌈volRatioR n⌉₊) encUnary encUnary :=
    binary_log_two.comp (natCeil_pt.comp volRatioR_pt)
  have hm := mR_pt
  have hh : ComputableInPolyTime halvingsR encUnary encUnary := by unfold halvingsR; fun_prop
  have hi : ComputableInPolyTime itersR encUnary encUnary := by
    unfold itersR
    have h2 : ComputableInPolyTime (fun _ : ℕ => (2:ℕ)) encUnary encUnary := .const 2
    fun_prop
  have hp : ComputableInPolyTime precR encUnary encUnary := by
    unfold precR
    have h2 : ComputableInPolyTime (fun _ : ℕ => (2:ℕ)) encUnary encUnary := .const 2
    have h5 : ComputableInPolyTime (fun _ : ℕ => (5:ℕ)) encUnary encUnary := .const 5
    have h16 : ComputableInPolyTime (fun _ : ℕ => (16:ℕ)) encUnary encUnary := .const 16
    fun_prop
  unfold bndR
  have h2 : ComputableInPolyTime (fun _ : ℕ => (2:ℕ)) encUnary encUnary := .const 2
  have h12 : ComputableInPolyTime (fun _ : ℕ => (12:ℕ)) encUnary encUnary := .const 12
  have h64 : ComputableInPolyTime (fun _ : ℕ => (64:ℕ)) encUnary encUnary := .const 64
  fun_prop
def nPc (l : List ℤ) : ℕ := ((List.range l.length).filter fun i : ℕ => decide (i < (l.headD 0).toNat)).length
theorem nP_eq (l : List ℤ) : nP l = nPc l := by
  unfold nP nOf nPc
  generalize l.length = L
  generalize (l.headD 0).toNat = h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ← ih]
    by_cases hL : L < h
    · simp [hL]; omega
    · simp [hL]; omega
theorem nPc_pt : ComputableInPolyTime nPc (encList encIntBin) encUnary := by
  unfold nPc
  have hu := unary_bin
  fun_prop
theorem nP_pt : ComputableInPolyTime nP (encList encIntBin) encUnary := by
  have h : nP = nPc := funext nP_eq
  rw [h]; exact nPc_pt
theorem adjR_pt : ComputableInPolyTime (fun z : List ℤ × ℕ => adjR z.1 z.2)
    (encPair (encList encIntBin) encUnary) (encList (encList encBool)) := by
  unfold adjR; fun_prop
end CMP
open CMP in
theorem wf_pt : ComputableInPolyTime wf (encList encIntBin) encBool := by
  unfold wf nOf; fun_prop
open CMP in
theorem parse_pt : ComputableInPolyTime (fun l : List ℤ => (nP l, adjR l (nP l)))
    (encList encIntBin) (encPair encUnary (encList (encList encBool))) :=
  nP_pt.prod (adjR_pt.comp (g := fun l => (l, nP l)) (id'.prod nP_pt))
theorem factor_pt : ComputableInPolyTime (fun z : ℕ × (RawMat × List ℚ) => factorRaw z.1 z.2)
    (encPair encUnary (encPair encRawMat (encList Encoding.encRat))) encRawMat := by
  unfold factorRaw SPT.mk
  fun_prop
namespace CMP
abbrev encX : List ℤ × List Bool ↪ List Bool := encPair (encList encIntBin) encBits
def paX (x : List ℤ × List Bool) : ℕ × List (List Bool) := (nP x.1, adjR x.1 (nP x.1))
def sX (x : List ℤ × List Bool) : RawMat := sdpOutRaw (paX x).1 (paX x).2
def bX (x : List ℤ × List Bool) : ℕ := bndR (paX x).1
def lX (x : List ℤ × List Bool) : RawMat × List ℚ := ldlRaw (bX x) (sX x)
def sbX (x : List ℤ × List Bool) : ℕ := T15.sampBits (paX x).1
def fX (x : List ℤ × List Bool) : RawMat := factorRaw (sbX x) (lX x)
def tX (c : ℚ) (x : List ℤ × List Bool) : ℚ := threshR c (paX x).1
def zX (c : ℚ) (x : List ℤ × List Bool) :
    ((ℕ × List (List Bool)) × RawMat × ℚ) × List Bool := ((paX x, (fX x, tX c x)), x.2)
theorem paX_pt : ComputableInPolyTime paX encX (encPair encUnary (encList (encList encBool))) :=
  parse_pt.comp (fst _ _)
theorem nX_pt : ComputableInPolyTime (fun x => (paX x).1) encX encUnary := (fst _ _).comp paX_pt
theorem sX_pt : ComputableInPolyTime sX encX encRawMat := sdpOut_pt.comp paX_pt
theorem bX_pt : ComputableInPolyTime bX encX encUnary := bndR_pt.comp nX_pt
theorem lX_pt : ComputableInPolyTime lX encX (encPair encRawMat (encList Encoding.encRat)) :=
  ldl_pt.comp (g := fun x => (bX x, sX x)) (bX_pt.prod sX_pt)
theorem sbX_pt : ComputableInPolyTime sbX encX encUnary := sampBits_pt.comp nX_pt
theorem fX_pt : ComputableInPolyTime fX encX encRawMat :=
  factor_pt.comp (g := fun x => (sbX x, lX x)) (sbX_pt.prod lX_pt)
theorem tX_pt (c : ℚ) : ComputableInPolyTime (tX c) encX Encoding.encRat := (thresh_pt c).comp nX_pt
theorem zX_pt (c : ℚ) : ComputableInPolyTime (zX c) encX
    (encPair (encPair (encPair encUnary (encList (encList encBool))) (encPair encRawMat Encoding.encRat))
      encBits) :=
  (paX_pt.prod (fX_pt.prod (tX_pt c))).prod (snd _ _)
theorem coreX_pt (c : ℚ) : ComputableInPolyTime
    (fun x => trialsRaw (zX c x).1.1.1 (zX c x).1.1.2 (zX c x).1.2.1 (zX c x).1.2.2 (zX c x).2)
    encX (encList encIntBin) :=
  trials_pt.comp (zX_pt c)
theorem wX_pt : ComputableInPolyTime (fun x : List ℤ × List Bool => wf x.1) encX encBool :=
  wf_pt.comp (fst _ _)
theorem algR_eq_X (c : ℚ) : algR c = fun x =>
    if wf x.1 = true then trialsRaw (zX c x).1.1.1 (zX c x).1.1.2 (zX c x).1.2.1 (zX c x).1.2.2 (zX c x).2
    else [] := rfl
end CMP
open CMP in
theorem algR_pt (c : ℚ) : ComputableInPolyTime (algR c) (encPair (encList encIntBin) encBits)
    (encList encIntBin) := by
  have hE : ComputableInPolyTime (fun _ : List ℤ × List Bool => ([] : List ℤ)) encX (encList encIntBin) :=
    .const []
  rw [algR_eq_X]
  exact .of_tidy (ComputableTidilyInPolyTime.cond wX_pt.tidy (coreX_pt c).tidy hE.tidy)
namespace CMP
theorem rawMat_length {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) : (rawMat M).length = m := by
  simp [rawMat]
theorem getE_rawMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (i j : ℕ) (hi : i < m) (hj : j < m) :
    getE (rawMat M) i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [getE, rawMat, List.getD_eq_getElem?_getD, hi, hj]
theorem getV_ofFn' {m : ℕ} (v : Fin m → ℚ) (i : ℕ) (hi : i < m) : getV (List.ofFn v) i = v ⟨i, hi⟩ := by
  simp [getV, List.getD_eq_getElem?_getD, hi]
end CMP
theorem CMP.mk_eq_rawMat (m : ℕ) (g : ℕ → ℕ → ℚ) (M : Matrix (Fin m) (Fin m) ℚ)
    (h : ∀ i j (hi : i < m) (hj : j < m), g i j = M ⟨i, hi⟩ ⟨j, hj⟩) : SPT.mk m g = rawMat M := by
  unfold SPT.mk rawMat
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    apply List.ext_getElem
    · simp
    · intro j h3 h4
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.length_map, List.length_range] at h3
      exact h i j h1 h3
open CMP in
theorem factor_eq (m b : ℕ) (LD : Matrix (Fin m) (Fin m) ℚ × (Fin m → ℚ)) :
    factorRaw b (rawMat LD.1, List.ofFn LD.2) = rawMat (T15.factorApprox b LD) := by
  unfold factorRaw
  simp only [rawMat_length]
  apply mk_eq_rawMat
  intro i k hi hk
  rw [getE_rawMat _ i k hi hk, getV_ofFn' _ k hk, SPT.Cut.sqrtLowR_eq]
  rfl
theorem foldl_congr_mem {α β : Type} (f g : α → β → α) (l : List β) (a : α)
    (h : ∀ x ∈ l, ∀ a, f a x = g a x) : l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [h x (by simp) a]
    exact ih _ (fun y hy a => h y (by simp [hy]) a)
def CMP.stepF (n : ℕ) (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ) (t : ℚ)
    (cs : ℕ → Bool) (acc : Fin n → Bool) (r : ℕ) : Fin n → Bool :=
  if T15.setCard acc < T15.setCard (T15.trialSet adj Mt t (T15.sampBits n) cs (r * T15.trialCoins n))
  then T15.trialSet adj Mt t (T15.sampBits n) cs (r * T15.trialCoins n) else acc
theorem CMP.algCore_eq (c : ℚ) (n : ℕ) (adj : Fin n → Fin n → Bool) (cs : ℕ → Bool) :
    T15.algCore c n adj cs = (List.finRange n).map fun i =>
      if ((List.range (T15.numTrials n)).foldl
        (CMP.stepF n adj (T15.factor n (T15.sdpOut n adj) (T15.sampBits n)) (T15.thresh c n) cs)
        (fun _ => false)) i then 1 else 0 := rfl
theorem alg_coins_local (c : ℚ) (l : List ℤ) (c1 c2 : ℕ → Bool)
    (h : ∀ i < T15.coinBudget (l.headD 0).toNat, c1 i = c2 i) :
    T15.alg c l c1 = T15.alg c l c2 := by
  unfold T15.alg
  generalize (l.headD 0).toNat = n at h
  rw [CMP.algCore_eq, CMP.algCore_eq]
  have hF : (List.range (T15.numTrials n)).foldl
      (CMP.stepF n (T15.adjOf l n) (T15.factor n (T15.sdpOut n (T15.adjOf l n)) (T15.sampBits n))
        (T15.thresh c n) c1) (fun _ => false) =
      (List.range (T15.numTrials n)).foldl
      (CMP.stepF n (T15.adjOf l n) (T15.factor n (T15.sdpOut n (T15.adjOf l n)) (T15.sampBits n))
        (T15.thresh c n) c2) (fun _ => false) := by
    apply foldl_congr_mem
    intro r hr acc
    have hr' : r < T15.numTrials n := List.mem_range.1 hr
    have hS : ∀ (Mt : Matrix (Fin n) (Fin n) ℚ) (t : ℚ),
        T15.trialSet (T15.adjOf l n) Mt t (T15.sampBits n) c1 (r * T15.trialCoins n) =
        T15.trialSet (T15.adjOf l n) Mt t (T15.sampBits n) c2 (r * T15.trialCoins n) := by
      intro Mt t
      have hg : T15.gaussVec n (T15.sampBits n) c1 (r * T15.trialCoins n) =
          T15.gaussVec n (T15.sampBits n) c2 (r * T15.trialCoins n) := by
        funext k
        unfold T15.gaussVec
        congr 1
        funext j
        apply h
        have hk : k.val + 1 ≤ n := k.isLt
        have hj : j.val < T15.sampBits n := j.isLt
        unfold T15.coinBudget T15.trialCoins
        have h0 : (k.val + 1) * T15.sampBits n ≤ n * T15.sampBits n := Nat.mul_le_mul_right _ hk
        have h1 : k.val * T15.sampBits n + j.val < n * T15.sampBits n := by
          rw [Nat.add_mul, Nat.one_mul] at h0; omega
        have h2 : (r + 1) * (n * T15.sampBits n) ≤ T15.numTrials n * (n * T15.sampBits n) :=
          Nat.mul_le_mul_right _ hr'
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      unfold T15.trialSet
      rw [hg]
    unfold CMP.stepF
    rw [hS]
  rw [hF]
theorem CMP.headD_encGraph (I : Graph3) : (encGraph I).headD 0 = (I.n : ℤ) := by
  unfold encGraph; rfl
theorem CMP.length_encGraph (I : Graph3) : (encGraph I).length = I.n * I.n + 1 := by
  classical
  unfold encGraph
  simp [List.length_flatMap, List.sum_replicate]
theorem CMP.getB_adjR (l : List ℤ) (n i j : ℕ) (hi : i < n) (hj : j < n) :
    getB (adjR l n) i j = T15.adjOf l n ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [getB, adjR, T15.adjOf, List.getD_eq_getElem?_getD, hi, hj]
theorem algR_eq (c : ℚ) (I : Graph3) (w : List Bool) :
    algR c (encGraph I, w) = T15.alg c (encGraph I) (fun i => w.getD i false) := by
  have hh := CMP.headD_encGraph I
  have hlen := CMP.length_encGraph I
  have hnOf : nOf (encGraph I) = I.n := by unfold nOf; rw [hh]; simp
  have hwf : wf (encGraph I) = true := by simp [wf, hnOf, hlen]
  have hnP : nP (encGraph I) = I.n := by
    simp only [nP, hnOf, hlen]
    exact Nat.min_eq_left (by have := Nat.le_mul_self I.n; omega)
  have hn : ((encGraph I).headD 0).toNat = I.n := by rw [hh]; simp
  unfold algR
  simp only [hwf, if_true, hnP]
  unfold T15.alg
  rw [hn]
  have hA := CMP.getB_adjR (encGraph I) I.n
  have hL : 1 ≤ LsR I.n := by
    unfold LsR; have : 0 < 2 ^ (precR I.n + 1) * ((I.n + 1) ^ 2 + 1) := by positivity
    omega
  unfold algCoreRaw
  rw [sdpOut_eq I.n _ _ hA,
    ldl_eq I.n _ (LsR I.n) (HsR I.n) (bndR I.n) hL (sdpOut_scaled I.n _) (bnd_arith I.n),
    factor_eq, thresh_eq, trials_eq I.n _ _ hA]
  rfl
end RecGaussColoring.Main.T15R


end T15RAp20

section T15RAp21
open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
namespace RecGaussColoring.Main.T15R
open Polynomial
theorem peval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)
theorem bitSize_cons (a : ℤ) (t : List ℤ) :
    CongruencyTU.bitSize (a :: t) = 1 + Nat.size a.natAbs + CongruencyTU.bitSize t := by
  simp [CongruencyTU.bitSize]
theorem bitSize_small (t : List ℤ) (h : ∀ z ∈ t, z.natAbs ≤ 1) :
    CongruencyTU.bitSize t ≤ 2 * t.length := by
  induction t with
  | nil => simp [CongruencyTU.bitSize]
  | cons a t ih =>
    rw [bitSize_cons]
    have ha : Nat.size a.natAbs ≤ 1 := by
      have := h a (by simp)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
      · simp [h0]
      · simp [h1]
    have := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons]
    omega
theorem length_le_bitSize (t : List ℤ) : t.length ≤ CongruencyTU.bitSize t := by
  induction t with
  | nil => simp [CongruencyTU.bitSize]
  | cons a t ih => rw [bitSize_cons]; simp only [List.length_cons]; omega
theorem encGraph_tail (I : Graph3) : ∃ t : List ℤ, encGraph I = (I.n : ℤ) :: t ∧
    t.length = I.n * I.n ∧ ∀ z ∈ t, z.natAbs ≤ 1 := by
  classical
  refine ⟨(List.finRange I.n).flatMap fun i =>
    (List.finRange I.n).map fun j => if I.G.Adj i j then 1 else 0, ?_, ?_, ?_⟩
  · simp only [encGraph]
  · simp [List.length_flatMap, List.sum_replicate]
  · intro z hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨_, _, _, _, rfl⟩ := hz
    split_ifs <;> simp
theorem encGraph_head (I : Graph3) : ((encGraph I).headD 0).toNat = I.n := by
  obtain ⟨t, ht, -, -⟩ := encGraph_tail I
  rw [ht]; simp
theorem bitSize_encGraph (I : Graph3) :
    I.n ≤ CongruencyTU.bitSize (encGraph I) ∧
      CongruencyTU.bitSize (encGraph I) ≤ 2 * I.n ^ 2 + I.n + 2 := by
  obtain ⟨t, ht, hlen, hsm⟩ := encGraph_tail I
  have hs : Nat.size (I.n : ℤ).natAbs ≤ I.n := by
    simp only [Int.natAbs_natCast]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have h1 := bitSize_small t hsm
  have h2 := length_le_bitSize t
  rw [ht, bitSize_cons]
  constructor
  · have : I.n ≤ I.n * I.n := Nat.le_mul_self I.n
    omega
  · have : I.n * I.n = I.n ^ 2 := by ring
    omega
theorem coinBudget_le (n : ℕ) : T15.coinBudget n ≤ 24 * n ^ 4 := by
  unfold T15.coinBudget T15.numTrials T15.trialCoins T15.sampBits
  have hs : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have h1 : n ^ 2 * (n * (12 * Nat.size n + 12)) ≤ n ^ 2 * (n * (12 * n + 12)) := by
      gcongr
    have h2 : n ^ 2 * (n * (12 * n + 12)) ≤ 24 * n ^ 4 := by
      have : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hpos (by norm_num)
      nlinarith
    omega
theorem alg_ram' (c : ℚ) :
    ∃ (P : CongruencyTU.Program) (p q : Polynomial ℕ), ∀ I : Graph3,
      T15.coinBudget I.n ≤ p.eval I.n ∧ ∀ s : Fin (p.eval I.n) → Bool,
        CongruencyTU.RunBounded P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
          (p.eval I.n) q I.n ∧
        CongruencyTU.outputAfter P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
          (p.eval I.n) = T15.alg c (encGraph I) (CongruencyTU.extendCoins s) := by
  set r : Polynomial ℕ := C 24 * X ^ 4 with hr
  have hreval : ∀ x, r.eval x = 24 * x ^ 4 := fun x => by simp [hr]
  obtain ⟨P, p, q, hrp, hrun⟩ := TM2RAM.bridge_rand (algR c) (algR_pt c) r
  set B : Polynomial ℕ := C 2 * X ^ 2 + X + C 2 with hB
  have hBeval : ∀ x, B.eval x = 2 * x ^ 2 + x + 2 := fun x => by simp [hB]
  refine ⟨P, p.comp B + C 24 * X ^ 4, q, fun I => ?_⟩
  obtain ⟨hnb, hbB⟩ := bitSize_encGraph I
  have hpe : (p.comp B + C 24 * X ^ 4).eval I.n = p.eval (B.eval I.n) + 24 * I.n ^ 4 := by
    simp [Polynomial.eval_comp]
  have hcb := coinBudget_le I.n
  refine ⟨by rw [hpe]; omega, fun s => ?_⟩
  obtain ⟨hR, hO⟩ := hrun (encGraph I) (CongruencyTU.extendCoins s)
  have hle : p.eval (CongruencyTU.bitSize (encGraph I)) ≤ (p.comp B + C 24 * X ^ 4).eval I.n := by
    rw [hpe, hBeval]
    have := peval_mono p hbB
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨t, ht, hc⟩, hb⟩ := hR
    refine ⟨⟨t, ht, by omega⟩, fun t' j => (hb t' j).trans (peval_mono q (by omega))⟩
  · rw [KColoringFaster.RAM.outputAfter_eq P _ _ _ _ _ q 0 hR hle, hO, algR_eq]
    apply alg_coins_local
    intro i hi
    rw [encGraph_head] at hi
    have hi' : i < r.eval (CongruencyTU.bitSize (encGraph I)) := by
      rw [hreval]
      have : 24 * I.n ^ 4 ≤ 24 * (CongruencyTU.bitSize (encGraph I)) ^ 4 := by
        have := Nat.pow_le_pow_left hnb 4
        omega
      omega
    have hip : i < (p.comp B + C 24 * X ^ 4).eval I.n := by rw [hpe]; omega
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_ofFn]
end RecGaussColoring.Main.T15R


end T15RAp21

open RecGaussColoring.Main in
theorem solution (c : ℚ) :
  ∃ (P : CongruencyTU.Program) (p q : Polynomial ℕ), ∀ I : Graph3,
    T15.coinBudget I.n ≤ p.eval I.n ∧ ∀ s : Fin (p.eval I.n) → Bool,
      CongruencyTU.RunBounded P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
        (p.eval I.n) q I.n ∧
      CongruencyTU.outputAfter P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
        (p.eval I.n) = T15.alg c (encGraph I) (CongruencyTU.extendCoins s) :=
  RecGaussColoring.Main.T15R.alg_ram' c
