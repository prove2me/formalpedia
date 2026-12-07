-- Prove2me | Definitions.hex_4a.hex_48.Def_ALMC_019
-- name    : ALMC_019
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:46:03.782095+00:00
-- url     : https://prove2.me/theorems/4a481ee4-7df3-5829-a6bb-29c28f24c495
-- title:
--   Almost-linear modular composition library, part 019
-- statement:
--   Part `ALMC_019` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.FC.Core`, `Solutions.FC.Rep`, `Solutions.FT.Lemmas`, `Solutions.FT.Transpose`, `Solutions.FT.TransposeSem`, `Solutions.FT.OfFlat`, `Solutions.FT.TransposeMain`, `Solutions.FT.Tellegen`, `Solutions.PF.Core`, `Solutions.PF.Enum`, `Solutions.M.Base`, `Solutions.M.FourierSem`, `Solutions.M.FourierShared` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_d7.hex_5f.Def_AlmostLinearModComp_Composition_Circuits
import Mathlib.Data.ZMod.Basic
import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace AlmostLinearModComp.Composition.FC
open AlmostLinearModComp.Composition
def Wire.subst (σ : ℕ → Wire) (off : ℕ) : Wire → Wire
  | .input i => σ i
  | .integer z => .integer z
  | .gate j => .gate (j + off)
def RingGate.subst (σ : ℕ → Wire) (off : ℕ) : RingGate → RingGate
  | .add a b => .add (Wire.subst σ off a) (Wire.subst σ off b)
  | .sub a b => .sub (Wire.subst σ off a) (Wire.subst σ off b)
  | .mul a b => .mul (Wire.subst σ off a) (Wire.subst σ off b)
def outSubst (A : Circuit) (i : ℕ) : Wire := A.outputs.getD i (.integer 0)
def ccomp (A B : Circuit) : Circuit :=
  ⟨A.gates ++ B.gates.map (RingGate.subst (outSubst A) A.gates.length),
   B.outputs.map (Wire.subst (outSubst A) A.gates.length)⟩
def cpair (A B : Circuit) : Circuit :=
  ⟨A.gates ++ B.gates.map (RingGate.subst Wire.input A.gates.length),
   A.outputs ++ B.outputs.map (Wire.subst Wire.input A.gates.length)⟩
def cnil : Circuit := ⟨[], []⟩
def cbundle (l : List Circuit) : Circuit := l.foldl cpair cnil
def cwire (table : List ℕ) : Circuit := ⟨[], table.map Wire.input⟩
def cconst (z : ℤ) (b : ℕ) : Circuit := ⟨[], List.replicate b (.integer z)⟩
def cadd : Circuit := ⟨[.add (.input 0) (.input 1)], [.gate 0]⟩
def cneg : Circuit := ⟨[.sub (.integer 0) (.input 0)], [.gate 0]⟩
def cmul : Circuit := ⟨[.mul (.input 0) (.input 1)], [.gate 0]⟩
def wval {R : Type*} [CommRing R] (x vals : List R) : Wire → R
  | .input i => x.getD i 0
  | .integer z => (z : R)
  | .gate j => vals.getD j 0
def gval {R : Type*} [CommRing R] (x vals : List R) : RingGate → R
  | .add a b => wval x vals a + wval x vals b
  | .sub a b => wval x vals a - wval x vals b
  | .mul a b => wval x vals a * wval x vals b
def gvals {R : Type*} [CommRing R] (x : List R) (gs : List RingGate) : List R :=
  gs.foldl (fun vals g => vals ++ [gval x vals g]) []
def leval {R : Type*} [CommRing R] (c : Circuit) (x : List R) : List R :=
  c.outputs.map (wval x (gvals x c.gates))
def RingGate.isMul : RingGate → Bool
  | .mul _ _ => true
  | _ => false
def muls (c : Circuit) : ℕ := (c.gates.filter RingGate.isMul).length
def lins (c : Circuit) : ℕ := (c.gates.filter (fun g => !RingGate.isMul g)).length
def WireOK (inputs previous : ℕ) (w : Wire) : Prop := w.valid inputs previous
end AlmostLinearModComp.Composition.FC
namespace AlmostLinearModComp.Composition.FC
open AlmostLinearModComp.Composition
def Valid (c : Circuit) (a : ℕ) : Prop :=
  (∀ i : Fin c.gates.length, (c.gates[i]).valid a i.val) ∧
  ∀ w ∈ c.outputs, w.valid a c.gates.length
def OutOK (c : Circuit) : Prop := ∀ w ∈ c.outputs, ∀ j, w = .gate j → j < c.gates.length
theorem Wire.valid_mono {w : Wire} {a p q : ℕ} (h : w.valid a p) (hpq : p ≤ q) :
    w.valid a q := by
  cases w with
  | input i => exact h
  | integer z => exact h
  | gate j => exact Nat.lt_of_lt_of_le h hpq
theorem RingGate.valid_mono {g : RingGate} {a p q : ℕ} (h : g.valid a p) (hpq : p ≤ q) :
    g.valid a q := by
  cases g with
  | add u v => exact ⟨Wire.valid_mono h.1 hpq, Wire.valid_mono h.2 hpq⟩
  | sub u v => exact ⟨Wire.valid_mono h.1 hpq, Wire.valid_mono h.2 hpq⟩
  | mul u v => exact ⟨Wire.valid_mono h.1 hpq, Wire.valid_mono h.2 hpq⟩
@[simp] theorem RingGate.isMul_subst (σ : ℕ → Wire) (off : ℕ) (g : RingGate) :
    RingGate.isMul (RingGate.subst σ off g) = RingGate.isMul g := by
  cases g <;> rfl
theorem valid_gates_iff (gs : List RingGate) (a : ℕ) :
    (∀ i : Fin gs.length, (gs[i]).valid a i.val) ↔
      ∀ i (h : i < gs.length), (gs[i]).valid a i := by
  constructor
  · intro H i h; exact H ⟨i, h⟩
  · intro H i; exact H i.val i.isLt
theorem valid_gates_append (gs hs : List RingGate) (a : ℕ) :
    (∀ i (h : i < (gs ++ hs).length), ((gs ++ hs)[i]).valid a i) ↔
      (∀ i (h : i < gs.length), (gs[i]).valid a i) ∧
        ∀ j (h : j < hs.length), (hs[j]).valid a (gs.length + j) := by
  constructor
  · intro H
    refine ⟨fun i h => ?_, fun j h => ?_⟩
    · have := H i (by simp; omega)
      rwa [List.getElem_append_left h] at this
    · have := H (gs.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simpa only [Nat.add_sub_cancel_left] using this
  · rintro ⟨H1, H2⟩ i h
    by_cases hi : i < gs.length
    · rw [List.getElem_append_left hi]; exact H1 i hi
    · rw [List.getElem_append_right (by omega)]
      have := H2 (i - gs.length) (by simp at h; omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
section lemmas
variable {R : Type*} [CommRing R]
theorem foldl_step_length (x : List R) (hs : List RingGate) (V : List R) :
    (hs.foldl (fun vals g => vals ++ [gval x vals g]) V).length = V.length + hs.length := by
  induction hs generalizing V with
  | nil => simp
  | cons g hs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
      List.length_nil]; omega
theorem gvals_length (x : List R) (gs : List RingGate) : (gvals x gs).length = gs.length := by
  simpa [gvals] using foldl_step_length x gs []
theorem gvals_append (x : List R) (gs hs : List RingGate) :
    gvals x (gs ++ hs) = hs.foldl (fun vals g => vals ++ [gval x vals g]) (gvals x gs) := by
  simp [gvals, List.foldl_append]
theorem wval_append_of_lt (x V W : List R) (w : Wire) (h : ∀ j, w = .gate j → j < V.length) :
    wval x (V ++ W) w = wval x V w := by
  cases w with
  | input i => rfl
  | integer z => rfl
  | gate j => simp only [wval]; rw [List.getD_append _ _ _ _ (h j rfl)]
theorem wval_subst (x y V W : List R) (σ : ℕ → Wire) (off : ℕ) (hV : V.length = off)
    (hσ : ∀ i (W' : List R), wval x (V ++ W') (σ i) = y.getD i 0) (w : Wire) :
    wval x (V ++ W) (Wire.subst σ off w) = wval y W w := by
  cases w with
  | input i => exact hσ i W
  | integer z => rfl
  | gate j =>
    simp only [Wire.subst, wval]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    congr 1; omega
theorem gval_subst (x y V W : List R) (σ : ℕ → Wire) (off : ℕ) (hV : V.length = off)
    (hσ : ∀ i (W' : List R), wval x (V ++ W') (σ i) = y.getD i 0) (g : RingGate) :
    gval x (V ++ W) (RingGate.subst σ off g) = gval y W g := by
  cases g <;> simp only [RingGate.subst, gval, wval_subst x y V W σ off hV hσ]
theorem foldl_subst (x y V : List R) (σ : ℕ → Wire) (off : ℕ) (hV : V.length = off)
    (hσ : ∀ i (W' : List R), wval x (V ++ W') (σ i) = y.getD i 0)
    (hs : List RingGate) (W : List R) :
    (hs.map (RingGate.subst σ off)).foldl (fun vals g => vals ++ [gval x vals g]) (V ++ W) =
      V ++ hs.foldl (fun vals g => vals ++ [gval y vals g]) W := by
  induction hs generalizing W with
  | nil => simp
  | cons g hs ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [gval_subst x y V W σ off hV hσ g, List.append_assoc]
    exact ih _
theorem gvals_subst (x y : List R) (gs hs : List RingGate) (σ : ℕ → Wire)
    (hσ : ∀ i (W' : List R), wval x (gvals x gs ++ W') (σ i) = y.getD i 0) :
    gvals x (gs ++ hs.map (RingGate.subst σ gs.length)) = gvals x gs ++ gvals y hs := by
  rw [gvals_append]
  have := foldl_subst x y (gvals x gs) σ gs.length (gvals_length x gs) hσ hs []
  simpa [gvals] using this
theorem outSubst_eval (A : Circuit) (hA : OutOK A) (x : List R) (i : ℕ) (W' : List R) :
    wval x (gvals x A.gates ++ W') (outSubst A i) = (leval A x).getD i 0 := by
  unfold outSubst leval
  by_cases hi : i < A.outputs.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map]
    apply wval_append_of_lt
    intro j hj
    rw [gvals_length]
    exact hA _ (List.getElem_mem hi) j hj
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hi)]
    simp [wval]
theorem foldl_push_toList (x : List R) (F : Array R → RingGate → Array R)
    (hF : ∀ p g, F p g = p.push (gval x p.toList g)) (gs : List RingGate) (A : Array R) :
    (gs.foldl F A).toList = gs.foldl (fun vals g => vals ++ [gval x vals g]) A.toList := by
  induction gs generalizing A with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, ih, hF, Array.toList_push]
theorem eval_eq_leval (c : Circuit) (x : List R) : c.eval x = leval c x := by
  unfold Circuit.eval leval gvals
  simp only []
  apply List.map_congr_left
  intro w _
  cases w with
  | input i => simp [wval, List.getD_eq_getElem?_getD]
  | integer z => rfl
  | gate i =>
    simp only [wval]
    rw [← Array.getElem?_toList, foldl_push_toList x _ ?hF]
    · simp [List.getD_eq_getElem?_getD]
    · intro p g
      rcases g with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> cases a <;> cases b <;>
        simp [gval, wval, List.getD_eq_getElem?_getD]
theorem valid_iff (c : Circuit) (a b : ℕ) : c.valid a b ↔ Valid c a ∧ c.outputs.length = b := by
  unfold Circuit.valid Valid
  tauto
theorem Valid.outOK {c : Circuit} {a : ℕ} (h : Valid c a) : OutOK c := by
  intro w hw j hj
  have := h.2 w hw
  subst hj
  exact this
theorem leval_length (c : Circuit) (x : List R) : (leval c x).length = c.outputs.length := by
  simp [leval]
theorem leval_ccomp {A B : Circuit} (hA : OutOK A) (x : List R) :
    leval (ccomp A B) x = leval B (leval A x) := by
  have hσ := outSubst_eval A hA x
  unfold ccomp leval
  simp only
  rw [gvals_subst x (A.outputs.map (wval x (gvals x A.gates))) A.gates B.gates (outSubst A) hσ,
    List.map_map]
  apply List.map_congr_left
  intro w _
  exact wval_subst x _ (gvals x A.gates) _ (outSubst A) A.gates.length (gvals_length x _) hσ w
theorem leval_cpair {A B : Circuit} (hA : OutOK A) (x : List R) :
    leval (cpair A B) x = leval A x ++ leval B x := by
  have hσ : ∀ i (W' : List R), wval x (gvals x A.gates ++ W') (Wire.input i) = x.getD i 0 :=
    fun _ _ => rfl
  unfold cpair leval
  simp only
  rw [gvals_subst x x A.gates B.gates Wire.input hσ, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro w hw
    apply wval_append_of_lt
    intro j hj; rw [gvals_length]; exact hA w hw j hj
  · apply List.map_congr_left
    intro w _
    exact wval_subst x _ (gvals x A.gates) _ Wire.input A.gates.length (gvals_length x _) hσ w
theorem outOK_cpair {A B : Circuit} (hA : OutOK A) (hB : OutOK B) : OutOK (cpair A B) := by
  intro w hw j hj
  simp only [cpair, List.mem_append, List.mem_map, List.length_append, List.length_map] at hw ⊢
  rcases hw with hw | ⟨w', hw', rfl⟩
  · have := hA w hw j hj; omega
  · cases w' with
    | input i => simp [Wire.subst] at hj
    | integer z => simp [Wire.subst] at hj
    | gate j' =>
      simp only [Wire.subst, Wire.gate.injEq] at hj
      have := hB _ hw' j' rfl; omega
theorem leval_foldl_cpair (l : List Circuit) (hl : ∀ c ∈ l, OutOK c) (acc : Circuit)
    (hacc : OutOK acc) (x : List R) :
    leval (l.foldl cpair acc) x = leval acc x ++ (l.map fun c => leval c x).flatten := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons]
    rw [ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) _
      (outOK_cpair hacc (hl c List.mem_cons_self)), leval_cpair hacc, List.append_assoc]
theorem leval_cbundle {l : List Circuit} (hl : ∀ c ∈ l, OutOK c) (x : List R) :
    leval (cbundle l) x = (l.map fun c => leval c x).flatten := by
  unfold cbundle
  rw [leval_foldl_cpair l hl cnil (by intro w hw; simp [cnil] at hw) x]
  simp [leval, cnil]
theorem leval_cwire (table : List ℕ) (x : List R) :
    leval (cwire table) x = table.map fun i => x.getD i 0 := by
  simp [leval, cwire, wval]
theorem leval_cconst (z : ℤ) (b : ℕ) (x : List R) :
    leval (cconst z b) x = List.replicate b (z : R) := by
  simp [leval, cconst, wval]
theorem leval_cadd (x : List R) : leval cadd x = [x.getD 0 0 + x.getD 1 0] := by
  simp [leval, cadd, gvals, gval, wval]
theorem leval_cneg (x : List R) : leval cneg x = [-x.getD 0 0] := by
  simp [leval, cneg, gvals, gval, wval]
theorem leval_cmul (x : List R) : leval cmul x = [x.getD 0 0 * x.getD 1 0] := by
  simp [leval, cmul, gvals, gval, wval]
theorem leval_ccomp_valid {A B : Circuit} {a : ℕ} (hA : Valid A a) (x : List R) :
    leval (ccomp A B) x = leval B (leval A x) := leval_ccomp hA.outOK x
theorem leval_cpair_valid {A B : Circuit} {a : ℕ} (hA : Valid A a) (x : List R) :
    leval (cpair A B) x = leval A x ++ leval B x := leval_cpair hA.outOK x
theorem leval_cbundle_valid {l : List Circuit} {a : ℕ} (hl : ∀ c ∈ l, Valid c a) (x : List R) :
    leval (cbundle l) x = (l.map fun c => leval c x).flatten :=
  leval_cbundle (fun c hc => (hl c hc).outOK) x
theorem leval_ccomp_cwire (t : List ℕ) (B : Circuit) (x : List R) :
    leval (ccomp (cwire t) B) x = leval B (t.map fun i => x.getD i 0) := by
  rw [leval_ccomp (by intro w hw; simp [cwire] at hw; obtain ⟨i, _, rfl⟩ := hw; simp),
    leval_cwire]
theorem leval_ccomp_cwire_right {A : Circuit} (hA : OutOK A) (t : List ℕ) (x : List R) :
    leval (ccomp A (cwire t)) x = t.map fun i => (leval A x).getD i 0 := by
  rw [leval_ccomp hA, leval_cwire]
end lemmas
theorem Valid.mono {c : Circuit} {a a' : ℕ} (h : Valid c a) (ha : a ≤ a') : Valid c a' := by
  have hw : ∀ {w : Wire} {p : ℕ}, w.valid a p → w.valid a' p := by
    intro w p hw; cases w with
    | input i => exact Nat.lt_of_lt_of_le hw ha
    | integer z => exact hw
    | gate j => exact hw
  refine ⟨fun i => ?_, fun w hw' => hw (h.2 w hw')⟩
  have := h.1 i
  revert this
  cases c.gates[i] with
  | add u v => exact fun h => ⟨hw h.1, hw h.2⟩
  | sub u v => exact fun h => ⟨hw h.1, hw h.2⟩
  | mul u v => exact fun h => ⟨hw h.1, hw h.2⟩
theorem wire_valid_subst_out {A : Circuit} {a : ℕ} (hA : Valid A a) {w : Wire} {p : ℕ}
    (hw : w.valid A.outputs.length p) :
    (Wire.subst (outSubst A) A.gates.length w).valid a (A.gates.length + p) := by
  cases w with
  | input i =>
    simp only [Wire.subst, outSubst]
    rw [List.getD_eq_getElem _ _ hw]
    exact Wire.valid_mono (hA.2 _ (List.getElem_mem hw)) (by omega)
  | integer z => trivial
  | gate j => show j + A.gates.length < A.gates.length + p; have : j < p := hw; omega
theorem wire_valid_subst_in {a off : ℕ} {w : Wire} {p : ℕ} (hw : w.valid a p) :
    (Wire.subst Wire.input off w).valid a (off + p) := by
  cases w with
  | input i => exact hw
  | integer z => trivial
  | gate j => show j + off < off + p; have : j < p := hw; omega
theorem valid_ccomp {A B : Circuit} {a : ℕ} (hA : Valid A a) (hB : Valid B A.outputs.length) :
    Valid (ccomp A B) a := by
  refine ⟨?_, ?_⟩
  · rw [valid_gates_iff]
    simp only [ccomp]
    rw [valid_gates_append]
    refine ⟨fun i h => hA.1 ⟨i, h⟩, fun j h => ?_⟩
    have hj : j < B.gates.length := by simpa using h
    rw [List.getElem_map]
    have hg := hB.1 ⟨j, hj⟩
    simp only at hg
    revert hg
    cases B.gates[j] with
    | add u v => exact fun hg => ⟨wire_valid_subst_out hA hg.1, wire_valid_subst_out hA hg.2⟩
    | sub u v => exact fun hg => ⟨wire_valid_subst_out hA hg.1, wire_valid_subst_out hA hg.2⟩
    | mul u v => exact fun hg => ⟨wire_valid_subst_out hA hg.1, wire_valid_subst_out hA hg.2⟩
  · intro w hw
    simp only [ccomp, List.mem_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    have := wire_valid_subst_out hA (hB.2 w' hw')
    simpa [ccomp] using this
theorem valid_cpair {A B : Circuit} {a : ℕ} (hA : Valid A a) (hB : Valid B a) :
    Valid (cpair A B) a := by
  refine ⟨?_, ?_⟩
  · rw [valid_gates_iff]
    simp only [cpair]
    rw [valid_gates_append]
    refine ⟨fun i h => hA.1 ⟨i, h⟩, fun j h => ?_⟩
    have hj : j < B.gates.length := by simpa using h
    rw [List.getElem_map]
    have hg := hB.1 ⟨j, hj⟩
    simp only at hg
    revert hg
    cases B.gates[j] with
    | add u v => exact fun hg => ⟨wire_valid_subst_in hg.1, wire_valid_subst_in hg.2⟩
    | sub u v => exact fun hg => ⟨wire_valid_subst_in hg.1, wire_valid_subst_in hg.2⟩
    | mul u v => exact fun hg => ⟨wire_valid_subst_in hg.1, wire_valid_subst_in hg.2⟩
  · intro w hw
    simp only [cpair, List.mem_append, List.mem_map] at hw
    simp only [cpair, List.length_append, List.length_map]
    rcases hw with hw | ⟨w', hw', rfl⟩
    · exact Wire.valid_mono (hA.2 w hw) (by omega)
    · exact wire_valid_subst_in (hB.2 w' hw')
theorem valid_cnil (a : ℕ) : Valid cnil a :=
  ⟨fun i => absurd i.isLt (by simp [cnil]), fun w hw => by simp [cnil] at hw⟩
theorem valid_foldl_cpair {l : List Circuit} {a : ℕ} (hl : ∀ c ∈ l, Valid c a) (acc : Circuit)
    (hacc : Valid acc a) : Valid (l.foldl cpair acc) a := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons c l ih =>
    exact ih (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')) _
      (valid_cpair hacc (hl c List.mem_cons_self))
theorem valid_cbundle {l : List Circuit} {a : ℕ} (hl : ∀ c ∈ l, Valid c a) :
    Valid (cbundle l) a := valid_foldl_cpair hl _ (valid_cnil a)
theorem valid_cwire {table : List ℕ} {a : ℕ} (h : ∀ i ∈ table, i < a) : Valid (cwire table) a := by
  refine ⟨fun i => absurd i.isLt (by simp [cwire]), fun w hw => ?_⟩
  simp only [cwire, List.mem_map] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  exact h i hi
theorem valid_cconst (z : ℤ) (b a : ℕ) : Valid (cconst z b) a := by
  refine ⟨fun i => absurd i.isLt (by simp [cconst]), fun w hw => ?_⟩
  simp only [cconst, List.mem_replicate] at hw
  rw [hw.2]; trivial
theorem valid_cadd : Valid cadd 2 := by
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · obtain ⟨i, hi⟩ := i
    have : i = 0 := by simp [cadd] at hi; omega
    subst this
    simp [cadd, RingGate.valid, Wire.valid]
  · simp only [cadd, List.mem_singleton] at hw; subst hw; show 0 < 1; omega
theorem valid_cneg : Valid cneg 1 := by
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · obtain ⟨i, hi⟩ := i
    have : i = 0 := by simp [cneg] at hi; omega
    subst this
    simp [cneg, RingGate.valid, Wire.valid]
  · simp only [cneg, List.mem_singleton] at hw; subst hw; show 0 < 1; omega
theorem valid_cmul : Valid cmul 2 := by
  refine ⟨fun i => ?_, fun w hw => ?_⟩
  · obtain ⟨i, hi⟩ := i
    have : i = 0 := by simp [cmul] at hi; omega
    subst this
    simp [cmul, RingGate.valid, Wire.valid]
  · simp only [cmul, List.mem_singleton] at hw; subst hw; show 0 < 1; omega
@[simp] theorem ccomp_outputs_length (A B : Circuit) :
    (ccomp A B).outputs.length = B.outputs.length := by simp [ccomp]
@[simp] theorem cpair_outputs_length (A B : Circuit) :
    (cpair A B).outputs.length = A.outputs.length + B.outputs.length := by simp [cpair]
@[simp] theorem ccomp_gates_length (A B : Circuit) :
    (ccomp A B).gates.length = A.gates.length + B.gates.length := by simp [ccomp]
@[simp] theorem cpair_gates_length (A B : Circuit) :
    (cpair A B).gates.length = A.gates.length + B.gates.length := by simp [cpair]
theorem foldl_cpair_outputs_length (l : List Circuit) (acc : Circuit) :
    (l.foldl cpair acc).outputs.length =
      acc.outputs.length + (l.map fun c => c.outputs.length).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons, ih, cpair_outputs_length, List.map_cons,
      List.sum_cons]; omega
theorem cbundle_outputs_length (l : List Circuit) :
    (cbundle l).outputs.length = (l.map fun c => c.outputs.length).sum := by
  simp [cbundle, foldl_cpair_outputs_length, cnil]
@[simp] theorem muls_ccomp (A B : Circuit) : muls (ccomp A B) = muls A + muls B := by
  simp [muls, ccomp, List.filter_map, Function.comp_def]
@[simp] theorem lins_ccomp (A B : Circuit) : lins (ccomp A B) = lins A + lins B := by
  simp [lins, ccomp, List.filter_map, Function.comp_def]
@[simp] theorem muls_cpair (A B : Circuit) : muls (cpair A B) = muls A + muls B := by
  simp [muls, cpair, List.filter_map, Function.comp_def]
@[simp] theorem lins_cpair (A B : Circuit) : lins (cpair A B) = lins A + lins B := by
  simp [lins, cpair, List.filter_map, Function.comp_def]
theorem muls_foldl_cpair (l : List Circuit) (acc : Circuit) :
    muls (l.foldl cpair acc) = muls acc + (l.map muls).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons, ih, muls_cpair, List.map_cons, List.sum_cons]; omega
theorem lins_foldl_cpair (l : List Circuit) (acc : Circuit) :
    lins (l.foldl cpair acc) = lins acc + (l.map lins).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih => simp only [List.foldl_cons, ih, lins_cpair, List.map_cons, List.sum_cons]; omega
theorem muls_cbundle (l : List Circuit) : muls (cbundle l) = (l.map muls).sum := by
  have h0 : muls cnil = 0 := rfl
  rw [cbundle, muls_foldl_cpair, h0, Nat.zero_add]
theorem lins_cbundle (l : List Circuit) : lins (cbundle l) = (l.map lins).sum := by
  have h0 : lins cnil = 0 := rfl
  rw [cbundle, lins_foldl_cpair, h0, Nat.zero_add]
theorem cost_eq_muls_add_lins (c : Circuit) : c.cost = muls c + lins c := by
  simp only [Circuit.cost, muls, lins]
  exact List.length_eq_length_filter_add _
@[simp] theorem muls_cwire (t : List ℕ) : muls (cwire t) = 0 := rfl
@[simp] theorem lins_cwire (t : List ℕ) : lins (cwire t) = 0 := rfl
@[simp] theorem muls_cconst (z : ℤ) (b : ℕ) : muls (cconst z b) = 0 := rfl
@[simp] theorem lins_cconst (z : ℤ) (b : ℕ) : lins (cconst z b) = 0 := rfl
@[simp] theorem muls_cadd : muls cadd = 0 := rfl
@[simp] theorem lins_cadd : lins cadd = 1 := rfl
@[simp] theorem muls_cneg : muls cneg = 0 := rfl
@[simp] theorem lins_cneg : lins cneg = 1 := rfl
@[simp] theorem muls_cmul : muls cmul = 1 := rfl
@[simp] theorem lins_cmul : lins cmul = 0 := rfl
end AlmostLinearModComp.Composition.FC
end
section
namespace AlmostLinearModComp.Composition.FC
open AlmostLinearModComp.Composition
def eBool : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun k := k = 1
  left_inv b := by cases b <;> decide
  right_inv k := by fin_cases k <;> decide
def eUnit : PUnit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv k := by fin_cases k; rfl
def eSum {O P : Type} {b c : ℕ} (eO : O ≃ Fin b) (eP : P ≃ Fin c) : O ⊕ P ≃ Fin (b + c) :=
  (Equiv.sumCongr eO eP).trans finSumFinEquiv
def eProd {J O : Type} {k b : ℕ} (eJ : J ≃ Fin k) (eO : O ≃ Fin b) : J × O ≃ Fin (k * b) :=
  (Equiv.prodCongr eJ eO).trans finProdFinEquiv
structure Rep {I O : Type} {a b : ℕ} (F : Circuit) (C : DivisionFree.Circuit I O)
    (eI : I ≃ Fin a) (eO : O ≃ Fin b) : Prop where
  valid : Valid F a
  len : F.outputs.length = b
  muls : muls F = C.multiplications
  lins : lins F = C.additions + C.negations
  eval : ∀ (R : Type) [CommRing R] (x : I → R),
    leval F (List.ofFn fun k => x (eI.symm k)) = List.ofFn fun k => C.eval x (eO.symm k)
namespace Rep
variable {I J O P : Type} {a b c k : ℕ}
theorem cost {F : Circuit} {C : DivisionFree.Circuit I O} {eI : I ≃ Fin a} {eO : O ≃ Fin b}
    (h : Rep F C eI eO) : F.cost = C.cost := by
  rw [cost_eq_muls_add_lins, h.muls, h.lins]
  unfold DivisionFree.Circuit.cost
  omega
theorem wire (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b) (table : List ℕ)
    (ht : table = List.ofFn fun k => (eI (select (eO.symm k))).val) :
    Rep (cwire table) (.wire select) eI eO := by
  subst ht
  refine ⟨valid_cwire ?_, by simp [cwire], rfl, rfl, ?_⟩
  · intro i hi
    simp only [List.mem_ofFn] at hi
    obtain ⟨k, rfl⟩ := hi
    exact (eI _).isLt
  · intro R _ x
    rw [leval_cwire, List.map_ofFn]
    congr 1; funext k
    simp [List.getD_eq_getElem?_getD]
theorem zero (eI : I ≃ Fin a) (eO : O ≃ Fin b) :
    Rep (cconst 0 b) (.zero : DivisionFree.Circuit I O) eI eO := by
  refine ⟨valid_cconst _ _ _, by simp [cconst], rfl, rfl, ?_⟩
  intro R _ x
  rw [leval_cconst]
  simp [List.ofFn_const]
theorem integer (z : ℤ) (eI : I ≃ Fin a) (eO : O ≃ Fin b) :
    Rep (cconst z b) (.integer z : DivisionFree.Circuit I O) eI eO := by
  refine ⟨valid_cconst _ _ _, by simp [cconst], rfl, rfl, ?_⟩
  intro R _ x
  rw [leval_cconst]
  simp [List.ofFn_const]
theorem add : Rep cadd DivisionFree.Circuit.add eBool eUnit := by
  refine ⟨valid_cadd, rfl, rfl, rfl, ?_⟩
  intro R _ x
  rw [leval_cadd]
  simp [eBool, eUnit, List.ofFn_succ]
theorem neg : Rep cneg DivisionFree.Circuit.neg eUnit eUnit := by
  refine ⟨valid_cneg, rfl, rfl, rfl, ?_⟩
  intro R _ x
  rw [leval_cneg]
  simp [eUnit, List.ofFn_succ]
theorem mul : Rep cmul DivisionFree.Circuit.mul eBool eUnit := by
  refine ⟨valid_cmul, rfl, rfl, rfl, ?_⟩
  intro R _ x
  rw [leval_cmul]
  simp [eBool, eUnit, List.ofFn_succ]
theorem comp [Fintype J] {A B : Circuit} {f : DivisionFree.Circuit I J} {g : DivisionFree.Circuit J O}
    {eI : I ≃ Fin a} {eJ : J ≃ Fin c} {eO : O ≃ Fin b}
    (hA : Rep A f eI eJ) (hB : Rep B g eJ eO) :
    Rep (ccomp A B) (.comp f g) eI eO := by
  refine ⟨valid_ccomp hA.valid (by rw [hA.len]; exact hB.valid), by simp [hB.len], ?_, ?_, ?_⟩
  · rw [muls_ccomp, hA.muls, hB.muls]; rfl
  · rw [lins_ccomp, hA.lins, hB.lins]
    simp only [DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    omega
  · intro R _ x
    rw [leval_ccomp hA.valid.outOK, hA.eval R x, hB.eval R (f.eval x)]
    simp [DivisionFree.Circuit.eval_comp]
theorem pair {A B : Circuit} {l : DivisionFree.Circuit I O} {r : DivisionFree.Circuit I P}
    {eI : I ≃ Fin a} {eO : O ≃ Fin b} {eP : P ≃ Fin c}
    (hA : Rep A l eI eO) (hB : Rep B r eI eP) :
    Rep (cpair A B) (.pair l r) eI (eSum eO eP) := by
  refine ⟨valid_cpair hA.valid hB.valid, by simp [hA.len, hB.len], ?_, ?_, ?_⟩
  · rw [muls_cpair, hA.muls, hB.muls]; rfl
  · rw [lins_cpair, hA.lins, hB.lins]
    simp only [DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    omega
  · intro R _ x
    rw [leval_cpair hA.valid.outOK, hA.eval R x, hB.eval R x, List.ofFn_add]
    congr 1
    · congr 1; funext i
      have : (eSum eO eP).symm (Fin.castLE (Nat.le_add_right b c) i) = Sum.inl (eO.symm i) := by
        rw [Equiv.symm_apply_eq]; simp [eSum]; rfl
      rw [this]; rfl
    · congr 1; funext i
      have : (eSum eO eP).symm (Fin.natAdd b i) = Sum.inr (eP.symm i) := by
        rw [Equiv.symm_apply_eq]; simp [eSum]
      rw [this]; rfl
theorem bundle [Fintype J] {br : J → DivisionFree.Circuit I O} {As : Fin k → Circuit}
    {eI : I ≃ Fin a} {eJ : J ≃ Fin k} {eO : O ≃ Fin b}
    (h : ∀ j, Rep (As (eJ j)) (br j) eI eO) :
    Rep (cbundle (List.ofFn As)) (.bundle br) eI (eProd eJ eO) := by
  have hj : ∀ j : Fin k, Rep (As j) (br (eJ.symm j)) eI eO := fun j => by
    simpa using h (eJ.symm j)
  refine ⟨valid_cbundle ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    exact (hj j).valid
  · rw [cbundle_outputs_length, List.map_ofFn, List.sum_ofFn]
    simp [(hj _).len]
  · rw [muls_cbundle, List.map_ofFn, List.sum_ofFn, DivisionFree.Circuit.bundle_multiplications]
    simp only [Function.comp_apply, (hj _).muls]
    exact Equiv.sum_comp eJ.symm (fun j => (br j).multiplications)
  · rw [lins_cbundle, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, (hj _).lins]
    simp only [DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    rw [← Finset.sum_add_distrib]
    exact Equiv.sum_comp eJ.symm (fun j => (br j).additions + (br j).negations)
  · intro R _ x
    rw [leval_cbundle (fun c hc => by
      simp only [List.mem_ofFn] at hc
      obtain ⟨j, rfl⟩ := hc
      exact (hj j).valid.outOK), List.map_ofFn, List.ofFn_mul]
    congr 1; congr 1; funext i
    simp only [Function.comp_apply, (hj i).eval R x]
    congr 1; funext o
    have : (eProd eJ eO).symm ⟨i * b + o, by
        have := i.isLt; have := o.isLt; nlinarith⟩ = (eJ.symm i, eO.symm o) := by
      rw [Equiv.symm_apply_eq]
      simp only [eProd, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
        Equiv.apply_symm_apply]
      ext; simp [finProdFinEquiv]; ring
    rw [this]
    simp [DivisionFree.Circuit.eval_bundle]
theorem congr {F : Circuit} {C : DivisionFree.Circuit I O} {eI eI' : I ≃ Fin a}
    {eO eO' : O ≃ Fin b} (h : Rep F C eI eO) (hI : ∀ i, eI i = eI' i) (hO : ∀ o, eO o = eO' o) :
    Rep F C eI' eO' := by
  have e1 : eI = eI' := Equiv.ext hI
  have e2 : eO = eO' := Equiv.ext hO
  subst e1 e2
  exact h
end Rep
end AlmostLinearModComp.Composition.FC
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC
section
variable {R S : Type*} [CommRing R] [CommRing S]
theorem foldl_prefix (x : List R) (hs : List RingGate) (V : List R) :
    ∃ W, hs.foldl (fun vals g => vals ++ [gval x vals g]) V = V ++ W := by
  induction hs generalizing V with
  | nil => exact ⟨[], by simp⟩
  | cons g hs ih =>
    obtain ⟨W, hW⟩ := ih (V ++ [gval x V g])
    exact ⟨[gval x V g] ++ W, by simp only [List.foldl_cons, hW, List.append_assoc]⟩
theorem gvals_snoc (x : List R) (gs : List RingGate) (g : RingGate) :
    gvals x (gs ++ [g]) = gvals x gs ++ [gval x (gvals x gs) g] := by
  rw [gvals_append]; rfl
theorem gvals_prefix (x : List R) (gs hs : List RingGate) :
    ∃ W, gvals x (gs ++ hs) = gvals x gs ++ W := by
  rw [gvals_append]; exact foldl_prefix x hs _
theorem wval_append_valid (x V W : List R) {w : Wire} {a : ℕ} (h : w.valid a V.length) :
    wval x (V ++ W) w = wval x V w :=
  wval_append_of_lt x V W w (fun j hj => by subst hj; exact h)
theorem gval_append_valid (x V W : List R) {g : RingGate} {a : ℕ} (h : g.valid a V.length) :
    gval x (V ++ W) g = gval x V g := by
  cases g <;> simp only [gval, wval_append_valid x V W h.1, wval_append_valid x V W h.2]
theorem wval_gvals_append (x : List R) (gs hs : List RingGate) {w : Wire} {a : ℕ}
    (h : w.valid a gs.length) :
    wval x (gvals x (gs ++ hs)) w = wval x (gvals x gs) w := by
  obtain ⟨W, hW⟩ := gvals_prefix x gs hs
  rw [hW]
  exact wval_append_valid x _ W (by rwa [gvals_length])
theorem getD_map_zero (f : R →+* S) (l : List R) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp
theorem wval_map (f : R →+* S) (x V : List R) (w : Wire) :
    wval (x.map f) (V.map f) w = f (wval x V w) := by
  cases w with
  | input i => exact getD_map_zero f x i
  | integer z => simp [wval]
  | gate j => exact getD_map_zero f V j
theorem gval_map (f : R →+* S) (x V : List R) (g : RingGate) :
    gval (x.map f) (V.map f) g = f (gval x V g) := by
  cases g <;> simp [gval, wval_map]
theorem gvals_map (f : R →+* S) (x : List R) (gs : List RingGate) :
    gvals (x.map f) gs = (gvals x gs).map f := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => rw [gvals_snoc, gvals_snoc, ih, gval_map]; simp
theorem leval_map (f : R →+* S) (F : Circuit) (x : List R) :
    leval F (x.map f) = (leval F x).map f := by
  simp [leval, gvals_map, wval_map]
theorem wval_congr {x x' : List R} (hx : ∀ i, x.getD i 0 = x'.getD i 0) (V : List R) (w : Wire) :
    wval x V w = wval x' V w := by
  cases w with
  | input i => exact hx i
  | integer z => rfl
  | gate j => rfl
theorem gvals_congr {x x' : List R} (hx : ∀ i, x.getD i 0 = x'.getD i 0) (gs : List RingGate) :
    gvals x gs = gvals x' gs := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [gvals_snoc, gvals_snoc, ih]
    cases g <;> simp [gval, wval_congr hx]
theorem gvals_getD (x : List R) (gs : List RingGate) {a : ℕ} (i : ℕ) (hi : i < gs.length)
    (hv : gs[i].valid a i) :
    (gvals x gs).getD i 0 = gval x (gvals x gs) gs[i] := by
  have hsplit : gs = (gs.take i ++ [gs[i]]) ++ gs.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ, List.take_append_drop]
  have hlen : (gs.take i).length = i := by simp; omega
  obtain ⟨W, hW⟩ := gvals_prefix x (gs.take i ++ [gs[i]]) (gs.drop (i + 1))
  rw [← hsplit] at hW
  rw [hW, gvals_snoc, List.append_assoc]
  rw [gval_append_valid x _ _ (by rw [gvals_length, hlen]; exact hv)]
  rw [List.getD_append_right _ _ _ _ (by rw [gvals_length, hlen])]
  simp [gvals_length, hlen]
end
theorem muls_snoc (gs : List RingGate) (g : RingGate) :
    ((gs ++ [g]).filter RingGate.isMul).length =
      (gs.filter RingGate.isMul).length + (if RingGate.isMul g then 1 else 0) := by
  rw [List.filter_append]; cases h : RingGate.isMul g <;> simp [h]
theorem lins_snoc (gs : List RingGate) (g : RingGate) :
    ((gs ++ [g]).filter (fun g => !RingGate.isMul g)).length =
      (gs.filter (fun g => !RingGate.isMul g)).length + (if RingGate.isMul g then 0 else 1) := by
  rw [List.filter_append]; cases h : RingGate.isMul g <;> simp [h]
theorem count_mul_sum (gs : List RingGate) (dflt : RingGate) :
    (gs.filter RingGate.isMul).length =
      ∑ i ∈ Finset.range gs.length, if RingGate.isMul (gs.getD i dflt) then 1 else 0 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih]
    cases RingGate.isMul g <;> simp
theorem count_lin_sum (gs : List RingGate) (dflt : RingGate) :
    (gs.filter (fun g => !RingGate.isMul g)).length =
      ∑ i ∈ Finset.range gs.length, if RingGate.isMul (gs.getD i dflt) then 0 else 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih]
    cases RingGate.isMul g <;> simp
section
variable {R : Type*} [CommRing R]
theorem getD_map_of_zero {α : Type*} [Zero α] (f : α → R) (hf : f 0 = 0) (l : List α) (i : ℕ) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]
theorem getD_set_of_lt {α : Type*} (l : List α) (j i : ℕ) (v dflt : α) (hi : i < l.length) :
    (l.set j v).getD i dflt = if j = i then v else l.getD i dflt := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 <;> simp_all
theorem getD_mem_or {α : Type*} (l : List α) (i : ℕ) (dflt : α) :
    l.getD i dflt ∈ l ∨ l.getD i dflt = dflt := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; rfl
  | some v => left; exact List.mem_of_getElem? h
def dot (u v : List R) : R := (List.zipWith (· * ·) u v).sum
theorem dot_eq_sum (u v : List R) (h : u.length = v.length) :
    dot u v = ∑ i ∈ Finset.range u.length, u.getD i 0 * v.getD i 0 := by
  induction u generalizing v with
  | nil => simp [dot]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [dot, List.zipWith_cons_cons, List.sum_cons, List.getD_cons_succ,
        List.getD_cons_zero] at ih ⊢
      rw [ih v h]; ring
end
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC
def z0 : Wire := .integer 0
def dfltGate : RingGate := .add z0 z0
structure St where
  gs : List RingGate
  ag : List Wire
  ax : List Wire
def St.emit (s : St) (g : RingGate) : St := ⟨s.gs ++ [g], s.ag, s.ax⟩
def contrib (p : ℕ) (w c : Wire) (s : St) : St :=
  match w with
  | .gate j => ⟨s.gs ++ [.add (s.ag.getD j z0) c], s.ag.set j (.gate s.gs.length), s.ax⟩
  | .input j =>
    if p ≤ j then
      ⟨s.gs ++ [.add (s.ax.getD (j - p) z0) c], s.ag, s.ax.set (j - p) (.gate s.gs.length)⟩
    else s
  | .integer _ => s
def sig0 (p j : ℕ) : Wire := if j < p then .input j else z0
def prim (p : ℕ) (w : Wire) : Wire := Wire.subst (sig0 p) 0 w
def gstep (p i : ℕ) (g : RingGate) (s : St) : St :=
  match g with
  | .add u v => contrib p v (s.ag.getD i z0) (contrib p u (s.ag.getD i z0) s)
  | .sub u v =>
    contrib p v (.gate s.gs.length)
      (contrib p u (s.ag.getD i z0) (s.emit (.sub z0 (s.ag.getD i z0))))
  | .mul u v =>
    contrib p v (.gate (s.gs.length + 1))
      (contrib p u (.gate s.gs.length)
        ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u))))
def outPhase (p : ℕ) (outs : List Wire) : ℕ → St → St
  | 0, s => s
  | k + 1, s => contrib p (outs.getD k z0) (.input (p + k)) (outPhase p outs k s)
def gatePhase (p : ℕ) (gs : List RingGate) : ℕ → St → St
  | 0, s => s
  | k + 1, s => gatePhase p gs k (gstep p k (gs.getD k dfltGate) s)
def prep (p : ℕ) (F : Circuit) : List RingGate := F.gates.map (RingGate.subst (sig0 p) 0)
def tStart (F : Circuit) (p n : ℕ) : St :=
  ⟨prep p F, List.replicate F.gates.length z0, List.replicate n z0⟩
def tFinal (F : Circuit) (p n : ℕ) : St :=
  gatePhase p F.gates F.gates.length (outPhase p F.outputs F.outputs.length (tStart F p n))
def flatT' (F : Circuit) (p n : ℕ) : Circuit := ⟨(tFinal F p n).gs, (tFinal F p n).ax⟩
def Ext (s s' : St) : Prop := ∃ hs, s'.gs = s.gs ++ hs
theorem Ext.refl (s : St) : Ext s s := ⟨[], by simp⟩
theorem Ext.trans {s s' s'' : St} (h1 : Ext s s') (h2 : Ext s' s'') : Ext s s'' := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
theorem Ext.le {s s' : St} (h : Ext s s') : s.gs.length ≤ s'.gs.length := by
  obtain ⟨a, ha⟩ := h; rw [ha]; simp
structure Inv (P : List RingGate) (A N n : ℕ) (s : St) : Prop where
  ag_len : s.ag.length = N
  ax_len : s.ax.length = n
  pre : ∃ rest, s.gs = P ++ rest
  gv : ∀ i (h : i < s.gs.length), s.gs[i].valid A i
  agv : ∀ w ∈ s.ag, w.valid A s.gs.length
  axv : ∀ w ∈ s.ax, w.valid A s.gs.length
variable {P : List RingGate} {A N n : ℕ}
theorem Inv.getD_ag {s : St} (h : Inv P A N n s) (i : ℕ) :
    (s.ag.getD i z0).valid A s.gs.length := by
  rcases getD_mem_or s.ag i z0 with h1 | h1
  · exact h.agv _ h1
  · rw [h1]; trivial
theorem Inv.getD_ax {s : St} (h : Inv P A N n s) (i : ℕ) :
    (s.ax.getD i z0).valid A s.gs.length := by
  rcases getD_mem_or s.ax i z0 with h1 | h1
  · exact h.axv _ h1
  · rw [h1]; trivial
theorem gates_valid_snoc {gs : List RingGate} {g : RingGate}
    (h : ∀ i (h : i < gs.length), gs[i].valid A i) (hg : g.valid A gs.length) :
    ∀ i (h : i < (gs ++ [g]).length), (gs ++ [g])[i].valid A i := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h' : i < gs.length
  · rw [List.getElem_append_left h']; exact h i h'
  · have : i = gs.length := by omega
    subst this; simpa using hg
theorem wire_valid_succ {w : Wire} {L : ℕ} (h : w.valid A L) : w.valid A (L + 1) :=
  Wire.valid_mono h (by omega)
theorem Inv.emit {s : St} (h : Inv P A N n s) {g : RingGate} (hg : g.valid A s.gs.length) :
    Inv P A N n (s.emit g) := by
  obtain ⟨rest, hr⟩ := h.pre
  refine ⟨h.ag_len, h.ax_len, ⟨rest ++ [g], by simp [St.emit, hr]⟩, gates_valid_snoc h.gv hg,
    fun w hw => ?_, fun w hw => ?_⟩
  · simpa [St.emit] using wire_valid_succ (h.agv w hw)
  · simpa [St.emit] using wire_valid_succ (h.axv w hw)
theorem Ext.emit (s : St) (g : RingGate) : Ext s (s.emit g) := ⟨[g], rfl⟩
theorem set_valid {l : List Wire} {j L : ℕ} (hl : ∀ w ∈ l, w.valid A L) :
    ∀ w ∈ l.set j (.gate L), w.valid A (L + 1) := by
  intro w hw
  rcases List.mem_or_eq_of_mem_set hw with h | h
  · exact wire_valid_succ (hl w h)
  · subst h; show L < L + 1; omega
theorem Inv.contrib {s : St} (h : Inv P A N n s) (p : ℕ) (w : Wire) {c : Wire}
    (hc : c.valid A s.gs.length) :
    Inv P A N n (contrib p w c s) ∧ Ext s (contrib p w c s) := by
  obtain ⟨rest, hr⟩ := h.pre
  cases w with
  | gate j =>
    simp only [FT.contrib]
    refine ⟨⟨by rw [List.length_set]; exact h.ag_len, h.ax_len,
      ⟨rest ++ [.add (s.ag.getD j z0) c], by rw [hr, List.append_assoc]⟩,
      gates_valid_snoc h.gv ⟨h.getD_ag j, hc⟩, ?_, ?_⟩, ⟨_, rfl⟩⟩
    · have := set_valid (j := j) h.agv
      intro w hw; have := this w hw; simpa using this
    · intro w hw; simpa using wire_valid_succ (h.axv w hw)
  | input j =>
    by_cases hp : p ≤ j
    · simp only [FT.contrib, hp, if_true]
      refine ⟨⟨h.ag_len, by rw [List.length_set]; exact h.ax_len,
        ⟨rest ++ [.add (s.ax.getD (j - p) z0) c], by rw [hr, List.append_assoc]⟩,
        gates_valid_snoc h.gv ⟨h.getD_ax _, hc⟩, ?_, ?_⟩, ⟨_, rfl⟩⟩
      · intro w hw; simpa using wire_valid_succ (h.agv w hw)
      · have := set_valid (j := j - p) h.axv
        intro w hw; have := this w hw; simpa using this
    · simp only [FT.contrib, hp, if_false]; exact ⟨h, Ext.refl _⟩
  | integer z => exact ⟨h, Ext.refl _⟩
theorem Inv.mono_wire {s s' : St} (he : Ext s s') {w : Wire} (hw : w.valid A s.gs.length) :
    w.valid A s'.gs.length := Wire.valid_mono hw he.le
theorem Inv.len_ge {s : St} (h : Inv P A N n s) (hN : P.length = N) : N ≤ s.gs.length := by
  obtain ⟨rest, hr⟩ := h.pre; rw [hr]; simp [hN]
theorem prim_valid {p B L i : ℕ} (hpA : p ≤ A) (hiL : i ≤ L) {w : Wire} (hw : w.valid B i) :
    (prim p w).valid A L := by
  cases w with
  | input j =>
    simp only [prim, Wire.subst, sig0]
    split_ifs with hj
    · show j < A; omega
    · trivial
  | integer z => trivial
  | gate j => show j + 0 < L; have : j < i := hw; omega
theorem gate_valid_of_lt {L M : ℕ} (h : L < M) : (Wire.gate L).valid A M := h
theorem Inv.gstep {s : St} (h : Inv P A N n s) (hN : P.length = N) {p B i : ℕ} (hpA : p ≤ A)
    (hi : i < N) {g : RingGate} (hgv : g.valid B i) :
    Inv P A N n (gstep p i g s) ∧ Ext s (gstep p i g s) := by
  have hL := h.len_ge hN
  have hA := h.getD_ag i
  cases g with
  | add u v =>
    obtain ⟨h1, e1⟩ := h.contrib p u hA
    obtain ⟨h2, e2⟩ := h1.contrib p v (Inv.mono_wire e1 hA)
    exact ⟨h2, e1.trans e2⟩
  | sub u v =>
    have h0 := h.emit (g := .sub z0 (s.ag.getD i z0)) ⟨trivial, hA⟩
    have e0 := Ext.emit s (.sub z0 (s.ag.getD i z0))
    obtain ⟨h1, e1⟩ := h0.contrib p u (Inv.mono_wire e0 hA)
    have e01 := e0.trans e1
    obtain ⟨h2, e2⟩ := h1.contrib p v (c := .gate s.gs.length)
      (gate_valid_of_lt (by
        have := e1.le
        have h' : (s.emit (.sub z0 (s.ag.getD i z0))).gs.length = s.gs.length + 1 := by
          simp [St.emit]
        omega))
    exact ⟨h2, e01.trans e2⟩
  | mul u v =>
    have hpv : (prim p v).valid A s.gs.length := prim_valid hpA (by omega) hgv.2
    have hpu : (prim p u).valid A s.gs.length := prim_valid hpA (by omega) hgv.1
    have h0 := h.emit (g := .mul (s.ag.getD i z0) (prim p v)) ⟨hA, hpv⟩
    have e0 := Ext.emit s (.mul (s.ag.getD i z0) (prim p v))
    have h0' := h0.emit (g := .mul (s.ag.getD i z0) (prim p u))
      ⟨Inv.mono_wire e0 hA, Inv.mono_wire e0 hpu⟩
    have e0' := e0.trans (Ext.emit _ (.mul (s.ag.getD i z0) (prim p u)))
    obtain ⟨h1, e1⟩ := h0'.contrib p u (c := .gate s.gs.length)
      (gate_valid_of_lt (by simp [St.emit]))
    obtain ⟨h2, e2⟩ := h1.contrib p v (c := .gate (s.gs.length + 1))
      (gate_valid_of_lt (by
        have := e1.le
        have h' : ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
            (.mul (s.ag.getD i z0) (prim p u))).gs.length = s.gs.length + 2 := by
          simp [St.emit]
        omega))
    exact ⟨h2, (e0'.trans e1).trans e2⟩
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC TrivSqZeroExt
def RightHom (F : Circuit) (p n : ℕ) : Prop :=
  ∀ (S : Type) [CommRing S] (d x : List S) (c : S), d.length = p → x.length = n →
    leval F (d ++ x.map (c * ·)) = (leval F (d ++ x)).map (c * ·)
section sem
variable {R : Type} [CommRing R]
def val (inp : List R) (s : St) (w : Wire) : R := wval inp (gvals inp s.gs) w
variable {A : ℕ}
theorem val_ext {inp : List R} {s s' : St} (he : Ext s s') {w : Wire}
    (hw : w.valid A s.gs.length) : val inp s' w = val inp s w := by
  obtain ⟨hs, h⟩ := he
  unfold val; rw [h]; exact wval_gvals_append inp s.gs hs hw
theorem val_new (inp : List R) (s s' : St) (g : RingGate) (h : s'.gs = s.gs ++ [g]) :
    val inp s' (.gate s.gs.length) = gval inp (gvals inp s.gs) g := by
  unfold val; rw [h, gvals_snoc]
  simp only [wval]
  rw [List.getD_append_right _ _ _ _ (by rw [gvals_length])]
  simp [gvals_length]
theorem val_z0 (inp : List R) (s : St) : val inp s z0 = 0 := by simp [val, z0, wval]
def dualIn (d x : List R) : List (DualNumber R) :=
  d.map (fun r => (inl r : DualNumber R)) ++
    (x.map (fun r => (inl r : DualNumber R))).map (fun t => DualNumber.eps * t)
theorem dualIn_getD {d x : List R} {p : ℕ} (hd : d.length = p) (j : ℕ) :
    (dualIn d x).getD j 0 =
      if j < p then inl (d.getD j 0) else DualNumber.eps * inl (x.getD (j - p) 0) := by
  unfold dualIn
  split_ifs with hj
  · rw [List.getD_append _ _ _ _ (by simp [hd]; exact hj)]
    exact getD_map_of_zero _ (by simp) d j
  · rw [List.getD_append_right _ _ _ _ (by simp [hd]; omega)]
    simp only [List.length_map, hd]
    rw [getD_map_of_zero (fun t => DualNumber.eps * t) (mul_zero _),
      getD_map_of_zero _ (by simp) x]
def Tw (F : Circuit) (d x : List R) (w : Wire) : R :=
  (wval (dualIn d x) (gvals (dualIn d x) F.gates) w).snd
def Phi (F : Circuit) (n : ℕ) (d y x : List R) (s : St) (k : ℕ) : R :=
  (∑ i ∈ Finset.range k, val (d ++ y) s (s.ag.getD i z0) * Tw F d x (.gate i)) +
  ∑ j ∈ Finset.range n, val (d ++ y) s (s.ax.getD j z0) * x.getD j 0
variable {F : Circuit} {p N n : ℕ} {d y x : List R}
theorem Tw_input (hd : d.length = p) (j : ℕ) :
    Tw F d x (.input j) = if p ≤ j then x.getD (j - p) 0 else 0 := by
  unfold Tw; simp only [wval]; rw [dualIn_getD hd]
  split_ifs <;> first | omega | simp
theorem Tw_integer (z : ℤ) : Tw F d x (.integer z) = 0 := by simp [Tw, wval]
theorem sum_set_getD (k : ℕ) (l : List Wire) (hk : k ≤ l.length) (j : ℕ) (G : Wire)
    (f : Wire → R) (t : ℕ → R) (c : R) (hG : f G = f (l.getD j z0) + c) :
    ∑ i ∈ Finset.range k, f ((l.set j G).getD i z0) * t i =
      (∑ i ∈ Finset.range k, f (l.getD i z0) * t i) + if j < k then c * t j else 0 := by
  rw [show (if j < k then c * t j else 0) = ∑ i ∈ Finset.range k, if j = i then c * t i else 0 by
    rw [Finset.sum_ite_eq]; simp]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [getD_set_of_lt l j i G z0 (by omega)]
  split_ifs with h
  · subst h; rw [hG]; ring
  · ring
theorem sum_val_ext {inp : List R} {s s' : St} (he : Ext s s') (l : List Wire)
    (hl : ∀ i, (l.getD i z0).valid A s.gs.length) (k : ℕ) (t : ℕ → R) :
    ∑ i ∈ Finset.range k, val inp s' (l.getD i z0) * t i =
      ∑ i ∈ Finset.range k, val inp s (l.getD i z0) * t i :=
  Finset.sum_congr rfl (fun i _ => by rw [val_ext he (hl i)])
variable {P : List RingGate}
theorem Phi_ext {s s' : St} (h : Inv P A N n s) (he : Ext s s') (hag : s'.ag = s.ag)
    (hax : s'.ax = s.ax) (k : ℕ) : Phi F n d y x s' k = Phi F n d y x s k := by
  unfold Phi
  rw [hag, hax, sum_val_ext he _ h.getD_ag, sum_val_ext he _ h.getD_ax]
theorem Phi_contrib {s : St} (h : Inv P A N n s) (hd : d.length = p) (hx : x.length = n)
    {k : ℕ} (hk : k ≤ N) (w : Wire) (hw : ∀ j, w = .gate j → j < k) {c : Wire}
    (hc : c.valid A s.gs.length) :
    Phi F n d y x (contrib p w c s) k = Phi F n d y x s k + val (d ++ y) s c * Tw F d x w := by
  obtain ⟨_, he⟩ := h.contrib p w hc
  cases w with
  | gate j =>
    have hj := hw j rfl
    have hG : val (d ++ y) (contrib p (.gate j) c s) (.gate s.gs.length) =
        val (d ++ y) (contrib p (.gate j) c s) (s.ag.getD j z0) + val (d ++ y) s c := by
      rw [val_new (d ++ y) s _ _ rfl, val_ext he (h.getD_ag j)]; rfl
    unfold Phi
    simp only [contrib] at hG ⊢
    rw [sum_set_getD k s.ag (by rw [h.ag_len]; exact hk) j _ _ _ _ hG, if_pos hj]
    rw [sum_val_ext (s := s) ⟨_, rfl⟩ _ h.getD_ag, sum_val_ext (s := s) ⟨_, rfl⟩ _ h.getD_ax]
    unfold Tw; ring
  | input j =>
    rw [Tw_input hd]
    by_cases hp : p ≤ j
    · have hG : val (d ++ y) (contrib p (.input j) c s) (.gate s.gs.length) =
          val (d ++ y) (contrib p (.input j) c s) (s.ax.getD (j - p) z0) + val (d ++ y) s c := by
        rw [val_new (d ++ y) s _ (.add (s.ax.getD (j - p) z0) c) (by simp only [contrib, hp, if_true]),
          val_ext he (h.getD_ax _)]; rfl
      unfold Phi
      simp only [contrib, hp, if_true] at hG ⊢
      rw [sum_set_getD n s.ax (by rw [h.ax_len]) (j - p) _ _ _ _ hG]
      rw [sum_val_ext (s := s) ⟨_, rfl⟩ _ h.getD_ag, sum_val_ext (s := s) ⟨_, rfl⟩ _ h.getD_ax]
      split_ifs with h2
      · ring
      · rw [List.getD_eq_default _ _ (by omega)]; ring
    · simp [contrib, hp]
  | integer z => simp [contrib, Tw_integer]
theorem gvals_prep (hd : d.length = p) :
    gvals (d ++ y) (prep p F) = gvals d F.gates := by
  have := gvals_subst (d ++ y) d [] F.gates (sig0 p) (by
    intro i W'
    simp only [sig0]
    split_ifs with hi
    · simp only [wval]; rw [List.getD_append _ _ _ _ (by omega)]
    · simp only [z0, wval, Int.cast_zero]
      rw [List.getD_eq_default _ _ (by omega)])
  simpa [prep, gvals] using this
theorem dual_fst (hd : d.length = p) (w : Wire) :
    (wval (dualIn d x) (gvals (dualIn d x) F.gates) w).fst = wval d (gvals d F.gates) w := by
  let f : DualNumber R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  have h1 : ∀ i, ((dualIn d x).map f).getD i 0 = d.getD i 0 := by
    intro i
    rw [getD_map_zero f, dualIn_getD hd]
    split_ifs with hi
    · simp [f]
    · simp [f]; rw [List.getElem?_eq_none (by omega)]; rfl
  calc (wval (dualIn d x) (gvals (dualIn d x) F.gates) w).fst
      = f (wval (dualIn d x) (gvals (dualIn d x) F.gates) w) := rfl
    _ = wval ((dualIn d x).map f) ((gvals (dualIn d x) F.gates).map f) w :=
        (wval_map f _ _ w).symm
    _ = wval ((dualIn d x).map f) (gvals ((dualIn d x).map f) F.gates) w := by rw [gvals_map]
    _ = wval d (gvals d F.gates) w := by rw [gvals_congr h1, wval_congr h1]
theorem val_prim {s : St} (h : Inv (prep p F) A N n s) (hd : d.length = p) {w : Wire}
    (hw : ∀ j, w = .gate j → j < F.gates.length) :
    val (d ++ y) s (prim p w) = wval d (gvals d F.gates) w := by
  obtain ⟨rest, hr⟩ := h.pre
  obtain ⟨W, hW⟩ := gvals_prefix (d ++ y) (prep p F) rest
  unfold val; rw [hr, hW, gvals_prep hd]
  cases w with
  | input j =>
    simp only [prim, Wire.subst, sig0]
    split_ifs with hj
    · simp only [wval]; rw [List.getD_append _ _ _ _ (by omega)]
    · simp only [z0, wval, Int.cast_zero]; rw [List.getD_eq_default _ _ (by omega)]
  | integer z => rfl
  | gate j =>
    simp only [prim, Wire.subst, wval, Nat.add_zero]
    rw [List.getD_append _ _ _ _ (by rw [gvals_length]; exact hw j rfl)]
theorem Tw_gate {B : ℕ} (hF : Valid F B) (i : ℕ) (hi : i < F.gates.length) :
    Tw F d x (.gate i) =
      (gval (dualIn d x) (gvals (dualIn d x) F.gates) F.gates[i]).snd := by
  unfold Tw; simp only [wval]
  rw [gvals_getD (dualIn d x) F.gates i hi (hF.1 ⟨i, hi⟩)]
end sem
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC
def NegForm (F : Circuit) : Prop := ∀ g ∈ F.gates, ∀ u v, g = RingGate.sub u v → u = .integer 0
def ofDflt : RingGate := .add (.integer 0) (.integer 0)
section defs
variable (a M : ℕ)
def opC (w : Wire) : DivisionFree.Circuit (Fin M) PUnit :=
  match w with
  | .input i => if h : i < M then .wire (fun _ => ⟨i, h⟩) else .zero
  | .integer z => .integer z
  | .gate j => if h : a + j < M then .wire (fun _ => ⟨a + j, h⟩) else .zero
def boolSel : Bool → PUnit ⊕ PUnit := fun b => if b then Sum.inr PUnit.unit else Sum.inl PUnit.unit
def pairC (u v : Wire) : DivisionFree.Circuit (Fin M) Bool :=
  .comp (.pair (opC a M u) (opC a M v)) (.wire boolSel)
def gateC : RingGate → DivisionFree.Circuit (Fin M) PUnit
  | .add u v => .comp (pairC a M u v) .add
  | .mul u v => .comp (pairC a M u v) .mul
  | .sub u v =>
    if u = .integer 0 then .comp (opC a M v) .neg
    else .comp (.pair (opC a M u) (.comp (opC a M v) .neg)) (.comp (.wire boolSel) .add)
def stepC (k : ℕ) (g : RingGate) : DivisionFree.Circuit (Fin M) (Fin M) :=
  .comp (.bundle fun i : Fin M => if i.val = a + k then gateC a M g else .wire fun _ => i)
    (.wire fun i => (i, PUnit.unit))
def initC : DivisionFree.Circuit (Fin a) (Fin M) :=
  .comp (.bundle fun i : Fin M =>
      if h : i.val < a then .wire (fun _ : PUnit => (⟨i.val, h⟩ : Fin a)) else .zero)
    (.wire fun i => (i, PUnit.unit))
def chainC (gs : List RingGate) : ℕ → DivisionFree.Circuit (Fin a) (Fin M)
  | 0 => initC a M
  | k + 1 => .comp (chainC gs k) (stepC a M k (gs.getD k ofDflt))
def outC (outs : List Wire) (b : ℕ) : DivisionFree.Circuit (Fin M) (Fin b) :=
  .comp (.bundle fun o : Fin b => opC a M (outs.getD o.val (.integer 0)))
    (.wire fun o => (o, PUnit.unit))
end defs
def ofFlat' (F : Circuit) (a b : ℕ) : DivisionFree.Circuit (Fin a) (Fin b) :=
  .comp (chainC a (a + F.gates.length) F.gates F.gates.length)
    (outC a (a + F.gates.length) F.outputs b)
section count
variable {a M : ℕ}
theorem opC_muls (w : Wire) : (opC a M w).multiplications = 0 := by
  cases w <;> simp only [opC] <;> first | rfl | (split_ifs <;> rfl)
theorem opC_lins (w : Wire) : (opC a M w).additions + (opC a M w).negations = 0 := by
  cases w <;> simp only [opC] <;> first | rfl | (split_ifs <;> rfl)
theorem gateC_muls (g : RingGate) :
    (gateC a M g).multiplications = if RingGate.isMul g then 1 else 0 := by
  cases g with
  | add u v => simp [gateC, pairC, opC_muls, RingGate.isMul]
  | mul u v => simp [gateC, pairC, opC_muls, RingGate.isMul]
  | sub u v =>
    have hm : RingGate.isMul (.sub u v) = false := rfl
    simp only [gateC, hm]; split_ifs <;> simp_all [opC_muls]
theorem gateC_lins (g : RingGate) (hg : ∀ u v, g = RingGate.sub u v → u = .integer 0) :
    (gateC a M g).additions + (gateC a M g).negations =
      if RingGate.isMul g then 0 else 1 := by
  have h1 := @opC_lins a M
  cases g with
  | add u v =>
    simp only [gateC, pairC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations,
      RingGate.isMul]
    have := h1 u; have := h1 v; simp; omega
  | mul u v =>
    simp only [gateC, pairC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations,
      RingGate.isMul]
    have := h1 u; have := h1 v; simp; omega
  | sub u v =>
    have hu := hg u v rfl
    simp only [gateC, hu, if_true, DivisionFree.Circuit.additions,
      DivisionFree.Circuit.negations, RingGate.isMul]
    have := h1 v; simp; omega
theorem sum_fin_ite {M : ℕ} (c : ℕ) (t : ℕ) (ht : t < M) (f : Fin M → ℕ)
    (hf : ∀ i : Fin M, i.val ≠ t → f i = 0) (hc : f ⟨t, ht⟩ = c) : ∑ i : Fin M, f i = c := by
  rw [Finset.sum_eq_single ⟨t, ht⟩ (fun i _ hi => hf i (fun h => hi (Fin.ext h)))
    (fun h => absurd (Finset.mem_univ _) h)]
  exact hc
theorem stepC_muls (k : ℕ) (g : RingGate) (hk : a + k < M) :
    (stepC a M k g).multiplications = (gateC a M g).multiplications := by
  simp only [stepC, DivisionFree.Circuit.multiplications, Nat.add_zero]
  apply sum_fin_ite _ (a + k) hk
  · intro i hi; rw [if_neg hi]; rfl
  · simp
theorem stepC_lins (k : ℕ) (g : RingGate) (hk : a + k < M) :
    (stepC a M k g).additions + (stepC a M k g).negations =
      (gateC a M g).additions + (gateC a M g).negations := by
  simp only [stepC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations, Nat.add_zero]
  rw [← Finset.sum_add_distrib]
  apply sum_fin_ite _ (a + k) hk
  · intro i hi; rw [if_neg hi]; rfl
  · simp
theorem initC_muls : (initC a M).multiplications = 0 := by
  simp only [initC, DivisionFree.Circuit.multiplications, Nat.add_zero]
  apply Finset.sum_eq_zero; intro i _; split_ifs <;> rfl
theorem initC_lins : (initC a M).additions + (initC a M).negations = 0 := by
  simp only [initC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations, Nat.add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _; split_ifs <;> rfl
theorem chainC_muls (gs : List RingGate) (k : ℕ) (hk : a + k ≤ M) :
    (chainC a M gs k).multiplications =
      ∑ i ∈ Finset.range k, if RingGate.isMul (gs.getD i ofDflt) then 1 else 0 := by
  induction k with
  | zero => simp [chainC, initC_muls]
  | succ k ih =>
    simp only [chainC, DivisionFree.Circuit.multiplications]
    rw [ih (by omega), Finset.sum_range_succ, stepC_muls k _ (by omega), gateC_muls]
theorem chainC_lins (gs : List RingGate) (k : ℕ) (hk : a + k ≤ M)
    (hg : ∀ i < k, ∀ u v, gs.getD i ofDflt = RingGate.sub u v → u = .integer 0) :
    (chainC a M gs k).additions + (chainC a M gs k).negations =
      ∑ i ∈ Finset.range k, if RingGate.isMul (gs.getD i ofDflt) then 0 else 1 := by
  induction k with
  | zero => simp [chainC, initC_lins]
  | succ k ih =>
    simp only [chainC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    have h1 := ih (by omega) (fun i hi => hg i (by omega))
    have h2 := stepC_lins (a := a) (M := M) k (gs.getD k ofDflt) (by omega)
    have h3 := gateC_lins (a := a) (M := M) (gs.getD k ofDflt) (hg k (by omega))
    rw [Finset.sum_range_succ]; omega
theorem outC_muls (outs : List Wire) (b : ℕ) : (outC a M outs b).multiplications = 0 := by
  simp only [outC, DivisionFree.Circuit.multiplications, Nat.add_zero, opC_muls]
  simp
theorem outC_lins (outs : List Wire) (b : ℕ) :
    (outC a M outs b).additions + (outC a M outs b).negations = 0 := by
  simp only [outC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations, Nat.add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _; exact opC_lins _
end count
section eval
variable {R : Type} [CommRing R] {a M : ℕ}
def slots (xs V : List R) (a k : ℕ) {M : ℕ} (i : Fin M) : R :=
  if i.val < a then xs.getD i.val 0 else if i.val < a + k then V.getD (i.val - a) 0 else 0
theorem opC_eval (xs V : List R) {k : ℕ} (hkM : a + k ≤ M) {w : Wire} (hw : w.valid a k) :
    (opC a M w).eval (slots xs V a k) PUnit.unit = wval xs V w := by
  cases w with
  | input i =>
    have hi : i < a := hw
    simp only [opC, dif_pos (show i < M by omega), DivisionFree.Circuit.eval_wire, slots,
      if_pos hi, wval]
  | integer z => simp [opC, wval]
  | gate j =>
    have hj : j < k := hw
    simp only [opC, dif_pos (show a + j < M by omega), DivisionFree.Circuit.eval_wire, slots,
      wval]
    rw [if_neg (by omega), if_pos (by omega)]; simp
theorem gateC_eval (xs V : List R) {k : ℕ} (hkM : a + k ≤ M) {g : RingGate}
    (hg : g.valid a k) :
    (gateC a M g).eval (slots xs V a k) PUnit.unit = gval xs V g := by
  cases g with
  | add u v =>
    simp [gateC, pairC, boolSel, opC_eval xs V hkM hg.1, opC_eval xs V hkM hg.2, gval]
  | mul u v =>
    simp [gateC, pairC, boolSel, opC_eval xs V hkM hg.1, opC_eval xs V hkM hg.2, gval]
  | sub u v =>
    simp only [gateC]
    split_ifs with hu
    · subst hu; simp [opC_eval xs V hkM hg.2, gval, wval]
    · simp [boolSel, opC_eval xs V hkM hg.1, opC_eval xs V hkM hg.2, gval, sub_eq_add_neg]
theorem chainC_eval (x : Fin a → R) (gs : List RingGate)
    (hgs : ∀ i (h : i < gs.length), gs[i].valid a i) (hM : a + gs.length ≤ M) (k : ℕ)
    (hk : k ≤ gs.length) :
    (chainC a M gs k).eval x = slots (List.ofFn x) (gvals (List.ofFn x) gs) a k := by
  induction k with
  | zero =>
    funext i
    simp only [chainC, initC, DivisionFree.Circuit.eval_comp, DivisionFree.Circuit.eval_wire,
      DivisionFree.Circuit.eval_bundle, slots]
    by_cases hi : i.val < a
    · rw [dif_pos hi, if_pos hi]; simp [List.getD_eq_getElem?_getD, hi]
    · rw [dif_neg hi, if_neg hi, if_neg (by omega)]; rfl
  | succ k ih =>
    funext i
    simp only [chainC, stepC, DivisionFree.Circuit.eval_comp, DivisionFree.Circuit.eval_wire,
      DivisionFree.Circuit.eval_bundle]
    rw [ih (by omega)]
    by_cases hi : i.val = a + k
    · rw [if_pos hi, List.getD_eq_getElem _ _ (by omega),
        gateC_eval _ _ (by omega) (hgs k (by omega))]
      simp only [slots]
      rw [if_neg (by omega), if_pos (by omega), hi, Nat.add_sub_cancel_left,
        gvals_getD _ gs k (by omega) (hgs k (by omega))]
    · rw [if_neg hi]
      simp only [DivisionFree.Circuit.eval_wire, slots]
      split_ifs <;> first | rfl | omega
end eval
theorem ofFlat'_rep {F : Circuit} {a b : ℕ} (hF : Valid F a) (hb : F.outputs.length = b)
    (hneg : NegForm F) :
    Rep F (ofFlat' F a b) (Equiv.refl _) (Equiv.refl _) := by
  have hgs : ∀ i (h : i < F.gates.length), F.gates[i].valid a i := fun i h => hF.1 ⟨i, h⟩
  refine ⟨hF, hb, ?_, ?_, ?_⟩
  · simp only [ofFlat', DivisionFree.Circuit.multiplications]
    rw [chainC_muls _ _ (le_refl _), outC_muls, Nat.add_zero, muls]
    exact count_mul_sum F.gates ofDflt
  · have h1 := chainC_lins (a := a) (M := a + F.gates.length) F.gates F.gates.length (le_refl _)
      (fun i hi u v hg => hneg (F.gates.getD i ofDflt)
        (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _) u v hg)
    have h2 := outC_lins (a := a) (M := a + F.gates.length) F.outputs b
    simp only [ofFlat', DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    rw [lins, count_lin_sum F.gates ofDflt]
    omega
  · intro R _ x
    simp only [Equiv.refl_symm, Equiv.refl_apply]
    unfold leval
    apply List.ext_getElem
    · simp [hb]
    · intro o h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, ofFlat', DivisionFree.Circuit.eval_comp,
        outC, DivisionFree.Circuit.eval_wire, DivisionFree.Circuit.eval_bundle]
      rw [chainC_eval x F.gates hgs (le_refl _) _ (le_refl _)]
      have ho : o < F.outputs.length := by simpa using h1
      rw [opC_eval _ _ (le_refl _) (by rw [List.getD_eq_getElem _ _ ho]; exact hF.2 _ (List.getElem_mem ho)),
        List.getD_eq_getElem _ _ ho]
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC TrivSqZeroExt
section sem
variable {R : Type} [CommRing R] {F : Circuit} {p n m : ℕ} {d y x : List R}
theorem gate_ops_lt {B i : ℕ} {u : Wire} (hu : u.valid B i) : ∀ j, u = .gate j → j < i := by
  intro j hj; subst hj; exact hu
theorem Phi_gstep {s : St} (h : Inv (prep p F) (p + m) F.gates.length n s) (hd : d.length = p) (hx : x.length = n)
    (hF : Valid F (p + n)) (i : ℕ) (hi : i < F.gates.length) :
    Phi F n d y x (gstep p i (F.gates.getD i dfltGate) s) i = Phi F n d y x s (i + 1) := by
  have hN : (prep p F).length = F.gates.length := by simp [prep]
  have hL := h.len_ge hN
  have hAv := h.getD_ag i
  have hpA : p ≤ p + m := by omega
  have hS : Phi F n d y x s (i + 1) =
      Phi F n d y x s i + val (d ++ y) s (s.ag.getD i z0) * Tw F d x (.gate i) := by
    unfold Phi; rw [Finset.sum_range_succ]; ring
  rw [hS, List.getD_eq_getElem _ _ hi]
  have hT := Tw_gate (d := d) (x := x) hF i hi
  have hgv : F.gates[i].valid (p + n) i := hF.1 ⟨i, hi⟩
  generalize F.gates[i] = g at hT hgv
  have hik : i ≤ F.gates.length := le_of_lt hi
  cases g with
  | add u v =>
    obtain ⟨h1, e1⟩ := h.contrib p u hAv
    simp only [gstep]
    rw [Phi_contrib h1 hd hx hik v (gate_ops_lt hgv.2) (Inv.mono_wire e1 hAv),
      Phi_contrib h hd hx hik u (gate_ops_lt hgv.1) hAv, val_ext e1 hAv, hT]
    simp only [gval, snd_add]
    unfold Tw; ring
  | sub u v =>
    have h0 := h.emit (g := .sub z0 (s.ag.getD i z0)) ⟨trivial, hAv⟩
    have e0 := Ext.emit s (.sub z0 (s.ag.getD i z0))
    obtain ⟨h1, e1⟩ := h0.contrib p u (Inv.mono_wire e0 hAv)
    have hlt : s.gs.length < (contrib p u (s.ag.getD i z0) (s.emit (.sub z0 (s.ag.getD i z0)))).gs.length := by
      have := e1.le
      have h' : (s.emit (.sub z0 (s.ag.getD i z0))).gs.length = s.gs.length + 1 := by
        simp [St.emit]
      omega
    simp only [gstep]
    rw [Phi_contrib h1 hd hx hik v (gate_ops_lt hgv.2) (gate_valid_of_lt hlt),
      Phi_contrib h0 hd hx hik u (gate_ops_lt hgv.1) (Inv.mono_wire e0 hAv),
      Phi_ext h e0 rfl rfl, val_ext e0 hAv,
      val_ext (A := p + m) e1 (gate_valid_of_lt (by simp [St.emit])),
      val_new (d ++ y) s _ _ rfl, hT]
    have hz : wval (d ++ y) (gvals (d ++ y) s.gs) z0 = 0 := by simp [z0, wval]
    simp only [gval, snd_sub, hz]
    unfold val Tw; ring
  | mul u v =>
    have hpv : (prim p v).valid (p + m) s.gs.length := prim_valid hpA (by omega) hgv.2
    have hpu : (prim p u).valid (p + m) s.gs.length := prim_valid hpA (by omega) hgv.1
    have h0 := h.emit (g := .mul (s.ag.getD i z0) (prim p v)) ⟨hAv, hpv⟩
    have e0 := Ext.emit s (.mul (s.ag.getD i z0) (prim p v))
    have h0' := h0.emit (g := .mul (s.ag.getD i z0) (prim p u))
      ⟨Inv.mono_wire e0 hAv, Inv.mono_wire e0 hpu⟩
    have e0' := Ext.emit (s.emit (.mul (s.ag.getD i z0) (prim p v)))
      (.mul (s.ag.getD i z0) (prim p u))
    have hg0 : (Wire.gate s.gs.length).valid (p + m)
        ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
          (.mul (s.ag.getD i z0) (prim p u))).gs.length := gate_valid_of_lt (by simp [St.emit])
    obtain ⟨h1, e1⟩ := h0'.contrib p u hg0
    have hg1 : (Wire.gate (s.gs.length + 1)).valid (p + m)
        (contrib p u (.gate s.gs.length) ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
          (.mul (s.ag.getD i z0) (prim p u)))).gs.length :=
      gate_valid_of_lt (by
        have := e1.le
        have h' : ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
            (.mul (s.ag.getD i z0) (prim p u))).gs.length = s.gs.length + 2 := by
          simp [St.emit]
        omega)
    simp only [gstep]
    rw [Phi_contrib h1 hd hx hik v (gate_ops_lt hgv.2) hg1,
      Phi_contrib h0' hd hx hik u (gate_ops_lt hgv.1) hg0,
      Phi_ext h0 e0' rfl rfl, Phi_ext h e0 rfl rfl]
    have v1 : val (d ++ y) (contrib p u (.gate s.gs.length)
        ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u))))
        (.gate (s.gs.length + 1)) =
        val (d ++ y) ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
          (.mul (s.ag.getD i z0) (prim p u))) (.gate (s.gs.length + 1)) :=
      val_ext (A := p + m) e1 (gate_valid_of_lt (by simp [St.emit]))
    have v2 : val (d ++ y) ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
          (.mul (s.ag.getD i z0) (prim p u))) (.gate s.gs.length) =
        val (d ++ y) (s.emit (.mul (s.ag.getD i z0) (prim p v))) (.gate s.gs.length) :=
      val_ext (A := p + m) e0' (gate_valid_of_lt (by simp [St.emit]))
    have v3 : val (d ++ y) (s.emit (.mul (s.ag.getD i z0) (prim p v))) (.gate s.gs.length) =
        val (d ++ y) s (s.ag.getD i z0) * val (d ++ y) s (prim p v) := by
      rw [val_new (d ++ y) s _ (.mul (s.ag.getD i z0) (prim p v)) rfl]; rfl
    have hl : (s.emit (.mul (s.ag.getD i z0) (prim p v))).gs.length = s.gs.length + 1 := by
      simp [St.emit]
    have hnew : val (d ++ y) ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit
        (.mul (s.ag.getD i z0) (prim p u))) (.gate (s.gs.length + 1)) =
        val (d ++ y) s (s.ag.getD i z0) * val (d ++ y) s (prim p u) := by
      have := val_new (d ++ y) (s.emit (.mul (s.ag.getD i z0) (prim p v)))
        ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u)))
        (.mul (s.ag.getD i z0) (prim p u)) rfl
      rw [hl] at this
      rw [this]
      change val _ (s.emit _) _ * val _ (s.emit _) _ = _
      rw [val_ext (Ext.emit s _) hAv, val_ext (Ext.emit s _) hpu]
    rw [v1, v2, v3]
    rw [hnew, val_prim h hd (fun j hj => by have := gate_ops_lt hgv.2 j hj; omega),
      val_prim h hd (fun j hj => by have := gate_ops_lt hgv.1 j hj; omega), hT]
    simp only [gval, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    rw [← dual_fst (x := x) hd u, ← dual_fst (x := x) hd v]
    change _ = _ + val (d ++ y) s (s.ag.getD i z0) * _
    unfold Tw val; ring
end sem
section inv
variable {F : Circuit} {p n m : ℕ}
theorem subst_valid {i : ℕ} {g : RingGate} (hg : g.valid (p + n) i) :
    (RingGate.subst (sig0 p) 0 g).valid (p + m) i := by
  have hw : ∀ w : Wire, w.valid (p + n) i → (Wire.subst (sig0 p) 0 w).valid (p + m) i := by
    intro w hw
    cases w with
    | input j =>
      simp only [Wire.subst, sig0]; split_ifs with hj
      · show j < p + m; omega
      · trivial
    | integer z => trivial
    | gate j => show j + 0 < i; have : j < i := hw; omega
  cases g with
  | add u v => exact ⟨hw u hg.1, hw v hg.2⟩
  | sub u v => exact ⟨hw u hg.1, hw v hg.2⟩
  | mul u v => exact ⟨hw u hg.1, hw v hg.2⟩
theorem getD_replicate_z0 (k i : ℕ) : (List.replicate k z0).getD i z0 = z0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem tStart_inv (hF : Valid F (p + n)) :
    Inv (prep p F) (p + m) F.gates.length n (tStart F p n) := by
  refine ⟨by simp [tStart], by simp [tStart], ⟨[], by simp [tStart]⟩, ?_, ?_, ?_⟩
  · intro i hi
    simp only [tStart, prep, List.length_map] at hi ⊢
    rw [List.getElem_map]
    exact subst_valid (hF.1 ⟨i, hi⟩)
  · intro w hw; rw [List.eq_of_mem_replicate hw]; trivial
  · intro w hw; rw [List.eq_of_mem_replicate hw]; trivial
theorem outPhase_inv {s : St} (h : Inv (prep p F) (p + m) F.gates.length n s) (k : ℕ)
    (hk : k ≤ m) :
    Inv (prep p F) (p + m) F.gates.length n (outPhase p F.outputs k s) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ((ih (by omega)).contrib p _ (c := .input (p + k)) (show p + k < p + m by omega)).1
theorem gatePhase_inv (hF : Valid F (p + n)) (k : ℕ) (s : St)
    (h : Inv (prep p F) (p + m) F.gates.length n s) (hk : k ≤ F.gates.length) :
    Inv (prep p F) (p + m) F.gates.length n (gatePhase p F.gates k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    have hkN : k < F.gates.length := by omega
    have hg := hF.1 ⟨k, hkN⟩
    simp only [gatePhase]
    apply ih _ _ (by omega)
    rw [List.getD_eq_getElem _ _ hkN]
    exact (h.gstep (by simp [prep]) (by omega : p ≤ p + m) hkN hg).1
theorem tFinal_inv (hF : Valid F (p + n)) (hm : F.outputs.length = m) :
    Inv (prep p F) (p + m) F.gates.length n (tFinal F p n) := by
  unfold tFinal; rw [hm]
  exact gatePhase_inv hF _ _ (outPhase_inv (tStart_inv hF) m le_rfl) le_rfl
end inv
section phases
variable {R : Type} [CommRing R] {F : Circuit} {p n m : ℕ} {d y x : List R}
theorem outPhase_Phi {s : St} (h : Inv (prep p F) (p + m) F.gates.length n s)
    (hd : d.length = p) (hx : x.length = n) (hF : Valid F (p + n)) (k : ℕ) (hk : k ≤ m) :
    Phi F n d y x (outPhase p F.outputs k s) F.gates.length =
      Phi F n d y x s F.gates.length +
        ∑ i ∈ Finset.range k, y.getD i 0 * Tw F d x (F.outputs.getD i z0) := by
  induction k with
  | zero => simp [outPhase]
  | succ k ih =>
    have h1 := outPhase_inv h k (by omega)
    have hc : (Wire.input (p + k)).valid (p + m) (outPhase p F.outputs k s).gs.length := by
      show p + k < p + m; omega
    have hw : ∀ j, F.outputs.getD k z0 = .gate j → j < F.gates.length := by
      intro j hj
      rcases getD_mem_or F.outputs k z0 with hmem | hmem
      · have := hF.2 _ hmem; rw [hj] at this; exact this
      · rw [hmem] at hj; cases hj
    simp only [outPhase]
    rw [Phi_contrib h1 hd hx (le_refl _) _ hw hc, ih (by omega), Finset.sum_range_succ]
    have : val (d ++ y) (outPhase p F.outputs k s) (.input (p + k)) = y.getD k 0 := by
      simp only [val, wval]; rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega
    rw [this]; ring
theorem gatePhase_Phi (hd : d.length = p) (hx : x.length = n) (hF : Valid F (p + n)) (k : ℕ)
    (s : St) (h : Inv (prep p F) (p + m) F.gates.length n s) (hk : k ≤ F.gates.length) :
    Phi F n d y x (gatePhase p F.gates k s) 0 = Phi F n d y x s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hkN : k < F.gates.length := by omega
    have h1 : Inv (prep p F) (p + m) F.gates.length n (gstep p k (F.gates.getD k dfltGate) s) := by
      rw [List.getD_eq_getElem _ _ hkN]
      exact (h.gstep (by simp [prep]) (by omega : p ≤ p + m) hkN (hF.1 ⟨k, hkN⟩)).1
    simp only [gatePhase]
    rw [ih _ h1 (by omega), Phi_gstep h hd hx hF k hkN]
theorem tStart_Phi (k : ℕ) : Phi F n d y x (tStart F p n) k = 0 := by
  simp [Phi, tStart, getD_replicate_z0, val_z0]
theorem leval_getD (C : Circuit) (inp : List R) (j : ℕ) (hj : j < C.outputs.length) :
    (leval C inp).getD j 0 = wval inp (gvals inp C.gates) (C.outputs.getD j z0) := by
  unfold leval
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]
theorem Tw_out (hH : RightHom F p n) (hd : d.length = p) (hx : x.length = n) (k : ℕ)
    (hk : k < F.outputs.length) :
    Tw F d x (F.outputs.getD k z0) = (leval F (d ++ x)).getD k 0 := by
  have H := hH (DualNumber R) (d.map (fun r => (inl r : DualNumber R)))
    (x.map (fun r => (inl r : DualNumber R))) DualNumber.eps (by simp [hd]) (by simp [hx])
  have e1 : d.map (fun r => (inl r : DualNumber R)) ++ x.map (fun r => (inl r : DualNumber R)) =
      (d ++ x).map (inlHom R R) := by
    rw [List.map_append]; rfl
  rw [e1, leval_map] at H
  have H2 := congrArg (fun l => (l.getD k 0).snd) H
  simp only at H2
  change ((leval F (dualIn d x)).getD k 0).snd = _ at H2
  rw [leval_getD _ _ _ hk, getD_map_of_zero (fun t => DualNumber.eps * t) (mul_zero _),
    getD_map_zero (inlHom R R)] at H2
  unfold Tw; rw [H2]; simp
end phases
theorem flatT'_correct {F : Circuit} {p n m : ℕ} (hF : Valid F (p + n))
    (hm : F.outputs.length = m) (hH : RightHom F p n)
    (R : Type) [CommRing R] (d y x : List R) (hd : d.length = p) (hy : y.length = m)
    (hx : x.length = n) :
    dot y (leval F (d ++ x)) = dot (leval (flatT' F p n) (d ++ y)) x := by
  have h0 := tStart_inv (m := m) hF
  have h1 := outPhase_inv h0 m le_rfl
  have hfin := tFinal_inv hF hm
  have e1 := outPhase_Phi (d := d) (y := y) (x := x) h0 hd hx hF m le_rfl
  have e2 := gatePhase_Phi (d := d) (y := y) (x := x) hd hx hF F.gates.length _ h1 le_rfl
  rw [tStart_Phi, zero_add] at e1
  have htf : tFinal F p n = gatePhase p F.gates F.gates.length
      (outPhase p F.outputs m (tStart F p n)) := by unfold tFinal; rw [hm]
  rw [← htf, e1] at e2
  rw [dot_eq_sum _ _ (by rw [leval_length, hy, hm]), hy]
  rw [Finset.sum_congr rfl (fun k hk => by
    rw [← Tw_out hH hd hx k (by rw [hm]; exact Finset.mem_range.mp hk)])]
  rw [← e2]
  have hlen : (leval (flatT' F p n) (d ++ y)).length = n := by
    rw [leval_length]; exact hfin.ax_len
  rw [dot_eq_sum _ _ (by rw [hlen, hx]), hlen]
  unfold Phi
  simp only [Finset.range_zero, Finset.sum_empty, zero_add]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < (flatT' F p n).outputs.length := by
    show j < (tFinal F p n).ax.length
    rw [hfin.ax_len]
    exact Finset.mem_range.mp hj
  rw [leval_getD _ _ _ hj']
  rfl
def cM (s : St) : ℕ := (s.gs.filter RingGate.isMul).length
def cL (s : St) : ℕ := (s.gs.filter (fun g => !RingGate.isMul g)).length
theorem cM_snoc (s : St) (g : RingGate) (s' : St) (h : s'.gs = s.gs ++ [g]) :
    cM s' = cM s + (if RingGate.isMul g then 1 else 0) := by
  unfold cM; rw [h, muls_snoc]
theorem cL_snoc (s : St) (g : RingGate) (s' : St) (h : s'.gs = s.gs ++ [g]) :
    cL s' = cL s + (if RingGate.isMul g then 0 else 1) := by
  unfold cL; rw [h, lins_snoc]
theorem contrib_count (p : ℕ) (w c : Wire) (s : St) :
    cM (contrib p w c s) = cM s ∧ cL (contrib p w c s) ≤ cL s + 1 := by
  cases w with
  | gate j =>
    rw [cM_snoc s _ _ rfl, cL_snoc s _ _ rfl]; simp [RingGate.isMul]
  | input j =>
    by_cases hp : p ≤ j
    · rw [cM_snoc s (.add (s.ax.getD (j - p) z0) c) _ (by simp [contrib, hp]),
        cL_snoc s (.add (s.ax.getD (j - p) z0) c) _ (by simp [contrib, hp])]
      simp [RingGate.isMul]
    · simp [contrib, hp]
  | integer z => simp [contrib]
theorem gstep_count (p i : ℕ) (g : RingGate) (s : St) :
    cM (gstep p i g s) = cM s + (if RingGate.isMul g then 2 else 0) ∧
      cL (gstep p i g s) ≤ cL s + 3 := by
  cases g with
  | add u v =>
    obtain ⟨a1, b1⟩ := contrib_count p u (s.ag.getD i z0) s
    obtain ⟨a2, b2⟩ := contrib_count p v (s.ag.getD i z0) (contrib p u (s.ag.getD i z0) s)
    simp only [gstep, RingGate.isMul, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    constructor <;> omega
  | sub u v =>
    have e0 := cM_snoc s (.sub z0 (s.ag.getD i z0)) (s.emit (.sub z0 (s.ag.getD i z0))) rfl
    have f0 := cL_snoc s (.sub z0 (s.ag.getD i z0)) (s.emit (.sub z0 (s.ag.getD i z0))) rfl
    obtain ⟨a1, b1⟩ := contrib_count p u (s.ag.getD i z0) (s.emit (.sub z0 (s.ag.getD i z0)))
    obtain ⟨a2, b2⟩ := contrib_count p v (.gate s.gs.length)
      (contrib p u (s.ag.getD i z0) (s.emit (.sub z0 (s.ag.getD i z0))))
    simp only [RingGate.isMul, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at e0 f0
    simp only [gstep, RingGate.isMul, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    constructor <;> omega
  | mul u v =>
    have e0 := cM_snoc s _ (s.emit (.mul (s.ag.getD i z0) (prim p v))) rfl
    have f0 := cL_snoc s _ (s.emit (.mul (s.ag.getD i z0) (prim p v))) rfl
    have e0' := cM_snoc (s.emit (.mul (s.ag.getD i z0) (prim p v))) _
      ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u))) rfl
    have f0' := cL_snoc (s.emit (.mul (s.ag.getD i z0) (prim p v))) _
      ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u))) rfl
    obtain ⟨a1, b1⟩ := contrib_count p u (.gate s.gs.length)
      ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u)))
    obtain ⟨a2, b2⟩ := contrib_count p v (.gate (s.gs.length + 1))
      (contrib p u (.gate s.gs.length)
        ((s.emit (.mul (s.ag.getD i z0) (prim p v))).emit (.mul (s.ag.getD i z0) (prim p u))))
    simp only [RingGate.isMul, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, eq_self_iff_true, if_true] at e0 f0 e0' f0'
    simp only [gstep, RingGate.isMul, ↓reduceIte, eq_self_iff_true, if_true]
    constructor <;> omega
theorem gatePhase_count (p : ℕ) (gs : List RingGate) (k : ℕ) (s : St) :
    cM (gatePhase p gs k s) =
        cM s + 2 * ∑ i ∈ Finset.range k, (if RingGate.isMul (gs.getD i dfltGate) then 1 else 0) ∧
      cL (gatePhase p gs k s) ≤ cL s + 3 * k := by
  induction k generalizing s with
  | zero => simp [gatePhase]
  | succ k ih =>
    obtain ⟨a1, b1⟩ := gstep_count p k (gs.getD k dfltGate) s
    obtain ⟨a2, b2⟩ := ih (gstep p k (gs.getD k dfltGate) s)
    simp only [gatePhase]
    rw [Finset.sum_range_succ]
    constructor
    · rw [a2, a1]; split_ifs <;> omega
    · omega
theorem outPhase_count (p : ℕ) (outs : List Wire) (k : ℕ) (s : St) :
    cM (outPhase p outs k s) = cM s ∧ cL (outPhase p outs k s) ≤ cL s + k := by
  induction k with
  | zero => simp [outPhase]
  | succ k ih =>
    obtain ⟨a1, b1⟩ := contrib_count p (outs.getD k z0) (.input (p + k)) (outPhase p outs k s)
    simp only [outPhase]; omega
theorem tStart_count (F : Circuit) (p n : ℕ) :
    cM (tStart F p n) = muls F ∧ cL (tStart F p n) = lins F := by
  have hf : ∀ (q : RingGate → Bool), (∀ g, q (RingGate.subst (sig0 p) 0 g) = q g) →
      ((prep p F).filter q).length = (F.gates.filter q).length := by
    intro q hq
    unfold prep
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro g _; exact hq g
  exact ⟨hf _ (fun g => RingGate.isMul_subst _ _ g),
    hf _ (fun g => by simp [RingGate.isMul_subst])⟩
theorem flatT'_muls (F : Circuit) (p n : ℕ) : muls (flatT' F p n) = 3 * muls F := by
  show cM (tFinal F p n) = _
  unfold tFinal
  rw [(gatePhase_count p F.gates _ _).1, (outPhase_count p F.outputs _ _).1,
    (tStart_count F p n).1, ← count_mul_sum F.gates dfltGate, muls]
  ring
theorem flatT'_cost (F : Circuit) (p n m : ℕ) (hm : F.outputs.length = m) :
    (flatT' F p n).cost ≤ 7 * F.cost + m := by
  rw [cost_eq_muls_add_lins, flatT'_muls]
  have h1 : lins (flatT' F p n) = cL (tFinal F p n) := rfl
  have h2 := (gatePhase_count p F.gates F.gates.length
    (outPhase p F.outputs F.outputs.length (tStart F p n))).2
  have h3 := (outPhase_count p F.outputs F.outputs.length (tStart F p n)).2
  have h4 := (tStart_count F p n).2
  have h5 := cost_eq_muls_add_lins F
  have h6 : F.cost = F.gates.length := rfl
  rw [h1]; unfold tFinal
  omega
def NFs (s : St) : Prop := ∀ g ∈ s.gs, ∀ u v, g = RingGate.sub u v → u = .integer 0
theorem NFs_snoc {s s' : St} {g : RingGate} (h : NFs s) (hs : s'.gs = s.gs ++ [g])
    (hg : ∀ u v, g = RingGate.sub u v → u = .integer 0) : NFs s' := by
  intro g' hg'; rw [hs, List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h1 | h1
  · exact h g' h1
  · subst h1; exact hg
theorem NFs_contrib {s : St} (h : NFs s) (p : ℕ) (w c : Wire) : NFs (contrib p w c s) := by
  cases w with
  | gate j => exact NFs_snoc h rfl (fun u v e => by cases e)
  | input j =>
    by_cases hp : p ≤ j
    · exact NFs_snoc (g := .add (s.ax.getD (j - p) z0) c) h (by simp only [contrib, hp, if_true])
        (fun u v e => by cases e)
    · simpa [contrib, hp] using h
  | integer z => exact h
theorem NFs_gstep {s : St} (h : NFs s) (p i : ℕ) (g : RingGate) : NFs (gstep p i g s) := by
  cases g with
  | add u v => exact NFs_contrib (NFs_contrib h _ _ _) _ _ _
  | sub u v =>
    exact NFs_contrib (NFs_contrib (NFs_snoc h rfl (fun u' v' e => by cases e; rfl)) _ _ _) _ _ _
  | mul u v =>
    exact NFs_contrib (NFs_contrib (NFs_snoc (NFs_snoc h rfl (fun u' v' e => by cases e)) rfl
      (fun u' v' e => by cases e)) _ _ _) _ _ _
theorem flatT'_negForm {F : Circuit} (hneg : NegForm F) (p n : ℕ) : NegForm (flatT' F p n) := by
  have h0 : NFs (tStart F p n) := by
    intro g hg u v e
    simp only [tStart, prep, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    cases g0 with
    | sub u0 v0 =>
      have := hneg _ hg0 u0 v0 rfl
      subst this
      simp only [RingGate.subst, Wire.subst, RingGate.sub.injEq] at e
      exact e.1.symm
    | add u0 v0 => cases e
    | mul u0 v0 => cases e
  have h1 : ∀ k s, NFs s → NFs (outPhase p F.outputs k s) := by
    intro k; induction k with
    | zero => intro s h; exact h
    | succ k ih => intro s h; exact NFs_contrib (ih s h) _ _ _
  have h2 : ∀ k s, NFs s → NFs (gatePhase p F.gates k s) := by
    intro k; induction k with
    | zero => intro s h; exact h
    | succ k ih => intro s h; exact ih _ (NFs_gstep h _ _ _)
  exact h2 _ _ (h1 _ _ h0)
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.FT
open AlmostLinearModComp.Composition FC
def flatT (F : Circuit) (p n : ℕ) : Circuit := flatT' F p n
variable {F : Circuit} {p n m : ℕ}
theorem flatT_valid (hF : Valid F (p + n)) (hm : F.outputs.length = m) :
    Valid (flatT F p n) (p + m) := by
  have h := tFinal_inv hF hm
  exact ⟨fun i => h.gv i.val i.isLt, fun w hw => h.axv w hw⟩
theorem flatT_len (hF : Valid F (p + n)) (hm : F.outputs.length = m) :
    (flatT F p n).outputs.length = n :=
  (tFinal_inv hF hm).ax_len
theorem flatT_correct (hF : Valid F (p + n)) (hm : F.outputs.length = m) (hH : RightHom F p n)
    (R : Type) [CommRing R] (d y x : List R) (hd : d.length = p) (hy : y.length = m)
    (hx : x.length = n) :
    dot y (leval F (d ++ x)) = dot (leval (flatT F p n) (d ++ y)) x :=
  flatT'_correct hF hm hH R d y x hd hy hx
theorem flatT_muls (_hF : Valid F (p + n)) : muls (flatT F p n) = 3 * muls F :=
  flatT'_muls F p n
theorem flatT_cost (_hF : Valid F (p + n)) (hm : F.outputs.length = m) :
    (flatT F p n).cost ≤ 7 * F.cost + m :=
  flatT'_cost F p n m hm
theorem flatT_cost' (hF : Valid F (p + n)) (hm : F.outputs.length = m) :
    (flatT F p n).cost ≤ 7 * F.cost + n + m :=
  le_trans (flatT_cost hF hm) (by omega)
theorem flatT_negForm (hneg : NegForm F) : NegForm (flatT F p n) := flatT'_negForm hneg p n
def ofFlat (F : Circuit) (a b : ℕ) : DivisionFree.Circuit (Fin a) (Fin b) := ofFlat' F a b
theorem ofFlat_rep {a b : ℕ} (hF : Valid F a) (hb : F.outputs.length = b) (hneg : NegForm F) :
    Rep F (ofFlat F a b) (Equiv.refl _) (Equiv.refl _) := ofFlat'_rep hF hb hneg
theorem negForm_subst {σ : ℕ → Wire} {off : ℕ} {g : RingGate}
    (hg : ∀ u v, g = RingGate.sub u v → u = .integer 0) :
    ∀ u v, RingGate.subst σ off g = RingGate.sub u v → u = .integer 0 := by
  intro u v e
  cases g with
  | sub u0 v0 =>
    have := hg u0 v0 rfl; subst this
    simp only [RingGate.subst, Wire.subst, RingGate.sub.injEq] at e
    exact e.1.symm
  | add u0 v0 => cases e
  | mul u0 v0 => cases e
theorem negForm_append_map {gs hs : List RingGate} {σ : ℕ → Wire} {off : ℕ}
    (h1 : ∀ g ∈ gs, ∀ u v, g = RingGate.sub u v → u = .integer 0)
    (h2 : ∀ g ∈ hs, ∀ u v, g = RingGate.sub u v → u = .integer 0) :
    ∀ g ∈ gs ++ hs.map (RingGate.subst σ off), ∀ u v, g = RingGate.sub u v → u = .integer 0 := by
  intro g hg
  rw [List.mem_append, List.mem_map] at hg
  rcases hg with hg | ⟨g0, hg0, rfl⟩
  · exact h1 g hg
  · exact negForm_subst (h2 g0 hg0)
theorem negForm_ccomp {A B : Circuit} (hA : NegForm A) (hB : NegForm B) : NegForm (ccomp A B) :=
  negForm_append_map hA hB
theorem negForm_cpair {A B : Circuit} (hA : NegForm A) (hB : NegForm B) : NegForm (cpair A B) :=
  negForm_append_map hA hB
theorem negForm_cnil : NegForm cnil := fun g hg => by simp [cnil] at hg
theorem negForm_cwire (t : List ℕ) : NegForm (cwire t) := fun g hg => by simp [cwire] at hg
theorem negForm_cconst (z : ℤ) (b : ℕ) : NegForm (cconst z b) := fun g hg => by
  simp [cconst] at hg
theorem negForm_cadd : NegForm cadd := fun g hg u v e => by
  simp [cadd] at hg; subst hg; cases e
theorem negForm_cmul : NegForm cmul := fun g hg u v e => by
  simp [cmul] at hg; subst hg; cases e
theorem negForm_cneg : NegForm cneg := fun g hg u v e => by
  simp [cneg] at hg; subst hg; simp only [RingGate.sub.injEq] at e; exact e.1.symm
theorem negForm_cbundle {l : List Circuit} (hl : ∀ c ∈ l, NegForm c) : NegForm (cbundle l) := by
  have : ∀ (l : List Circuit) (acc : Circuit), NegForm acc → (∀ c ∈ l, NegForm c) →
      NegForm (l.foldl cpair acc) := by
    intro l; induction l with
    | nil => intro acc h _; exact h
    | cons c l ih =>
      intro acc h hl
      exact ih _ (negForm_cpair h (hl c List.mem_cons_self))
        (fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'))
  exact this l cnil negForm_cnil hl
end AlmostLinearModComp.Composition.FT
end
section
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
inductive Instr where
  | wire (table : List ℕ)
  | const (z : ℤ) (b : ℕ)
  | add
  | neg
  | mul
  | comp
  | pair
  | bundle (k : ℕ)
  | flat (F : Circuit)
  deriving DecidableEq, Repr
def step : List Circuit → Instr → List Circuit
  | s, .wire t => cwire t :: s
  | s, .const z b => cconst z b :: s
  | s, .add => cadd :: s
  | s, .neg => cneg :: s
  | s, .mul => cmul :: s
  | B :: A :: s, .comp => ccomp A B :: s
  | B :: A :: s, .pair => cpair A B :: s
  | s, .bundle k => cbundle (s.take k).reverse :: s.drop k
  | s, .flat F => F :: s
  | s, _ => s
def run (p : List Instr) (s : List Circuit) : List Circuit := p.foldl step s
def flatten (p : List Instr) : Circuit := (run p []).headD cnil
inductive PRep : List Instr → {I O : Type} → {a b : ℕ} → DivisionFree.Circuit I O →
    (I ≃ Fin a) → (O ≃ Fin b) → Prop where
  | wire {I O : Type} {a b : ℕ} (select : O → I) (eI : I ≃ Fin a) (eO : O ≃ Fin b) (t : List ℕ)
      (ht : t = List.ofFn fun k => (eI (select (eO.symm k))).val) :
      PRep [.wire t] (.wire select) eI eO
  | zero {I O : Type} {a b : ℕ} (eI : I ≃ Fin a) (eO : O ≃ Fin b) :
      PRep [.const 0 b] (.zero : DivisionFree.Circuit I O) eI eO
  | integer {I O : Type} {a b : ℕ} (z : ℤ) (eI : I ≃ Fin a) (eO : O ≃ Fin b) :
      PRep [.const z b] (.integer z : DivisionFree.Circuit I O) eI eO
  | add : PRep [.add] DivisionFree.Circuit.add eBool eUnit
  | neg : PRep [.neg] DivisionFree.Circuit.neg eUnit eUnit
  | mul : PRep [.mul] DivisionFree.Circuit.mul eBool eUnit
  | comp {I J O : Type} [Fintype J] {a c b : ℕ} {p q : List Instr}
      {f : DivisionFree.Circuit I J} {g : DivisionFree.Circuit J O}
      {eI : I ≃ Fin a} {eJ : J ≃ Fin c} {eO : O ≃ Fin b} :
      PRep p f eI eJ → PRep q g eJ eO → PRep (p ++ q ++ [.comp]) (.comp f g) eI eO
  | pair {I O P : Type} {a b c : ℕ} {p q : List Instr}
      {l : DivisionFree.Circuit I O} {r : DivisionFree.Circuit I P}
      {eI : I ≃ Fin a} {eO : O ≃ Fin b} {eP : P ≃ Fin c} :
      PRep p l eI eO → PRep q r eI eP → PRep (p ++ q ++ [.pair]) (.pair l r) eI (eSum eO eP)
  | bundle {I J O : Type} [Fintype J] {a k b : ℕ} {br : J → DivisionFree.Circuit I O}
      {eI : I ≃ Fin a} (eJ : J ≃ Fin k) {eO : O ≃ Fin b} (ps : Fin k → List Instr) :
      (∀ j, PRep (ps (eJ j)) (br j) eI eO) →
      PRep ((List.ofFn ps).flatten ++ [.bundle k]) (.bundle br) eI (eProd eJ eO)
  | flat {I O : Type} {a b : ℕ} {F : Circuit} {C : DivisionFree.Circuit I O}
      {eI : I ≃ Fin a} {eO : O ≃ Fin b} :
      Rep F C eI eO → PRep [.flat F] C eI eO
theorem run_append (p q : List Instr) (s : List Circuit) : run (p ++ q) s = run q (run p s) := by
  simp [run, List.foldl_append]
def top (p : List Instr) : Circuit := (run p []).headD cnil
theorem run_flatten (l : List (List Instr)) (hf : ∀ p ∈ l, ∀ s, run p s = top p :: s)
    (s : List Circuit) : run l.flatten s = (l.map top).reverse ++ s := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatten_cons, run_append, hf p List.mem_cons_self,
      ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))]
    simp
namespace PRep
variable {I O : Type} {a b : ℕ}
theorem run_eq {p : List Instr} {C : DivisionFree.Circuit I O} {eI : I ≃ Fin a} {eO : O ≃ Fin b}
    (h : PRep p C eI eO) : ∃ F, Rep F C eI eO ∧ ∀ s, run p s = F :: s := by
  induction h with
  | wire select eI eO t ht => exact ⟨_, Rep.wire select eI eO t ht, fun s => rfl⟩
  | zero eI eO => exact ⟨_, Rep.zero eI eO, fun s => rfl⟩
  | integer z eI eO => exact ⟨_, Rep.integer z eI eO, fun s => rfl⟩
  | add => exact ⟨_, Rep.add, fun s => rfl⟩
  | neg => exact ⟨_, Rep.neg, fun s => rfl⟩
  | mul => exact ⟨_, Rep.mul, fun s => rfl⟩
  | flat h => exact ⟨_, h, fun s => rfl⟩
  | comp _ _ ih1 ih2 =>
    obtain ⟨F1, r1, h1⟩ := ih1
    obtain ⟨F2, r2, h2⟩ := ih2
    refine ⟨_, Rep.comp r1 r2, fun s => ?_⟩
    rw [run_append, run_append, h1, h2]; rfl
  | pair _ _ ih1 ih2 =>
    obtain ⟨F1, r1, h1⟩ := ih1
    obtain ⟨F2, r2, h2⟩ := ih2
    refine ⟨_, Rep.pair r1 r2, fun s => ?_⟩
    rw [run_append, run_append, h1, h2]; rfl
  | @bundle I J O _ a k b br eI eJ eO ps _ ih =>
    have htop : ∀ j, Rep (top (ps (eJ j))) (br j) eI eO ∧ ∀ s, run (ps (eJ j)) s = top (ps (eJ j)) :: s := by
      intro j
      obtain ⟨F, r, hr⟩ := ih j
      have : top (ps (eJ j)) = F := by simp [top, hr]
      rw [this]; exact ⟨r, hr⟩
    refine ⟨cbundle (List.ofFn fun j => top (ps j)), Rep.bundle (fun j => (htop j).1), fun s => ?_⟩
    rw [run_append, run_flatten]
    · simp only [run, List.foldl_cons, List.foldl_nil, step, List.map_ofFn]
      have hl : (List.ofFn (top ∘ ps)).reverse.length = k := by simp
      rw [List.take_left' hl, List.drop_left' hl, List.reverse_reverse]
      rfl
    · intro p hp
      simp only [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      have := (htop (eJ.symm j)).2
      simpa using this
theorem flatten_rep {p : List Instr} {C : DivisionFree.Circuit I O} {eI : I ≃ Fin a}
    {eO : O ≃ Fin b} (h : PRep p C eI eO) : Rep (flatten p) C eI eO := by
  obtain ⟨F, r, hr⟩ := h.run_eq
  have : flatten p = F := by simp [flatten, hr]
  rw [this]; exact r
theorem congr {p : List Instr} {C : DivisionFree.Circuit I O} {eI eI' : I ≃ Fin a}
    {eO eO' : O ≃ Fin b} (h : PRep p C eI eO) (hI : ∀ i, eI i = eI' i) (hO : ∀ o, eO o = eO' o) :
    PRep p C eI' eO' := by
  have e1 : eI = eI' := Equiv.ext hI
  have e2 : eO = eO' := Equiv.ext hO
  subst e1 e2
  exact h
end PRep
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC
class HasEnum (α : Type) where
  card : ℕ
  e : α ≃ Fin card
export HasEnum (card)
abbrev en (α : Type) [HasEnum α] : α ≃ Fin (HasEnum.card α) := HasEnum.e
instance instFin (n : ℕ) : HasEnum (Fin n) := ⟨n, Equiv.refl _⟩
instance instSum (α β : Type) [HasEnum α] [HasEnum β] : HasEnum (α ⊕ β) :=
  ⟨_, eSum (en α) (en β)⟩
instance instProd (α β : Type) [HasEnum α] [HasEnum β] : HasEnum (α × β) :=
  ⟨_, eProd (en α) (en β)⟩
instance instBool : HasEnum Bool := ⟨2, eBool⟩
instance instPUnit : HasEnum PUnit := ⟨1, eUnit⟩
instance instEmpty : HasEnum Empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩
@[simp] theorem card_fin (n : ℕ) : HasEnum.card (Fin n) = n := rfl
@[simp] theorem card_sum (α β : Type) [HasEnum α] [HasEnum β] :
    HasEnum.card (α ⊕ β) = HasEnum.card α + HasEnum.card β := rfl
@[simp] theorem card_prod (α β : Type) [HasEnum α] [HasEnum β] :
    HasEnum.card (α × β) = HasEnum.card α * HasEnum.card β := rfl
@[simp] theorem card_bool : HasEnum.card Bool = 2 := rfl
@[simp] theorem card_punit : HasEnum.card PUnit = 1 := rfl
@[simp] theorem en_fin (n : ℕ) (i : Fin n) : en (Fin n) i = i := rfl
@[simp] theorem en_inl (α β : Type) [HasEnum α] [HasEnum β] (a : α) :
    (en (α ⊕ β) (.inl a)).val = (en α a).val := rfl
@[simp] theorem en_inr (α β : Type) [HasEnum α] [HasEnum β] (b : β) :
    (en (α ⊕ β) (.inr b)).val = HasEnum.card α + (en β b).val := rfl
@[simp] theorem en_pair (α β : Type) [HasEnum α] [HasEnum β] (a : α) (b : β) :
    (en (α × β) (a, b)).val = (en α a).val * HasEnum.card β + (en β b).val := by
  show (finProdFinEquiv ((en α) a, (en β) b)).val = _
  simp [finProdFinEquiv]; ring
@[simp] theorem en_bool (b : Bool) : (en Bool b).val = if b then 1 else 0 := by
  cases b <;> rfl
@[simp] theorem en_punit (u : PUnit) : (en PUnit u).val = 0 := rfl
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinearModComp.Composition.PF
instance instZMod (m : ℕ) [NeZero m] : HasEnum (ZMod m) := ⟨m, (ZMod.finEquiv m).symm.toEquiv⟩
@[simp] theorem card_zmod (m : ℕ) [NeZero m] : HasEnum.card (ZMod m) = m := rfl
@[simp] theorem en_zmod (m : ℕ) [NeZero m] (z : ZMod m) : (en (ZMod m) z).val = z.val := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne m))).symm⟩
  rfl
@[simp] theorem en_zmod_symm (m : ℕ) [NeZero m] (k : Fin (HasEnum.card (ZMod m))) :
    (en (ZMod m)).symm k = (k.val : ZMod m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne m))).symm⟩
  show (k : ZMod (j+1)) = _
  exact (Fin.cast_val_eq_self k).symm
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC
structure SemEq {I O : Type} (C C' : DivisionFree.Circuit I O) : Prop where
  eval : ∀ (R : Type) [CommRing R] (x : I → R), C.eval x = C'.eval x
  muls : C.multiplications = C'.multiplications
  lins : C.additions + C.negations = C'.additions + C'.negations
theorem rep_ofSemEq {I O : Type} {a b : ℕ} {F : Circuit} {C C' : DivisionFree.Circuit I O}
    {eI : I ≃ Fin a} {eO : O ≃ Fin b} (h : Rep F C eI eO) (hs : SemEq C C') : Rep F C' eI eO :=
  ⟨h.valid, h.len, h.muls.trans hs.muls, h.lins.trans hs.lins,
    fun R _ x => by rw [h.eval R x, hs.eval R x]⟩
theorem prep_ofSemEq {I O : Type} {a b : ℕ} {p : List Instr} {C C' : DivisionFree.Circuit I O}
    {eI : I ≃ Fin a} {eO : O ≃ Fin b} (h : PRep p C eI eO) (hs : SemEq C C') :
    PRep [.flat (flatten p)] C' eI eO :=
  PRep.flat (rep_ofSemEq h.flatten_rep hs)
theorem SemEq.of_cost {I O : Type} {C C' : DivisionFree.Circuit I O}
    (he : ∀ (R : Type) [CommRing R] (x : I → R), C.eval x = C'.eval x)
    (hc : C.cost = C'.cost) (hm : C.multiplications = C'.multiplications) : SemEq C C' :=
  ⟨he, hm, by unfold DivisionFree.Circuit.cost at hc; omega⟩
theorem SemEq.refl {I O : Type} (C : DivisionFree.Circuit I O) : SemEq C C :=
  ⟨fun _ _ _ => rfl, rfl, rfl⟩
theorem SemEq.bundle {I J O : Type} [Fintype J] {br br' : J → DivisionFree.Circuit I O}
    (h : ∀ j, SemEq (br j) (br' j)) : SemEq (.bundle br) (.bundle br') := by
  refine ⟨fun R _ x => ?_, ?_, ?_⟩
  · funext p; simp [DivisionFree.Circuit.eval_bundle, (h p.1).eval R x]
  · simp only [DivisionFree.Circuit.bundle_multiplications, (h _).muls]
  · simp only [DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (h j).lins
theorem SemEq.comp {I J O : Type} [Fintype J] {f f' : DivisionFree.Circuit I J}
    {g g' : DivisionFree.Circuit J O} (hf : SemEq f f') (hg : SemEq g g') :
    SemEq (.comp f g) (.comp f' g') := by
  refine ⟨fun R _ x => ?_, ?_, ?_⟩
  · funext o; simp [DivisionFree.Circuit.eval_comp, hf.eval R x, hg.eval R]
  · simp [hf.muls, hg.muls]
  · have h1 := hf.lins; have h2 := hg.lins
    simp only [DivisionFree.Circuit.additions, DivisionFree.Circuit.negations] at *
    omega
theorem prep_wire {I O : Type} [HasEnum I] [HasEnum O] (select : O → I) (f : ℕ → ℕ)
    (hf : ∀ o, f (en O o).val = (en I (select o)).val) :
    PRep [.wire ((List.range (HasEnum.card O)).map f)] (.wire select) (en I) (en O) := by
  refine PRep.wire select _ _ _ ?_
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have := hf ((en O).symm ⟨k, by simpa using h1⟩)
  simpa using this
theorem ofFn_val_eq_map_range {α : Type} (k : ℕ) (f : ℕ → α) :
    List.ofFn (fun j : Fin k => f j.val) = (List.range k).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
theorem prep_bundle {I J O : Type} [HasEnum I] [HasEnum J] [HasEnum O] [Fintype J]
    {br : J → DivisionFree.Circuit I O} (f : ℕ → List Instr)
    (hf : ∀ j, PRep (f (en J j).val) (br j) (en I) (en O)) :
    PRep (((List.range (HasEnum.card J)).map f).flatten ++ [.bundle (HasEnum.card J)])
      (.bundle br) (en I) (en (J × O)) := by
  have h := PRep.bundle (en J) (fun j : Fin _ => f j.val) (fun j => hf j)
  rw [ofFn_val_eq_map_range] at h
  exact h
theorem prep_comp {I J O : Type} [HasEnum I] [HasEnum J] [HasEnum O] [Fintype J]
    {p q : List Instr} {f : DivisionFree.Circuit I J} {g : DivisionFree.Circuit J O}
    (hf : PRep p f (en I) (en J)) (hg : PRep q g (en J) (en O)) :
    PRep (p ++ q ++ [.comp]) (.comp f g) (en I) (en O) := PRep.comp hf hg
theorem prep_zero {I O : Type} [HasEnum I] [HasEnum O] :
    PRep [.const 0 (HasEnum.card O)] (.zero : DivisionFree.Circuit I O) (en I) (en O) :=
  PRep.zero _ _
def fSum (p q : List Instr) : List Instr :=
  p ++ q ++ [.pair] ++ ([.wire [0, 1]] ++ [.add] ++ [.comp]) ++ [.comp]
theorem fSum_rep {I : Type} [HasEnum I] {p q : List Instr} {l r : DivisionFree.Circuit I PUnit}
    (hl : PRep p l (en I) (en PUnit)) (hr : PRep q r (en I) (en PUnit)) :
    PRep (fSum p q) (DivisionFree.Circuit.sum l r) (en I) (en PUnit) := by
  unfold fSum DivisionFree.Circuit.sum
  refine PRep.comp (PRep.pair hl hr) (PRep.comp (PRep.wire _ _ _ _ ?_) PRep.add)
  decide
def fNeg (p : List Instr) : List Instr := p ++ [.neg] ++ [.comp]
theorem fNeg_rep {I : Type} [HasEnum I] {p : List Instr} {c : DivisionFree.Circuit I PUnit}
    (h : PRep p c (en I) (en PUnit)) :
    PRep (fNeg p) (DivisionFree.Circuit.negative c) (en I) (en PUnit) :=
  PRep.comp h PRep.neg
def fSumList : List (List Instr) → List Instr
  | [] => [.const 0 1]
  | p :: ps => fSum p (fSumList ps)
theorem fSumList_rep {I α : Type} [HasEnum I] (l : List α) (f : α → List Instr)
    (g : α → DivisionFree.Circuit I PUnit) (h : ∀ a ∈ l, PRep (f a) (g a) (en I) (en PUnit)) :
    PRep (fSumList (l.map f)) (DivisionFree.Circuit.sumList (l.map g)) (en I) (en PUnit) := by
  induction l with
  | nil => exact PRep.zero _ _
  | cons a l ih =>
    exact fSum_rep (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem sumList_multiplications {I : Type} (ps : List (DivisionFree.Circuit I PUnit)) :
    (DivisionFree.Circuit.sumList ps).multiplications = (ps.map (·.multiplications)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [DivisionFree.Circuit.sumList, DivisionFree.Circuit.sum, ih]
theorem sumList_perm {I α : Type} {l l' : List α} (hp : l.Perm l')
    (g : α → DivisionFree.Circuit I PUnit) :
    SemEq (DivisionFree.Circuit.sumList (l.map g)) (DivisionFree.Circuit.sumList (l'.map g)) := by
  refine SemEq.of_cost (fun R _ x => ?_) ?_ ?_
  · funext u
    rw [DivisionFree.Circuit.sumList_eval, DivisionFree.Circuit.sumList_eval]
    exact ((hp.map g).map _).sum_eq
  · rw [DivisionFree.Circuit.sumList_cost, DivisionFree.Circuit.sumList_cost,
      ((hp.map g).map _).sum_eq, (hp.map g).length_eq]
  · rw [sumList_multiplications, sumList_multiplications, ((hp.map g).map _).sum_eq]
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.Fourier
open private arraySum arraySumList arraySumList_eval arraySumList_cost arraySumList_multiplications
  cyclicStage cyclicLayer from Definitions.hex_8a.hex_88.Def_ALMC_001
open private cyclicProductTerm from Definitions.hex_8a.hex_88.Def_ALMC_001
open private scatterFiber from Definitions.hex_8a.hex_88.Def_ALMC_001
attribute [-simp] card_fin card_sum card_prod card_bool card_punit card_zmod

theorem castCyclotomicCircuit_rep {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) {p : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod m) (ZMod m)}
    (hP : PRep p P (en (Bool × ZMod m)) (en (ZMod m))) :
    PRep p (castCyclotomicCircuit h P) (en (Bool × ZMod n)) (en (ZMod n)) := by
  subst h; exact hP
def mCyclicAdd (M : ℕ) : List Instr :=
  ((List.range M).map fun j =>
      [Instr.wire ((List.range 2).map fun b => b * M + j)] ++ [Instr.add] ++ [Instr.comp]).flatten
    ++ [Instr.bundle M] ++ [Instr.wire ((List.range M).map fun k => k * 1 + 0)] ++ [Instr.comp]
theorem mCyclicAdd_rep (M : ℕ) [NeZero M] :
    PRep (mCyclicAdd M) (cyclicAdd M) (en (Bool × ZMod M)) (en (ZMod M)) := by
  have hb : ∀ j : ZMod M, PRep ([Instr.wire ((List.range 2).map fun b => b * M + j.val)] ++
      [Instr.add] ++ [Instr.comp]) (.comp (.wire (fun b : Bool => (b, j))) .add)
      (en (Bool × ZMod M)) (en PUnit) := by
    intro j
    refine prep_comp (J := Bool) ?_ PRep.add
    refine prep_wire (O := Bool) _ (fun b => b * M + j.val) ?_
    intro b; cases b <;> (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega)))
  have h := prep_comp (J := ZMod M × PUnit)
    (prep_bundle (I := Bool × ZMod M) (J := ZMod M) (O := PUnit)
      (fun j => [Instr.wire ((List.range 2).map fun b => b * M + j)] ++ [Instr.add] ++ [Instr.comp])
      (fun j => by rw [en_zmod]; exact hb j))
    (prep_wire (I := ZMod M × PUnit) (O := ZMod M) (fun j : ZMod M => (j, PUnit.unit))
      (fun k => k * 1 + 0) (fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega)))))
  exact h
theorem idx_div {a b c : ℕ} (hb : b < c) : (a * c + b) / c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
theorem idx_mod {a b c : ℕ} (hb : b < c) : (a * c + b) % c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
theorem en_pair_div {α β : Type} [HasEnum α] [HasEnum β] (a : α) (b : β) {c : ℕ}
    (hc : HasEnum.card β = c) : (en (α × β) (a, b)).val / c = (en α a).val := by
  rw [en_pair]; subst hc; exact idx_div (en β b).isLt
theorem en_pair_mod {α β : Type} [HasEnum α] [HasEnum β] (a : α) (b : β) {c : ℕ}
    (hc : HasEnum.card β = c) : (en (α × β) (a, b)).val % c = (en β b).val := by
  rw [en_pair]; subst hc; exact idx_mod (en β b).isLt
def mArraySum (M : ℕ) (a b : List Instr) : List Instr :=
  a ++ b ++ [Instr.pair] ++ ([Instr.wire ((List.range (2 * M)).map fun k => k)] ++ mCyclicAdd M ++
    [Instr.comp]) ++ [Instr.comp]
theorem mArraySum_rep {I : Type} [HasEnum I] (M : ℕ) [NeZero M] {pa pb : List Instr}
    {a b : DivisionFree.Circuit I (ZMod M)} (ha : PRep pa a (en I) (en (ZMod M)))
    (hb : PRep pb b (en I) (en (ZMod M))) :
    PRep (mArraySum M pa pb) (arraySum M a b) (en I) (en (ZMod M)) := by
  unfold arraySum
  refine prep_comp (J := ZMod M ⊕ ZMod M) (PRep.pair ha hb)
    (prep_comp (J := Bool × ZMod M) ?_ (mCyclicAdd_rep M))
  refine prep_wire (O := Bool × ZMod M) _ (fun k => k) ?_
  rintro ⟨b, j⟩; cases b <;> (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega)))
def mArraySumList (M : ℕ) : List (List Instr) → List Instr
  | [] => [Instr.const 0 M]
  | p :: ps => mArraySum M p (mArraySumList M ps)
theorem mArraySumList_rep {I α : Type} [HasEnum I] (M : ℕ) [NeZero M] (l : List α)
    (f : α → List Instr) (g : α → DivisionFree.Circuit I (ZMod M))
    (h : ∀ a ∈ l, PRep (f a) (g a) (en I) (en (ZMod M))) :
    PRep (mArraySumList M (l.map f)) (arraySumList M (l.map g)) (en I) (en (ZMod M)) := by
  induction l with
  | nil => exact PRep.zero _ _
  | cons a l ih =>
    exact mArraySum_rep M (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
theorem arraySumList_perm {I α : Type} (M : ℕ) [NeZero M] {l l' : List α} (hp : l.Perm l')
    (g : α → DivisionFree.Circuit I (ZMod M)) :
    SemEq (arraySumList M (l.map g)) (arraySumList M (l'.map g)) := by
  refine SemEq.of_cost (fun R _ x => ?_) ?_ ?_
  · funext j
    rw [arraySumList_eval, arraySumList_eval]
    exact ((hp.map g).map _).sum_eq
  · rw [arraySumList_cost, arraySumList_cost, ((hp.map g).map _).sum_eq, (hp.map g).length_eq]
  · rw [arraySumList_multiplications, arraySumList_multiplications, ((hp.map g).map _).sum_eq]
theorem finRange_map_val {α : Type} (k : ℕ) (f : ℕ → α) :
    (List.finRange k).map (fun i => f i.val) = (List.range k).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp
def cyclicStageX (M : ℕ) [NeZero M] (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    DivisionFree.Circuit (Fin s × (Fin n × ZMod M)) (Fin (n * s) × ZMod M) :=
  .bundle fun k : Fin (n * s) => arraySumList M
    ((List.finRange s).map fun i : Fin s =>
      .wire fun j : ZMod M => (i, (⟨k.val % n, Nat.mod_lt _ hn⟩, j - (i.val * k.val) • e)))
theorem cyclicStageX_semEq (M : ℕ) [NeZero M] (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    SemEq (cyclicStageX M s n hn e) (cyclicStage M s n hn e) := by
  unfold cyclicStageX cyclicStage
  refine SemEq.bundle fun k => arraySumList_perm M ?_ _
  exact (List.perm_ext_iff_of_nodup (List.nodup_finRange s) (Finset.nodup_toList _)).2
    (fun i => by simp)
def mCyclicStageX (M s n : ℕ) (e : ZMod M) : List Instr :=
  ((List.range (n * s)).map fun k => mArraySumList M ((List.range s).map fun i =>
      [Instr.wire ((List.range M).map fun jj : ℕ =>
        i * (n * M) + ((k % n) * M + ((jj : ZMod M) - (i * k) • e).val))])).flatten
    ++ [Instr.bundle (n * s)]
theorem mCyclicStageX_rep (M : ℕ) [NeZero M] (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    PRep (mCyclicStageX M s n e) (cyclicStageX M s n hn e)
      (en (Fin s × (Fin n × ZMod M))) (en (Fin (n * s) × ZMod M)) := by
  unfold mCyclicStageX cyclicStageX
  refine prep_bundle (J := Fin (n * s)) _ fun k => ?_
  simp only [en_fin]
  rw [← finRange_map_val s]
  refine mArraySumList_rep M _ _ _ fun i _ => ?_
  refine prep_wire (I := Fin s × (Fin n × ZMod M)) (O := ZMod M) _ _ fun o => ?_
  rw [en_zmod, ZMod.natCast_zmod_val, en_pair, en_pair, en_fin, en_fin, en_zmod]
  simp [card_prod, card_fin, card_zmod]
def mCyclicStage (M s n : ℕ) (e : ZMod M) : List Instr := [Instr.flat (flatten (mCyclicStageX M s n e))]
theorem mCyclicStage_rep (M : ℕ) [NeZero M] (s n : ℕ) (hn : 0 < n) (e : ZMod M) :
    PRep (mCyclicStage M s n e) (cyclicStage M s n hn e)
      (en (Fin s × (Fin n × ZMod M))) (en (Fin (n * s) × ZMod M)) :=
  prep_ofSemEq (mCyclicStageX_rep M s n hn e) (cyclicStageX_semEq M s n hn e)
def mCyclicLayer (M s n : ℕ) (e : ZMod M) (P : List Instr) : List Instr :=
  ((List.range s).map fun i =>
      [Instr.wire ((List.range (n * M)).map fun q => (i + s * (q / M)) * M + q % M)] ++ P ++
        [Instr.comp]).flatten ++ [Instr.bundle s] ++ mCyclicStage M s n e ++ [Instr.comp]
theorem mCyclicLayer_rep (M : ℕ) [NeZero M] (s n : ℕ) (hn : 0 < n) (e : ZMod M) {pP : List Instr}
    {P : DivisionFree.Circuit (Fin n × ZMod M) (Fin n × ZMod M)}
    (hP : PRep pP P (en (Fin n × ZMod M)) (en (Fin n × ZMod M))) :
    PRep (mCyclicLayer M s n e pP) (cyclicLayer M s n hn e P)
      (en (Fin (n * s) × ZMod M)) (en (Fin (n * s) × ZMod M)) := by
  unfold mCyclicLayer cyclicLayer
  refine prep_comp (J := Fin s × (Fin n × ZMod M))
    (prep_bundle (J := Fin s) _ fun i => ?_) (mCyclicStage_rep M s n hn e)
  simp only [en_fin]
  refine prep_comp (J := Fin n × ZMod M)
    (prep_wire (I := Fin (n * s) × ZMod M) (O := Fin n × ZMod M) _ _ fun o => ?_) hP
  obtain ⟨a, j⟩ := o
  rw [en_pair_div _ _ (card_zmod M), en_pair_mod _ _ (card_zmod M), en_pair, en_fin, en_zmod,
    en_fin, card_zmod]
  simp [finProdFinEquiv]
def mCyclicRadix (M s : ℕ) : ℕ → ZMod M → List Instr
  | 0, _ => [Instr.wire ((List.range (s ^ 0 * M)).map fun k => k)]
  | r + 1, e => mCyclicLayer M s (s ^ r) e (mCyclicRadix M s r (s • e))
theorem mCyclicRadix_rep (M : ℕ) [NeZero M] (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    PRep (mCyclicRadix M s r e) (cyclicRadix M s hs r e)
      (en (Fin (s ^ r) × ZMod M)) (en (Fin (s ^ r) × ZMod M)) := by
  induction r generalizing e with
  | zero =>
    exact prep_wire (O := Fin (s ^ 0) × ZMod M) id (fun k => k) fun o => rfl
  | succ r ih =>
    exact mCyclicLayer_rep M s (s ^ r) (pow_pos hs r) e (ih (s • e))
theorem prep_wire1 {I : Type} [HasEnum I] (x : I) (v : ℕ) (hv : v = (en I x).val) :
    PRep [Instr.wire [v]] (.wire fun _ : PUnit => x) (en I) (en PUnit) := by
  subst hv; exact prep_wire (I := I) (O := PUnit) _ (fun _ => (en I x).val) (fun _ => rfl)
theorem sumList_perm' {I α β : Type} {l : List α} {l' : List β} (φ : α → β)
    (hp : (l.map φ).Perm l') (w : β → DivisionFree.Circuit I PUnit) :
    SemEq (DivisionFree.Circuit.sumList (l.map fun a => w (φ a)))
      (DivisionFree.Circuit.sumList (l'.map w)) := by
  have := sumList_perm hp w
  rwa [List.map_map] at this
def mForwardPair (M s r : ℕ) (e : ZMod M) : List Instr :=
  ((List.range 2).map fun b =>
      [Instr.wire ((List.range (s ^ r * M)).map fun k => b * (s ^ r * M) + k)] ++
        mCyclicRadix M s r e ++ [Instr.comp]).flatten ++ [Instr.bundle 2]
theorem mForwardPair_rep (M : ℕ) [NeZero M] (s : ℕ) (hs : 0 < s) (r : ℕ) (e : ZMod M) :
    PRep (mForwardPair M s r e) (forwardPair M s hs r e)
      (en (Bool × (Fin (s ^ r) × ZMod M))) (en (Bool × (Fin (s ^ r) × ZMod M))) := by
  unfold mForwardPair forwardPair
  refine prep_bundle (J := Bool) _ fun b => ?_
  refine prep_comp (J := Fin (s ^ r) × ZMod M) ?_ (mCyclicRadix_rep M s hs r e)
  refine prep_wire (I := Bool × (Fin (s ^ r) × ZMod M)) (O := Fin (s ^ r) × ZMod M) _ _
    fun o => ?_
  rw [en_pair (α := Bool)]
  rfl
def mPointwise (M n : ℕ) (P : List Instr) : List Instr :=
  ((List.range n).map fun k =>
      [Instr.wire ((List.range (2 * M)).map fun q => q / M * (n * M) + (k * M + q % M))] ++ P ++
        [Instr.comp]).flatten ++ [Instr.bundle n]
theorem mPointwise_rep (M : ℕ) [NeZero M] (n : ℕ) {pP : List Instr}
    {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mPointwise M n pP) (pointwise M n P)
      (en (Bool × (Fin n × ZMod M))) (en (Fin n × ZMod M)) := by
  unfold mPointwise pointwise
  refine prep_bundle (J := Fin n) _ fun k => ?_
  refine prep_comp (J := Bool × ZMod M) ?_ hP
  refine prep_wire (I := Bool × (Fin n × ZMod M)) (O := Bool × ZMod M) _ _ fun o => ?_
  obtain ⟨b, j⟩ := o
  rw [en_pair_div _ _ (card_zmod M), en_pair_mod _ _ (card_zmod M), en_pair, en_pair]
  simp only [card_prod, card_fin, card_zmod]
def mCyclicProduct (M s r : ℕ) (e : ZMod M) (P : List Instr) : List Instr :=
  mForwardPair M s r e ++ (mPointwise M (s ^ r) P ++ (mCyclicRadix M s r e ++
    [Instr.wire ((List.range (s ^ r * M)).map fun q =>
      (-((q / M : ℕ) : ZMod (s ^ r))).val * M + q % M)] ++ [Instr.comp]) ++ [Instr.comp]) ++
    [Instr.comp]
theorem mCyclicProduct_rep (M : ℕ) [NeZero M] (s : ℕ) (hs : 0 < s) (r : ℕ) [NeZero (s ^ r)]
    (e : ZMod M) {pP : List Instr} {P : DivisionFree.Circuit (Bool × ZMod M) (ZMod M)}
    (hP : PRep pP P (en (Bool × ZMod M)) (en (ZMod M))) :
    PRep (mCyclicProduct M s r e pP) (cyclicProduct M s hs r e P)
      (en (Bool × (Fin (s ^ r) × ZMod M))) (en (Fin (s ^ r) × ZMod M)) := by
  unfold mCyclicProduct cyclicProduct
  refine prep_comp (J := Bool × (Fin (s ^ r) × ZMod M)) (mForwardPair_rep M s hs r e)
    (prep_comp (J := Fin (s ^ r) × ZMod M) (mPointwise_rep M (s ^ r) hP)
      (prep_comp (J := Fin (s ^ r) × ZMod M) (mCyclicRadix_rep M s hs r e) ?_))
  refine prep_wire (I := Fin (s ^ r) × ZMod M) (O := Fin (s ^ r) × ZMod M) _ _ fun o => ?_
  obtain ⟨k, j⟩ := o
  rw [en_pair_div _ _ (card_zmod M), en_pair_mod _ _ (card_zmod M), en_pair, en_fin, en_fin,
    en_zmod, card_zmod]
  simp [negIndex, cyclicIndexEquiv]
def schoolX (M : ℕ) [NeZero M] : DivisionFree.Circuit (Bool × ZMod M) (ZMod M) :=
  .comp (.bundle fun k => DivisionFree.Circuit.sumList
    ((List.finRange M).map fun i => cyclicProductTerm M k ((i.val : ℕ) : ZMod M)))
    (.wire fun k => (k, PUnit.unit))
theorem schoolX_semEq (M : ℕ) [NeZero M] : SemEq (schoolX M) (cyclicSchoolbook M) := by
  unfold schoolX cyclicSchoolbook
  refine SemEq.comp (SemEq.bundle fun k => sumList_perm' _ ?_ _) (SemEq.refl _)
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 (fun z => ?_)
  · refine (List.nodup_finRange M).map ?_
    intro a b h
    apply Fin.ext
    have := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using this
  · simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_univ,
      iff_true]
    exact ⟨⟨z.val, ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩
def mSchoolX (M : ℕ) : List Instr :=
  ((List.range M).map fun k => fSumList ((List.range M).map fun i =>
      [Instr.wire ((List.range 2).map fun b =>
        b * M + (if b = 0 then ((i : ℕ) : ZMod M).val
          else (((k : ℕ) : ZMod M) - ((i : ℕ) : ZMod M)).val))] ++
        [Instr.mul] ++ [Instr.comp])).flatten ++ [Instr.bundle M] ++
    [Instr.wire ((List.range M).map fun k => k * 1 + 0)] ++ [Instr.comp]
theorem mSchoolX_rep (M : ℕ) [NeZero M] :
    PRep (mSchoolX M) (schoolX M) (en (Bool × ZMod M)) (en (ZMod M)) := by
  unfold mSchoolX schoolX
  refine prep_comp (J := ZMod M × PUnit) (prep_bundle (J := ZMod M) _ fun k => ?_)
    (prep_wire (I := ZMod M × PUnit) (O := ZMod M) _ _ fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega))))
  rw [en_zmod, ZMod.natCast_zmod_val, ← finRange_map_val M]
  refine fSumList_rep _ _ _ fun i _ => ?_
  refine prep_comp (J := Bool) ?_ PRep.mul
  refine prep_wire (I := Bool × ZMod M) (O := Bool) _ _ fun b => ?_
  cases b <;> (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega)))
def mCyclicSchoolbook (M : ℕ) : List Instr := [Instr.flat (flatten (mSchoolX M))]
theorem mCyclicSchoolbook_rep (M : ℕ) [NeZero M] :
    PRep (mCyclicSchoolbook M) (cyclicSchoolbook M) (en (Bool × ZMod M)) (en (ZMod M)) :=
  prep_ofSemEq (mSchoolX_rep M) (schoolX_semEq M)
def mSplitInput (m n L : ℕ) : List Instr :=
  ((List.range (2 * (L * m))).map fun q =>
      if q % (L * m) / m < n then
        [Instr.wire [q / (L * m) * (m * n) +
          ((n * (q % (L * m) % m) + q % (L * m) / m : ℕ) : ZMod (m * n)).val]]
      else [Instr.const 0 1]).flatten ++ [Instr.bundle (2 * (L * m))] ++
    [Instr.wire ((List.range (2 * (L * m))).map fun q => q * 1 + 0)] ++ [Instr.comp]
theorem mSplitInput_rep (m n L : ℕ) [NeZero m] [NeZero n] :
    PRep (mSplitInput m n L) (splitInput m n L)
      (en (Bool × ZMod (m * n))) (en (Bool × (Fin L × ZMod m))) := by
  unfold mSplitInput splitInput
  refine prep_comp (J := (Bool × (Fin L × ZMod m)) × PUnit)
    (prep_bundle (J := Bool × (Fin L × ZMod m)) _ fun o => ?_)
    (prep_wire (I := (Bool × (Fin L × ZMod m)) × PUnit) (O := Bool × (Fin L × ZMod m)) _ _
      fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega))))
  obtain ⟨b, k, j⟩ := o
  have hc : HasEnum.card (Fin L × ZMod m) = L * m := rfl
  rw [en_pair_div _ _ hc, en_pair_mod _ _ hc, en_pair_div _ _ (card_zmod m),
    en_pair_mod _ _ (card_zmod m), en_fin, en_zmod]
  by_cases hk : k.val < n
  · simp only [hk, if_true]
    refine prep_wire1 _ _ ?_
    (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega)))
  · simp only [hk, if_false]
    exact PRep.zero _ _
def mScatterX (N K : ℕ) (g : ℕ → ℕ) : List Instr :=
  ((List.range K).map fun t => fSumList ((((List.finRange N).filter fun i => g i.val = t)).map
      fun i => [Instr.wire [i.val]])).flatten ++ [Instr.bundle K] ++
    [Instr.wire ((List.range K).map fun t => t * 1 + 0)] ++ [Instr.comp]
def scatterX {I O : Type} [HasEnum I] [HasEnum O] [Fintype O] (g : ℕ → ℕ) :
    DivisionFree.Circuit I O :=
  .comp (.bundle fun o : O => DivisionFree.Circuit.sumList
      ((((List.finRange (HasEnum.card I)).filter fun i => g i.val = (en O o).val)).map
        fun i => DivisionFree.Circuit.wire fun _ : PUnit => (en I).symm i))
    (.wire fun o : O => (o, PUnit.unit))
theorem mScatterX_rep {I O : Type} [HasEnum I] [HasEnum O] [Fintype O] (g : ℕ → ℕ) :
    PRep (mScatterX (HasEnum.card I) (HasEnum.card O) g) (scatterX (I := I) (O := O) g)
      (en I) (en O) := by
  unfold mScatterX scatterX
  refine prep_comp (J := O × PUnit) (prep_bundle (J := O) _ fun o => ?_)
    (prep_wire (I := O × PUnit) (O := O) _ _ fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega))))
  refine fSumList_rep _ _ _ fun i _ => prep_wire1 _ _ ?_
  simp
theorem scatterX_semEq {I O : Type} [HasEnum I] [HasEnum O] [Fintype I] [Fintype O]
    [DecidableEq O] (f : I → O) (g : ℕ → ℕ) (hg : ∀ i, g (en I i).val = (en O (f i)).val) :
    SemEq (scatterX (I := I) (O := O) g) (scatter f) := by
  unfold scatterX scatter
  refine SemEq.comp (SemEq.bundle fun o => ?_) (SemEq.refl _)
  unfold scatterFiber
  refine sumList_perm' (en I).symm ?_ (fun i => DivisionFree.Circuit.wire fun _ : PUnit => i)
  refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 (fun x => ?_)
  · exact ((List.nodup_finRange _).filter _).map (en I).symm.injective
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [← (en I).apply_symm_apply i, hg] at hi
      exact (en O).injective (Fin.ext hi)
    · intro hx
      exact ⟨en I x, by rw [hg, hx], by simp⟩
theorem scatter_rep {I O : Type} [HasEnum I] [HasEnum O] [Fintype I] [Fintype O] [DecidableEq O]
    (f : I → O) (g : ℕ → ℕ) (hg : ∀ i, g (en I i).val = (en O (f i)).val) :
    PRep [Instr.flat (flatten (mScatterX (HasEnum.card I) (HasEnum.card O) g))] (scatter f)
      (en I) (en O) :=
  prep_ofSemEq (mScatterX_rep g) (scatterX_semEq f g hg)
def mCoefficientRecombine (m n L : ℕ) : List Instr :=
  [Instr.flat (flatten (mScatterX (L * m) (m * n)
    (fun q => ((n * (q % m) + q / m : ℕ) : ZMod (m * n)).val)))]
theorem mCoefficientRecombine_rep (m n L : ℕ) [NeZero m] [NeZero n] :
    PRep (mCoefficientRecombine m n L) (coefficientRecombine m n L)
      (en (Fin L × ZMod m)) (en (ZMod (m * n))) := by
  unfold mCoefficientRecombine coefficientRecombine
  refine scatter_rep (I := Fin L × ZMod m) (O := ZMod (m * n)) _
    (fun q => ((n * (q % m) + q / m : ℕ) : ZMod (m * n)).val) fun ij => ?_
  obtain ⟨k, j⟩ := ij
  rw [en_pair_div _ _ (card_zmod m), en_pair_mod _ _ (card_zmod m), en_fin, en_zmod, en_zmod]
attribute [simp] card_fin card_sum card_prod card_bool card_punit card_zmod
end AlmostLinearModComp.Composition.M
end


