-- Prove2me | Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
-- name    : ChvatalOneHard398_SAT_Codec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:33:04.463889+00:00
-- url     : https://prove2.me/theorems/cef16d50-6e86-5f5d-b255-ac5c5e86bc7e
-- title:
--   Polynomial-time codecs for the symbol encodings
-- statement:
--   Polynomial-time parsers and serializers between the symbol encodings over $\mathrm{Sym}=\{0,1,2,3\}$ used in this mission (binary naturals `encNat`, signed integers `encInt`, rationals `encRat`, vectors `encVec`, matrices `encMat`, length frames `frame`, lists `encList`) and plain data, inside the Boolean polynomial-time calculus `Poly` (a symbol word is carried by its five-bit block code).
--
--   **Serializers.** The maps
--
--   $$
--   k\mapsto \mathrm{encNat}(k),\quad z\mapsto \mathrm{encInt}(z),\quad q\mapsto\mathrm{encRat}(q),\quad w\mapsto \mathrm{frame}(w),\quad b\mapsto \mathrm{encBool}(b)
--   $$
--
--   are polynomial time, and so is $\mathrm{encList}\,e$ whenever $e$ is. On plain lists, `vecL v` (each rational followed by the separator 3) and `matL A` (each row written by `vecL` and closed by one more 3) are polynomial time and agree with `encVec` and `encMat` on `List.ofFn` (resp. the list of rows `rowsL`).
--
--   **Parsers.** There are polynomial-time maps `symNat`, `symInt`, `symRat`, `vecParse`, `matParse`, `unframe`, `listParse` on symbol words that invert the encodings:
--
--   $$
--   \mathrm{symRat}(\mathrm{encRat}\,q)=q,\qquad \mathrm{matParse}(\mathrm{matL}\,A)=A,\qquad \mathrm{unframe}(\mathrm{frame}\,u \mathbin{+\!\!+} v)=(u,v),\qquad \mathrm{listParse}(\mathrm{encList}\,e\,xs)=xs.\mathrm{map}\,e .
--   $$
--
--   Consequently the plain data of a BDD instance $(n,\text{rows of }B,t)$, of a rounding input, of a oracle step input `encStepIn encBDD`, and of parameters $(m,r,p,h,D,H,t)$ is polynomial-time computable from the wrapped encodings (`bdd_poly`, `roundIn_poly`, `stepIn_poly`, `params_poly`).
--
--   This library lets algorithms in the mission be written on ordinary data (natural numbers, rationals, lists) and transported to the symbol-level running-time statements through the bridge theorems `polyTime_of_poly` / `poly_of_polyTime`.
--
--   **Formalization Note.** The splitting and frame-peeling loops are `List.foldl` loops proved polynomial with the calculus' linear-growth fold; the frame loop is fueled by `min k |w|` copies of the remaining word so that it stays polynomial on arbitrary (non-encoding) inputs.
-- source:
--   Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems (ref/398.pdf), Sections 4-5: polynomial-time encoding conventions; standard binary encodings of rationals

import Mathlib
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Definitions.hex_30.hex_7a.Def_ChvatalOneHard398_SAT_Oracle
import Definitions.hex_61.hex_59.Def_ChvatalOneHard398_SAT_Rounding
namespace ChvatalOneHard398.SAT.Codec
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
  ChvatalOneHard398.SAT ChvatalOneHard398.SAT.Bridge
theorem symCode_injective : Function.Injective symCode := by
  intro x y h; revert x y h; decide
theorem sym_fun_poly {β : Type} [Coding β] (g : Sym → β) : Poly g :=
  ⟨PolyProgram.boolFunction symCode enc g symCode_injective⟩
theorem encodeBool_inj : Function.Injective encodeBool := by
  intro x y h; simpa [encodeBool] using h
theorem bool_fun_poly {β : Type} [Coding β] (g : Bool → β) : Poly g :=
  ⟨PolyProgram.boolFunction encodeBool enc g encodeBool_inj⟩
theorem sym_fun_poly_comp {α β : Type} [Coding α] [Coding β] (g : Sym → β) {h : α → Sym}
    (hh : Poly h) : Poly (fun a => g (h a)) := Poly.comp (sym_fun_poly g) hh
theorem bool_fun_poly_comp {α β : Type} [Coding α] [Coding β] (g : Bool → β) {h : α → Bool}
    (hh : Poly h) : Poly (fun a => g (h a)) := Poly.comp (bool_fun_poly g) hh
theorem nat_bits_poly : Poly (Nat.bits : ℕ → List Bool) := by
  let P : PolyProgram Nat.bits id (Nat.bits : ℕ → List Bool) :=
    (PolyProgram.identity (id : List Bool → List Bool)).recode Nat.bits (fun _ => rfl) (fun _ => rfl)
  exact ⟨(P.comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩
theorem encodePosNum_eq_bits (p : PosNum) : Computability.encodePosNum p = Nat.bits (p : ℕ) := by
  induction p with
  | one => rfl
  | bit1 p ih =>
    rw [Computability.encodePosNum, ih, PosNum.cast_bit1]
    have h := Nat.bits_append_bit (p : ℕ) true (fun _ => rfl)
    rw [Nat.bit_val] at h
    simp only [Bool.toNat_true] at h
    rw [two_mul] at h
    rw [h]
  | bit0 p ih =>
    rw [Computability.encodePosNum, ih, PosNum.cast_bit0]
    have hp : (p : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.1 (PosNum.cast_pos p)
    have h := Nat.bits_append_bit (p : ℕ) false (fun h => absurd h hp)
    rw [Nat.bit_val] at h
    simp only [Bool.toNat_false, add_zero] at h
    rw [two_mul] at h
    rw [h]
theorem encodeNat_eq_bits (n : ℕ) : Computability.encodeNat n = Nat.bits n := by
  unfold Computability.encodeNat Computability.encodeNum
  rcases h : (n : Num) with _ | p
  · have : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    subst this; rfl
  · have hn : n = (p : ℕ) := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    subst hn
    exact encodePosNum_eq_bits p
theorem encNat_eq (k : ℕ) : encNat k = (Nat.bits k).map bit := by
  rw [encNat, encodeNat_eq_bits]
theorem encNat_poly : Poly encNat := by
  have h : Poly (fun k : ℕ => (Nat.bits k).map (fun b => bit b)) :=
    Poly.list_map (f := fun _ b => bit b) (bool_fun_poly_comp bit Poly.snd) nat_bits_poly
  have he : encNat = fun k : ℕ => (Nat.bits k).map (fun b => bit b) := funext encNat_eq
  rw [he]; exact h
theorem int_parts_poly : Poly (fun z : ℤ => (decide (z < 0), z.natAbs)) :=
  ⟨(PolyProgram.identity (Signed.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem int_sign_poly : Poly (fun z : ℤ => decide (z < 0)) :=
  Poly.comp (f := fun x : Bool × ℕ => x.1) Poly.fst int_parts_poly
theorem int_natAbs_poly : Poly (fun z : ℤ => z.natAbs) :=
  Poly.comp (f := fun x : Bool × ℕ => x.2) Poly.snd int_parts_poly
theorem rat_parts_poly : Poly (fun q : ℚ => (q.num, q.den)) :=
  ⟨(PolyProgram.identity (Ratio.encode)).recode id (fun _ => rfl) (fun _ => rfl)⟩
theorem rat_num_poly : Poly (fun q : ℚ => q.num) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.1) Poly.fst rat_parts_poly
theorem rat_den_poly : Poly (fun q : ℚ => q.den) :=
  Poly.comp (f := fun x : ℤ × ℕ => x.2) Poly.snd rat_parts_poly
theorem append_poly {α β : Type} [Coding α] [Coding β] [Inhabited β] {f g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a ++ g a) :=
  Poly.comp (Poly.list_append) (Poly.pair hf hg)
theorem cons_poly {α β : Type} [Coding α] [Coding β] {f : α → β} {g : α → List β}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => f a :: g a) :=
  Poly.comp (Poly.list_cons) (Poly.pair hf hg)
theorem encInt_poly : Poly encInt := by
  have h : Poly (fun z : ℤ => bit (decide (z < 0)) :: encNat z.natAbs) :=
    cons_poly (bool_fun_poly_comp bit int_sign_poly) (Poly.comp encNat_poly int_natAbs_poly)
  exact h
theorem encRat_poly : Poly encRat := by
  have h : Poly (fun q : ℚ => encInt q.num ++ [2] ++ encNat q.den) :=
    append_poly (append_poly (Poly.comp encInt_poly rat_num_poly) (Automatic.Poly.const _))
      (Poly.comp encNat_poly rat_den_poly)
  exact h
theorem frame_poly : Poly frame := by
  have h : Poly (fun w : List Sym => encNat w.length ++ [2] ++ w) :=
    append_poly (append_poly (Poly.comp encNat_poly Poly.list_length) (Automatic.Poly.const _)) Poly.identity
  exact h
theorem frame_poly_comp {α : Type} [Coding α] {f : α → List Sym} (hf : Poly f) :
    Poly (fun a => frame (f a)) := Poly.comp frame_poly hf
theorem encBool_poly : Poly encBool := bool_fun_poly _
theorem flatMap_poly {α β : Type} [Coding α] [Coding β] [Inhabited α] [Inhabited β]
    {e : α → List β} (he : Poly e) : Poly (fun xs : List α => xs.flatMap e) :=
  Poly.list_flatMap (f := fun _ a => e a) (Poly.comp he Poly.snd) Poly.identity
theorem encList_poly {α : Type} [Coding α] [Inhabited α] {e : α → List Sym} (he : Poly e) :
    Poly (encList e) := by
  have h : Poly (fun xs : List α => encNat xs.length ++ [2] ++ xs.flatMap (fun x => frame (e x))) :=
    append_poly (append_poly (Poly.comp encNat_poly Poly.list_length) (Automatic.Poly.const _))
      (flatMap_poly (frame_poly_comp he))
  exact h
def vecL (v : List ℚ) : List Sym := v.flatMap (fun q => encRat q ++ [3])
def matL (A : List (List ℚ)) : List Sym := A.flatMap (fun r => vecL r ++ [3])
theorem vecL_poly : Poly vecL := flatMap_poly (append_poly encRat_poly (Automatic.Poly.const _))
theorem matL_poly : Poly matL := flatMap_poly (append_poly vecL_poly (Automatic.Poly.const _))
theorem encVec_eq {k : ℕ} (x : Fin k → ℚ) : encVec x = vecL (List.ofFn x) := by
  rw [encVec, vecL, List.ofFn_eq_map, List.flatMap_map]
def rowsL {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) : List (List ℚ) :=
  List.ofFn (fun i => List.ofFn (A i))
theorem encMat_eq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℚ) :
    RobustToDynamics.encMat A = matL (rowsL A) := by
  rw [RobustToDynamics.encMat, matL, rowsL, List.ofFn_eq_map, List.flatMap_map]
  congr 1; funext i; rw [encVec_eq]
theorem take_poly {α β : Type} [Coding α] [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hf hg)
theorem drop_poly {α β : Type} [Coding α] [Coding β] [Inhabited β] {f : α → List β} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hf hg)
theorem nat_add_poly {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun a => f a + g a) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 + x.2) Poly.nat_add (Poly.pair hf hg)
def symNat (w : List Sym) : ℕ := Word.value (w.map (fun s => decide (s = 1)))
theorem symNat_encNat (k : ℕ) : symNat (encNat k) = k := by
  rw [symNat, encNat_eq, List.map_map]
  have : ((fun s : Sym => decide (s = 1)) ∘ bit) = id := by
    funext b; cases b <;> rfl
  rw [this, List.map_id, Word.value_bits]
theorem symNat_poly : Poly symNat :=
  Poly.comp (f := Word.value) ⟨BooleanLists.valueProgram⟩
    (Poly.list_map (f := fun _ s => decide (s = 1))
      (sym_fun_poly_comp (fun s : Sym => decide (s = 1)) (h := fun x : List Sym × Sym => x.2) Poly.snd)
      Poly.identity)
def symInt (w : List Sym) : ℤ := Signed.value (decide (w.head?.getD 0 = 1)) (symNat w.tail)
theorem symInt_encInt (z : ℤ) : symInt (encInt z) = z := by
  have hb : ∀ b : Bool, decide (bit b = 1) = b := by decide
  simp only [symInt, encInt, List.head?_cons, Option.getD_some, List.tail_cons, hb, symNat_encNat,
    Signed.value]
  by_cases h : z < 0
  · have e : bit true = 1 := rfl
    simp [h, abs_of_neg h, e]
  · have e : ¬ bit false = 1 := by decide
    simp [h, abs_of_nonneg (not_lt.1 h), e]
theorem symInt_poly : Poly symInt :=
  Poly.comp (f := fun x : Bool × ℕ => Signed.value x.1 x.2) QMCNumericRuntime.parser_signed_poly
    (Poly.pair (sym_fun_poly_comp (fun s => decide (s = 1)) (Poly.list_head 0))
      (Poly.comp symNat_poly Poly.list_tail))
def sepIdx (s : Sym) (w : List Sym) : ℕ := w.findIdx (fun c => decide (c = s))
def before (s : Sym) (w : List Sym) : List Sym := w.take (sepIdx s w)
def after (s : Sym) (w : List Sym) : List Sym := w.drop (sepIdx s w + 1)
theorem sepIdx_poly (s : Sym) : Poly (sepIdx s) :=
  Poly.list_findIdx (f := fun _ c => decide (c = s))
    (sym_fun_poly_comp (fun c : Sym => decide (c = s)) (h := fun x : List Sym × Sym => x.2) Poly.snd)
    Poly.identity
theorem before_poly (s : Sym) : Poly (before s) := take_poly Poly.identity (sepIdx_poly s)
theorem after_poly (s : Sym) : Poly (after s) :=
  drop_poly Poly.identity (nat_add_poly (sepIdx_poly s) (Automatic.Poly.const 1))
theorem sepIdx_append (s : Sym) (u v : List Sym) (hu : s ∉ u) : sepIdx s (u ++ s :: v) = u.length := by
  induction u with
  | nil => simp [sepIdx, List.findIdx_cons]
  | cons c u ih =>
    have hc : c ≠ s := fun h => hu (h ▸ List.mem_cons_self)
    have hu' : s ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    simp only [sepIdx] at ih ⊢
    rw [List.cons_append, List.findIdx_cons]
    simp [hc, ih hu']
theorem before_append (s : Sym) (u v : List Sym) (hu : s ∉ u) : before s (u ++ s :: v) = u := by
  rw [before, sepIdx_append s u v hu, List.take_left']; rfl
theorem after_append (s : Sym) (u v : List Sym) (hu : s ∉ u) : after s (u ++ s :: v) = v := by
  rw [after, sepIdx_append s u v hu]
  simp
theorem encNat_lt (k : ℕ) : ∀ c ∈ encNat k, c.val < 2 := by
  intro c hc
  rw [encNat, List.mem_map] at hc
  obtain ⟨b, _, rfl⟩ := hc
  cases b <;> decide
theorem encInt_lt (z : ℤ) : ∀ c ∈ encInt z, c.val < 2 := by
  intro c hc
  rw [encInt, List.mem_cons] at hc
  rcases hc with rfl | hc
  · cases decide (z < 0) <;> decide
  · exact encNat_lt _ c hc
theorem encRat_lt (q : ℚ) : ∀ c ∈ encRat q, c.val < 3 := by
  intro c hc
  simp only [encRat, List.mem_append, List.mem_singleton] at hc
  rcases hc with (hc | rfl) | hc
  · have := encInt_lt _ c hc; omega
  · decide
  · have := encNat_lt _ c hc; omega
theorem not_mem_of_lt {u : List Sym} {m : ℕ} (h : ∀ c ∈ u, c.val < m) (s : Sym) (hs : m ≤ s.val) :
    s ∉ u := fun hm => by have := h s hm; omega
theorem encRat_ne_nil (q : ℚ) : encRat q ≠ [] := by simp [encRat, encInt]
def symRat (w : List Sym) : ℚ := mkRat (symInt (before 2 w)) (symNat (after 2 w))
theorem symRat_encRat (q : ℚ) : symRat (encRat q) = q := by
  have h2 : (2 : Sym) ∉ encInt q.num := not_mem_of_lt (encInt_lt _) 2 (by decide)
  have he : encRat q = encInt q.num ++ 2 :: encNat q.den := by simp [encRat]
  rw [symRat, he, before_append _ _ _ h2, after_append _ _ _ h2, symInt_encInt, symNat_encNat,
    Rat.mkRat_self]
theorem symRat_poly : Poly symRat :=
  Poly.comp (f := fun x : ℤ × ℕ => mkRat x.1 x.2) QMCNumericRuntime.parser_mkRat_poly
    (Poly.pair (Poly.comp symInt_poly (before_poly 2)) (Poly.comp symNat_poly (after_poly 2)))
section Split
variable {α : Type} [DecidableEq α]
def splitStep (s : α) (st : List α × List (List α)) (c : α) : List α × List (List α) :=
  if c = s then ([], st.2 ++ [st.1]) else (st.1 ++ [c], st.2)
def splitT (s : α) (w : List α) : List (List α) := (w.foldl (splitStep s) ([], [])).2
theorem encodeList_append' {β : Type} (e : β → List Bool) (xs ys : List β) :
    encodeList e (xs ++ ys) = encodeList e xs ++ encodeList e ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, ih]
theorem foldl_split_item (s : α) (u rest : List α) (cur : List α) (acc : List (List α))
    (hu : s ∉ u) :
    (u ++ s :: rest).foldl (splitStep s) (cur, acc) =
      rest.foldl (splitStep s) ([], acc ++ [cur ++ u]) := by
  induction u generalizing cur with
  | nil => simp [splitStep]
  | cons c u ih =>
    have hc : c ≠ s := fun h => hu (h ▸ List.mem_cons_self)
    have hu' : s ∉ u := fun h => hu (List.mem_cons_of_mem _ h)
    rw [List.cons_append, List.foldl_cons]
    simp only [splitStep, hc, if_false]
    rw [ih _ hu']
    simp
theorem foldl_split_flatMap {β : Type} (s : α) (e : β → List α) (xs : List β)
    (h : ∀ x ∈ xs, s ∉ e x) (acc : List (List α)) :
    (xs.flatMap (fun x => e x ++ [s])).foldl (splitStep s) ([], acc) = ([], acc ++ xs.map e) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.append_assoc, List.singleton_append,
      foldl_split_item s (e x) _ [] acc (h x List.mem_cons_self)]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp
theorem splitT_flatMap {β : Type} (s : α) (e : β → List α) (xs : List β)
    (h : ∀ x ∈ xs, s ∉ e x) : splitT s (xs.flatMap (fun x => e x ++ [s])) = xs.map e := by
  rw [splitT, foldl_split_flatMap s e xs h []]
  simp
variable [Coding α] [Inhabited α]
theorem splitStep_poly (s : α) (hs : Poly (fun a : α => decide (a = s))) :
    Poly (fun x : (List α × List (List α)) × α => splitStep s x.1 x.2) := by
  unfold splitStep
  have hp : Poly (fun x : (List α × List (List α)) × α => decide (x.2 = s)) :=
    Poly.comp hs Poly.snd
  exact Poly.ite_prop hp
    (Poly.pair (Automatic.Poly.const []) (append_poly (Poly.comp Poly.snd Poly.fst)
      (cons_poly (Poly.comp Poly.fst Poly.fst) (Automatic.Poly.const []))))
    (Poly.pair (append_poly (Poly.comp Poly.fst Poly.fst) (cons_poly Poly.snd (Automatic.Poly.const [])))
      (Poly.comp Poly.snd Poly.fst))
theorem splitStep_len (s : α) (b : List α × List (List α)) (a : α) :
    (enc (splitStep s b a)).length ≤ (enc b).length + 2 * (2 * (enc a).length + 1) := by
  rcases b with ⟨cur, acc⟩
  unfold splitStep
  split_ifs
  · change (encodePair (encodeList enc) (encodeList (encodeList enc)) ([], acc ++ [cur])).length ≤
      (encodePair (encodeList enc) (encodeList (encodeList enc)) (cur, acc)).length + _
    simp only [encodePair_length, encodeList_append', List.length_append, EncodedList.cons_length]
    simp [encodeList]
    omega
  · change (encodePair (encodeList enc) (encodeList (encodeList enc)) (cur ++ [a], acc)).length ≤
      (encodePair (encodeList enc) (encodeList (encodeList enc)) (cur, acc)).length + _
    simp only [encodePair_length, encodeList_append', List.length_append, EncodedList.cons_length]
    simp [encodeList]
    omega
theorem splitT_poly (s : α) (hs : Poly (fun a : α => decide (a = s))) : Poly (splitT s) := by
  have hf : Poly (fun x : List α × (List α × List (List α)) => x.1.foldl (splitStep s) x.2) :=
    ⟨((splitStep_poly s hs).program.listFoldLinear default 2 (fun b a => splitStep_len s b a)).congr
      _ (fun _ => rfl)⟩
  have h2 : Poly (fun w : List α => w.foldl (splitStep s) ([], [])) :=
    Poly.comp (f := fun x : List α × (List α × List (List α)) => x.1.foldl (splitStep s) x.2)
      (g := fun w => (w, (([] : List α), ([] : List (List α))))) hf
      (Poly.pair Poly.identity (Automatic.Poly.const _))
  exact Poly.comp (f := fun x : List α × List (List α) => x.2) Poly.snd h2
end Split
theorem sym_eq_poly (s : Sym) : Poly (fun a : Sym => decide (a = s)) := sym_fun_poly _
theorem nil_eq_poly : Poly (fun a : List Sym => decide (a = [])) := by
  have h : (fun a : List Sym => decide (a = [])) = List.isEmpty := by
    funext a; cases a <;> rfl
  rw [h]; exact Poly.list_empty
def vecParse (w : List Sym) : List ℚ := (splitT 3 w).map symRat
def matParse (w : List Sym) : List (List ℚ) := (splitT [] (splitT 3 w)).map (fun r => r.map symRat)
theorem vecParse_poly : Poly vecParse :=
  Poly.list_map (f := fun _ u => symRat u) (Poly.comp symRat_poly Poly.snd)
    (splitT_poly 3 (sym_eq_poly 3))
theorem matParse_poly : Poly matParse := by
  have hrow : Poly (fun x : List Sym × List (List Sym) => x.2.map symRat) :=
    Poly.list_map (f := fun _ u => symRat u) (Poly.comp symRat_poly Poly.snd) Poly.snd
  exact Poly.list_map (f := fun _ r => r.map symRat) hrow
    (Poly.comp (splitT_poly [] nil_eq_poly) (splitT_poly 3 (sym_eq_poly 3)))
theorem three_not_mem_encRat (q : ℚ) : (3 : Sym) ∉ encRat q :=
  not_mem_of_lt (encRat_lt q) 3 (by decide)
theorem splitT_vecL (v : List ℚ) : splitT 3 (vecL v) = v.map encRat :=
  splitT_flatMap 3 encRat v (fun q _ => three_not_mem_encRat q)
theorem vecParse_vecL (v : List ℚ) : vecParse (vecL v) = v := by
  rw [vecParse, splitT_vecL, List.map_map]
  have : symRat ∘ encRat = id := funext symRat_encRat
  rw [this, List.map_id]
theorem matL_eq (A : List (List ℚ)) :
    matL A = (A.flatMap (fun r => r.map encRat ++ [[]])).flatMap (fun u => u ++ [3]) := by
  rw [List.flatMap_assoc]
  unfold matL vecL
  congr 1; funext r
  simp [List.flatMap_append, List.flatMap_map]
theorem matParse_matL (A : List (List ℚ)) : matParse (matL A) = A := by
  have h1 : splitT 3 (matL A) = A.flatMap (fun r => r.map encRat ++ [[]]) := by
    rw [matL_eq]
    have := splitT_flatMap 3 id (A.flatMap (fun r => r.map encRat ++ [[]])) (by
      intro u hu
      simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at hu
      obtain ⟨r, _, ⟨q, _, rfl⟩ | rfl⟩ := hu
      · exact three_not_mem_encRat q
      · simp)
    simpa using this
  have h2 : splitT [] (A.flatMap (fun r => r.map encRat ++ [[]])) = A.map (fun r => r.map encRat) :=
    splitT_flatMap ([] : List Sym) (fun r => r.map encRat) A (by
      intro r _ hm
      rw [List.mem_map] at hm
      obtain ⟨q, _, hq⟩ := hm
      exact encRat_ne_nil q hq)
  rw [matParse, h1, h2, List.map_map]
  have : ((fun r : List (List Sym) => r.map symRat) ∘ fun r : List ℚ => r.map encRat) = id := by
    funext r; simp [List.map_map, Function.comp_def, symRat_encRat]
  rw [this, List.map_id]
def unframe (w : List Sym) : List Sym × List Sym :=
  ((after 2 w).take (symNat (before 2 w)), (after 2 w).drop (symNat (before 2 w)))
theorem unframe_poly : Poly unframe :=
  Poly.pair (take_poly (after_poly 2) (Poly.comp symNat_poly (before_poly 2)))
    (drop_poly (after_poly 2) (Poly.comp symNat_poly (before_poly 2)))
theorem two_not_mem_encNat (k : ℕ) : (2 : Sym) ∉ encNat k := not_mem_of_lt (encNat_lt k) 2 (by decide)
theorem unframe_frame (u v : List Sym) : unframe (frame u ++ v) = (u, v) := by
  have he : frame u ++ v = encNat u.length ++ 2 :: (u ++ v) := by simp [frame]
  rw [unframe, he, before_append _ _ _ (two_not_mem_encNat _),
    after_append _ _ _ (two_not_mem_encNat _), symNat_encNat]
  simp
def bddData (x : BDDInput) : ℕ × (List (List ℚ) × List ℚ) :=
  (x.n, rowsL x.basis, List.ofFn x.target)
def parseBDD (w : List Sym) : ℕ × (List (List ℚ) × List ℚ) :=
  (symNat (before 2 w), matParse (unframe (after 2 w)).1, vecParse ((unframe (after 2 w)).2.drop 1))
theorem parseBDD_poly : Poly parseBDD :=
  Poly.pair (Poly.comp symNat_poly (before_poly 2))
    (Poly.pair (Poly.comp matParse_poly (Poly.comp (f := fun x : List Sym × List Sym => x.1) Poly.fst
        (Poly.comp unframe_poly (after_poly 2))))
      (Poly.comp vecParse_poly (drop_poly (Poly.comp (f := fun x : List Sym × List Sym => x.2)
        Poly.snd (Poly.comp unframe_poly (after_poly 2))) (Automatic.Poly.const 1))))
theorem parseBDD_encBDD (x : BDDInput) : parseBDD (encBDD x) = bddData x := by
  have he : encBDD x = encNat x.n ++ 2 :: (frame (matL (rowsL x.basis)) ++
      3 :: vecL (List.ofFn x.target)) := by
    simp [encBDD, encMat_eq, encVec_eq]
  rw [parseBDD, he, before_append _ _ _ (two_not_mem_encNat _),
    after_append _ _ _ (two_not_mem_encNat _), unframe_frame, symNat_encNat]
  simp [matParse_matL, vecParse_vecL, bddData]
theorem bdd_poly : Poly (fun c : Coded encBDD => bddData c.val) := by
  have h := Poly.comp parseBDD_poly (coded_val_poly encBDD)
  have he : (fun c : Coded encBDD => parseBDD (encBDD c.val)) = fun c => bddData c.val := by
    funext c; exact parseBDD_encBDD c.val
  rw [← he]; exact h
theorem symWord_enc_length (w : List Sym) : (encodeList symCode w).length = 5 * w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have : (quote (symCode x)).length = 5 := by revert x; decide
    simp only [encodeList, List.length_append, ih, List.length_cons, this]
    omega
def ufStep (st : List Sym × List (List Sym)) (a : List Sym) : List Sym × List (List Sym) :=
  ((unframe st.1).2, st.2 ++ [((unframe st.1).1).take a.length])
def copies (k : ℕ) (body : List Sym) : List (List Sym) := (body.map (fun _ => body)).take k
def unframeN (k : ℕ) (body : List Sym) : List (List Sym) :=
  ((copies k body).foldl ufStep (body, [])).2
theorem ufStep_poly : Poly (fun x : (List Sym × List (List Sym)) × List Sym => ufStep x.1 x.2) := by
  unfold ufStep
  have hu : Poly (fun x : (List Sym × List (List Sym)) × List Sym => unframe x.1.1) :=
    Poly.comp unframe_poly (Poly.comp (f := fun y : List Sym × List (List Sym) => y.1) Poly.fst Poly.fst)
  exact Poly.pair (Poly.comp (f := fun y : List Sym × List Sym => y.2) Poly.snd hu)
    (append_poly (Poly.comp (f := fun y : List Sym × List (List Sym) => y.2) Poly.snd Poly.fst)
      (cons_poly (take_poly (Poly.comp (f := fun y : List Sym × List Sym => y.1) Poly.fst hu)
        (Poly.comp Poly.list_length Poly.snd)) (Automatic.Poly.const [])))
theorem unframe_snd_length (w : List Sym) : (unframe w).2.length ≤ w.length := by
  simp only [unframe, after, List.length_drop]
  omega
theorem ufStep_len (b : List Sym × List (List Sym)) (a : List Sym) :
    (enc (ufStep b a)).length ≤ (enc b).length + 1 * (2 * (enc a).length + 1) := by
  rcases b with ⟨rest, acc⟩
  change (encodePair (encodeList symCode) (encodeList (encodeList symCode)) (ufStep (rest, acc) a)).length ≤
    (encodePair (encodeList symCode) (encodeList (encodeList symCode)) (rest, acc)).length +
      1 * (2 * (encodeList symCode a).length + 1)
  have h1 := unframe_snd_length rest
  have h2 : ((unframe rest).1.take a.length).length ≤ a.length := by simp
  simp only [ufStep, encodePair_length, encodeList_append', List.length_append,
    EncodedList.cons_length, symWord_enc_length]
  simp only [encodeList, List.length_nil]
  omega
theorem copies_poly : Poly (fun x : ℕ × List Sym => copies x.1 x.2) := by
  unfold copies
  exact take_poly (Poly.list_map (f := fun y : ℕ × List Sym => fun _ : Sym => y.2)
    (Poly.comp (f := fun y : ℕ × List Sym => y.2) Poly.snd Poly.fst) Poly.snd) Poly.fst
theorem unframeN_poly : Poly (fun x : ℕ × List Sym => unframeN x.1 x.2) := by
  have hf : Poly (fun x : List (List Sym) × (List Sym × List (List Sym)) => x.1.foldl ufStep x.2) :=
    ⟨(ufStep_poly.program.listFoldLinear default 1 (fun b a => ufStep_len b a)).congr
      _ (fun _ => rfl)⟩
  have h2 : Poly (fun x : ℕ × List Sym => (copies x.1 x.2).foldl ufStep (x.2, [])) :=
    Poly.comp (f := fun x : List (List Sym) × (List Sym × List (List Sym)) => x.1.foldl ufStep x.2)
      (g := fun x : ℕ × List Sym => (copies x.1 x.2, (x.2, ([] : List (List Sym))))) hf
      (Poly.pair copies_poly (Poly.pair Poly.snd (Automatic.Poly.const _)))
  exact Poly.comp (f := fun x : List Sym × List (List Sym) => x.2) Poly.snd h2
theorem foldl_ufStep (xs : List (List Sym)) (tail a : List Sym) (acc : List (List Sym))
    (hm : ∀ u ∈ xs, u.length ≤ a.length) :
    (List.replicate xs.length a).foldl ufStep (xs.flatMap frame ++ tail, acc) = (tail, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons u xs ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons, List.flatMap_cons, List.append_assoc]
    have hs : ufStep (frame u ++ (xs.flatMap frame ++ tail), acc) a =
        (xs.flatMap frame ++ tail, acc ++ [u]) := by
      simp only [ufStep, unframe_frame]
      rw [List.take_of_length_le (hm u List.mem_cons_self)]
    rw [hs, ih _ (fun v hv => hm v (List.mem_cons_of_mem _ hv))]
    simp
theorem length_le_flatMap_frame (xs : List (List Sym)) : xs.length ≤ (xs.flatMap frame).length := by
  induction xs with
  | nil => simp
  | cons u xs ih => simp [frame]; omega
theorem mem_length_le_flatMap_frame (xs : List (List Sym)) :
    ∀ u ∈ xs, u.length ≤ (xs.flatMap frame).length := by
  intro u hu
  have : u.length ≤ (frame u).length := by simp [frame]; omega
  have h2 : (frame u).length ≤ (xs.flatMap frame).length := by
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map_of_mem hu)
  omega
theorem unframeN_flatMap (xs : List (List Sym)) :
    unframeN xs.length (xs.flatMap frame) = xs := by
  set body := xs.flatMap frame
  have hc : copies xs.length body = List.replicate xs.length body := by
    rw [copies, List.map_const', List.take_replicate, Nat.min_eq_left (length_le_flatMap_frame xs)]
  rw [unframeN, hc]
  have := foldl_ufStep xs [] body [] (mem_length_le_flatMap_frame xs)
  rw [List.append_nil] at this
  rw [this]; simp
def listParse (w : List Sym) : List (List Sym) := unframeN (symNat (before 2 w)) (after 2 w)
theorem listParse_poly : Poly listParse :=
  Poly.comp (f := fun x : ℕ × List Sym => unframeN x.1 x.2) unframeN_poly
    (Poly.pair (Poly.comp symNat_poly (before_poly 2)) (after_poly 2))
theorem listParse_encList {A : Type} (e : A → List Sym) (xs : List A) :
    listParse (encList e xs) = xs.map e := by
  have he : encList e xs = encNat xs.length ++ 2 :: (xs.map e).flatMap frame := by
    simp [encList, List.flatMap_map]
  rw [listParse, he, before_append _ _ _ (two_not_mem_encNat _),
    after_append _ _ _ (two_not_mem_encNat _), symNat_encNat]
  have := unframeN_flatMap (xs.map e)
  rw [List.length_map] at this
  exact this
def boolOfWord (u : List Sym) : Bool := decide (u.head?.getD 0 = 1)
theorem boolOfWord_poly : Poly boolOfWord :=
  sym_fun_poly_comp (fun s : Sym => decide (s = 1)) (Poly.list_head 0)
theorem boolOfWord_encBool (b : Bool) : boolOfWord (encBool b) = b := by cases b <;> rfl
def boolsParse (w : List Sym) : List Bool := (listParse w).map boolOfWord
theorem boolsParse_poly : Poly boolsParse :=
  Poly.list_map (f := fun _ u => boolOfWord u) (Poly.comp boolOfWord_poly Poly.snd) listParse_poly
theorem boolsParse_encList (bs : List Bool) : boolsParse (encList encBool bs) = bs := by
  rw [boolsParse, listParse_encList, List.map_map]
  have : boolOfWord ∘ encBool = id := funext boolOfWord_encBool
  rw [this, List.map_id]
theorem unframe_fst_poly : Poly (fun w : List Sym => (unframe w).1) :=
  Poly.comp (f := fun x : List Sym × List Sym => x.1) Poly.fst unframe_poly
theorem unframe_snd_poly : Poly (fun w : List Sym => (unframe w).2) :=
  Poly.comp (f := fun x : List Sym × List Sym => x.2) Poly.snd unframe_poly
def stepInData (z : BDDInput × List Bool) : (ℕ × (List (List ℚ) × List ℚ)) × List Bool :=
  (bddData z.1, z.2)
def parseStepIn (w : List Sym) : (ℕ × (List (List ℚ) × List ℚ)) × List Bool :=
  (parseBDD (unframe w).1, boolsParse (unframe w).2)
theorem parseStepIn_poly : Poly parseStepIn :=
  Poly.pair (Poly.comp parseBDD_poly unframe_fst_poly) (Poly.comp boolsParse_poly unframe_snd_poly)
theorem parseStepIn_enc (z : BDDInput × List Bool) :
    parseStepIn (encStepIn encBDD z) = stepInData z := by
  rw [parseStepIn, encStepIn, unframe_frame, parseBDD_encBDD, boolsParse_encList]; rfl
theorem stepIn_poly : Poly (fun c : Coded (encStepIn encBDD) => stepInData c.val) := by
  have h := Poly.comp parseStepIn_poly (coded_val_poly (encStepIn encBDD))
  have he : (fun c : Coded (encStepIn encBDD) => parseStepIn (encStepIn encBDD c.val)) =
      fun c => stepInData c.val := by
    funext c; exact parseStepIn_enc c.val
  rw [← he]; exact h
def roundInData (x : RoundInput) : (ℕ × (List (List ℚ) × List ℚ)) × ℚ := (bddData x.1, x.2)
def parseRoundIn (w : List Sym) : (ℕ × (List (List ℚ) × List ℚ)) × ℚ :=
  (parseBDD (unframe w).1, symRat (unframe w).2)
theorem parseRoundIn_poly : Poly parseRoundIn :=
  Poly.pair (Poly.comp parseBDD_poly unframe_fst_poly) (Poly.comp symRat_poly unframe_snd_poly)
theorem parseRoundIn_enc (x : RoundInput) : parseRoundIn (encRoundInput x) = roundInData x := by
  rw [parseRoundIn, encRoundInput, unframe_frame, parseBDD_encBDD, symRat_encRat]; rfl
theorem roundIn_poly : Poly (fun c : Coded encRoundInput => roundInData c.val) := by
  have h := Poly.comp parseRoundIn_poly (coded_val_poly encRoundInput)
  have he : (fun c : Coded encRoundInput => parseRoundIn (encRoundInput c.val)) =
      fun c => roundInData c.val := by
    funext c; exact parseRoundIn_enc c.val
  rw [← he]; exact h
def paramsData (a : Params) : ℕ × ℕ × List ℕ × ℕ × ℕ × List (List ℚ) × List ℚ :=
  (a.m, a.r, a.p, a.h, a.D, rowsL (fun i j => (a.H i j : ℚ)), List.ofFn (fun i => (a.t i : ℚ)))
def peel : ℕ → List Sym → List Sym
  | 0, w => w
  | i + 1, w => (unframe (peel i w)).2
def piece (i : ℕ) (w : List Sym) : List Sym := (unframe (peel i w)).1
theorem peel_poly (i : ℕ) : Poly (peel i) := by
  induction i with
  | zero => exact Poly.identity
  | succ i ih =>
    show Poly (fun w => (unframe (peel i w)).2)
    exact Poly.comp (f := fun w => (unframe w).2) (g := peel i) unframe_snd_poly ih
theorem piece_poly (i : ℕ) : Poly (piece i) := by
  show Poly (fun w => (unframe (peel i w)).1)
  exact Poly.comp (f := fun w => (unframe w).1) (g := peel i) unframe_fst_poly (peel_poly i)
def parseParams (w : List Sym) : ℕ × ℕ × List ℕ × ℕ × ℕ × List (List ℚ) × List ℚ :=
  ((piece 0 w).length, (piece 1 w).length, (listParse (piece 2 w)).map List.length,
    (piece 3 w).length, symNat (piece 4 w), matParse (piece 5 w), vecParse (peel 6 w))
theorem parseParams_poly : Poly parseParams := by
  have h0 : Poly (fun w => (piece 0 w).length) :=
    Poly.comp (f := List.length) (g := piece 0) Poly.list_length (piece_poly 0)
  have h1 : Poly (fun w => (piece 1 w).length) :=
    Poly.comp (f := List.length) (g := piece 1) Poly.list_length (piece_poly 1)
  have h3 : Poly (fun w => (piece 3 w).length) :=
    Poly.comp (f := List.length) (g := piece 3) Poly.list_length (piece_poly 3)
  have hl : Poly (fun w => listParse (piece 2 w)) :=
    Poly.comp (f := listParse) (g := piece 2) listParse_poly (piece_poly 2)
  have h2 : Poly (fun w => (listParse (piece 2 w)).map List.length) :=
    Poly.list_map (f := fun (_ : List Sym) (u : List Sym) => u.length)
      (Poly.comp (f := List.length) (g := fun x : List Sym × List Sym => x.2) Poly.list_length Poly.snd)
      (as := fun w => listParse (piece 2 w)) hl
  have h4 : Poly (fun w => symNat (piece 4 w)) :=
    Poly.comp (f := symNat) (g := piece 4) symNat_poly (piece_poly 4)
  have h5 : Poly (fun w => matParse (piece 5 w)) :=
    Poly.comp (f := matParse) (g := piece 5) matParse_poly (piece_poly 5)
  have h6 : Poly (fun w => vecParse (peel 6 w)) :=
    Poly.comp (f := vecParse) (g := peel 6) vecParse_poly (peel_poly 6)
  have q56 : Poly (fun w => (matParse (piece 5 w), vecParse (peel 6 w))) := Poly.pair h5 h6
  have q4 : Poly (fun w => (symNat (piece 4 w), matParse (piece 5 w), vecParse (peel 6 w))) :=
    Poly.pair h4 q56
  have q3 : Poly (fun w => ((piece 3 w).length, symNat (piece 4 w), matParse (piece 5 w),
      vecParse (peel 6 w))) := Poly.pair h3 q4
  have q2 : Poly (fun w => ((listParse (piece 2 w)).map List.length, (piece 3 w).length,
      symNat (piece 4 w), matParse (piece 5 w), vecParse (peel 6 w))) := Poly.pair h2 q3
  have q1 : Poly (fun w => ((piece 1 w).length, (listParse (piece 2 w)).map List.length,
      (piece 3 w).length, symNat (piece 4 w), matParse (piece 5 w), vecParse (peel 6 w))) :=
    Poly.pair h1 q2
  exact Poly.pair h0 q1
theorem peel_frame (i : ℕ) (u v : List Sym) : peel (i + 1) (frame u ++ v) = peel i v := by
  induction i with
  | zero => simp [peel, unframe_frame]
  | succ i ih => rw [peel, ih, peel]
theorem piece_frame (i : ℕ) (u v : List Sym) : piece (i + 1) (frame u ++ v) = piece i v := by
  rw [piece, peel_frame, piece]
theorem piece_zero_frame (u v : List Sym) : piece 0 (frame u ++ v) = u := by
  simp [piece, peel, unframe_frame]
theorem parseParams_enc (a : Params) : parseParams (encParams a) = paramsData a := by
  set W5 := frame (matL (rowsL (fun i j => (a.H i j : ℚ)))) ++ vecL (List.ofFn (fun i => (a.t i : ℚ)))
  set W4 := frame (encNat a.D) ++ W5
  set W3 := frame (List.replicate a.h 1) ++ W4
  set W2 := frame (encList (fun q => List.replicate q 1) a.p) ++ W3
  set W1 := frame (List.replicate a.r 1) ++ W2
  have he : encParams a = frame (List.replicate a.m 1) ++ W1 := by
    simp only [encParams, W1, W2, W3, W4, W5, List.append_assoc]
    rw [encMat_eq (fun i j => (a.H i j : ℚ) : Matrix (Fin a.r) (Fin a.m) ℚ),
      encVec_eq (fun i => (a.t i : ℚ))]
  have p0 : piece 0 (encParams a) = List.replicate a.m 1 := by rw [he, piece_zero_frame]
  have p1 : piece 1 (encParams a) = List.replicate a.r 1 := by
    rw [he, piece_frame, piece_zero_frame]
  have p2 : piece 2 (encParams a) = encList (fun q => List.replicate q 1) a.p := by
    rw [he, piece_frame, piece_frame, piece_zero_frame]
  have p3 : piece 3 (encParams a) = List.replicate a.h 1 := by
    rw [he, piece_frame, piece_frame, piece_frame, piece_zero_frame]
  have p4 : piece 4 (encParams a) = encNat a.D := by
    rw [he, piece_frame, piece_frame, piece_frame, piece_frame, piece_zero_frame]
  have p5 : piece 5 (encParams a) = matL (rowsL (fun i j => (a.H i j : ℚ))) := by
    rw [he, piece_frame, piece_frame, piece_frame, piece_frame, piece_frame, piece_zero_frame]
  have p6 : peel 6 (encParams a) = vecL (List.ofFn (fun i => (a.t i : ℚ))) := by
    rw [he, peel_frame, peel_frame, peel_frame, peel_frame, peel_frame, peel_frame]; rfl
  have hp : (listParse (encList (fun q => List.replicate q (1 : Sym)) a.p)).map List.length = a.p := by
    rw [listParse_encList, List.map_map]
    have : (List.length ∘ fun q => List.replicate q (1 : Sym)) = id := by
      funext q; simp
    rw [this, List.map_id]
  rw [parseParams, p0, p1, p2, p3, p4, p5, p6, hp, List.length_replicate, List.length_replicate,
    List.length_replicate, symNat_encNat, matParse_matL, vecParse_vecL]
  rfl
theorem params_poly : Poly (fun c : Coded encParams => paramsData c.val) := by
  have h := Poly.comp parseParams_poly (coded_val_poly encParams)
  have he : (fun c : Coded encParams => parseParams (encParams c.val)) =
      fun c => paramsData c.val := by
    funext c; exact parseParams_enc c.val
  rw [← he]; exact h
end ChvatalOneHard398.SAT.Codec


