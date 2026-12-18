-- Prove2me | Definitions.hex_ff.hex_41.Def_CoupledMinMaxHardness_RedCodec
-- name    : CoupledMinMaxHardness_RedCodec
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:42.122792+00:00
-- url     : https://prove2.me/theorems/ff41bea6-0a8e-5c6c-8579-f7de03262784
-- title:
--   Polynomial-time codec for min-max hardness instance codes
-- statement:
--   Polynomial-time printers and parsers for the binary codes used by the problems of *Improved Hardness Results for Min-Max Optimization with Coupled Constraints*.
--
--   The instances of these problems are written as self-delimiting bit strings: a natural number $n$ is coded by its binary digits, each preceded by a $1$ and followed by a final $0$; an integer by a sign bit and the code of $|z|$; a rational $q$ in lowest terms by the codes of its numerator and denominator; a list by its length followed by the codes of its entries; vectors, matrices, constraint pieces $(B,b_1,b_2,c)$, gates and algebraic circuits are built from these. This library provides:
--
--   1. **Parsers.** For each code, functions reading the value at the start of a word and the remainder of the word, with correctness lemmas of the form $\mathrm{val}(\mathrm{enc}(a)\,\|\,r)=a$ and $\mathrm{rest}(\mathrm{enc}(a)\,\|\,r)=r$; in particular a parser of LinearVI instances $(d, D, c)$ and of answer vectors and pairs of vectors.
--   2. **Printers.** Polynomial-time computability, in the multi-tape Turing machine model, of every code from the standard encodings (binary naturals, rationals as numerator/denominator pairs, lists), including codes of gates and circuits given as lists of tuples $(\mathrm{tag}, q, a, b)$.
--   3. **Prefix-freeness and injectivity.** Every code is a prefix code: $\mathrm{enc}(a)\,\|\,r=\mathrm{enc}(b)\,\|\,r'$ implies $a=b$ and $r=r'$. Consequently the codes of LinearVI, LocalMinMax, GDAFixedPoint and QuasiVI instances are injective.
--
--   These facts are the bookkeeping needed to show that maps between encoded instances and between encoded answers are polynomial-time computable, i.e. to establish polynomial-time reductions between the search problems.
--
--   **Formalization Note** Polynomial time is the predicate `ComputableInPolyTime` of complexitylib; rationals are carried in the encoding `Encoding.encRat` of the Background library, so its certified rational arithmetic applies to parsed data.
-- source:
--   Bernasconi, Castiglioni, Celli, Farina, Improved Hardness Results for Min-Max Optimization with Coupled Constraints, arXiv:2411.03248v3, Appendix A (p. 24, Turing model and encodings)

import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_62.hex_00.Def_CoupledMinMaxHardness_Problems

/-!
# Polynomial-time printers and parsers for the CoupledMinMaxHardness binary codes

Parsers, printers, prefix-freeness and injectivity for the codes `encNat`, `encInt`, `encRat`,
`encList`, `encVec`, `encMat`, `encPiece`, `encGate`, `encCircuit` and the instance codes of
`CoupledMinMaxHardness` (Bernasconi, Castiglioni, Celli, Farina, arXiv:2411.03248v3, Appendix A).
Polynomial-time certificates use the calculus of complexitylib; rationals are carried in the
encoding `Encoding.encRat` of `BuhaiPapers.Background`, whose arithmetic is certified there.
-/

set_option autoImplicit false

namespace CoupledMinMaxHardness.Codec
open Turing.MultiTapeTM

/-! ### Parsers of naturals, integers, rationals -/

theorem encNat_eq_frame (n : ℕ) : encNat n = frame n.bits := rfl

/-- Value of the leading `encNat` code. -/
def natV (w : List Bool) : ℕ := ofBits (unframe w)
/-- What follows the leading `encNat` code. -/
def natR (w : List Bool) : List Bool := dropFrame w

theorem natV_spec (n : ℕ) (r : List Bool) : natV (encNat n ++ r) = n := by
  simp only [natV, encNat_eq_frame, unframe_frame_append]
  exact LinearChoresCLS.Codec.ofBits_bits n

theorem natR_spec (n : ℕ) (r : List Bool) : natR (encNat n ++ r) = r := by
  simp only [natR, encNat_eq_frame, dropFrame_frame_append]

/-- Value of the leading `encInt` code. -/
def intV (w : List Bool) : ℤ := if w.headD false then -((natV w.tail : ℕ) : ℤ) else (natV w.tail : ℤ)
/-- What follows the leading `encInt` code. -/
def intR (w : List Bool) : List Bool := natR w.tail

theorem intV_spec (z : ℤ) (r : List Bool) : intV (encInt z ++ r) = z := by
  simp only [intV, encInt, List.cons_append, List.headD_cons, List.tail_cons, natV_spec]
  by_cases h : z < 0
  · simp only [h, decide_true, if_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; omega

theorem intR_spec (z : ℤ) (r : List Bool) : intR (encInt z ++ r) = r := by
  simp only [intR, encInt, List.cons_append, List.tail_cons, natR_spec]

/-- Value of the leading `encRat` code. -/
def ratV (w : List Bool) : ℚ :=
  if w.headD false then -((natV w.tail : ℚ) / (natV (intR w) : ℚ))
  else (natV w.tail : ℚ) / (natV (intR w) : ℚ)
/-- What follows the leading `encRat` code. -/
def ratR (w : List Bool) : List Bool := natR (intR w)

theorem ratV_spec (q : ℚ) (r : List Bool) : ratV (encRat q ++ r) = q := by
  unfold ratV intR
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.headD_cons,
    List.tail_cons, natV_spec, natR_spec]
  by_cases h : q.num < 0
  · simp only [h, decide_true, if_true]
    have : ((q.num.natAbs : ℕ) : ℚ) = -(q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = -q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by
        rw [Int.cast_natCast], h2]
      push_cast; ring
    rw [this, neg_div, neg_neg, Rat.num_div_den]
  · simp only [h, decide_false]
    have : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
      have h2 : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
      rw [show ((q.num.natAbs : ℕ) : ℚ) = (((q.num.natAbs : ℕ) : ℤ) : ℚ) by
        rw [Int.cast_natCast], h2]
    simp only [Bool.false_eq_true, if_false]
    rw [this, Rat.num_div_den]

theorem ratR_spec (q : ℚ) (r : List Bool) : ratR (encRat q ++ r) = r := by
  unfold ratR intR
  simp only [encRat, encInt, List.append_assoc, List.cons_append, List.tail_cons, natR_spec]

theorem natR_le (w : List Bool) : (natR w).length ≤ w.length := length_dropFrame_le w
theorem intR_le (w : List Bool) : (intR w).length ≤ w.length := by
  unfold intR; exact (natR_le _).trans (by simp)
theorem ratR_le (w : List Bool) : (ratR w).length ≤ w.length := by
  unfold ratR; exact (natR_le _).trans (intR_le _)

theorem encNat_ne (n : ℕ) : encNat n ≠ [] := by simp [encNat]
theorem encRat_ne (q : ℚ) : encRat q ≠ [] := by simp [encRat, encInt]
theorem encList_ne {α : Type} (f : α → List Bool) (l : List α) : encList f l ≠ [] := by
  simp [encList, encNat]

/-! ### Lists -/

/-- Parse an `encList` code with an item parser `val`/`rest`: the items and what follows. The
number of items read is capped by the length of the remaining word. -/
def listC {β : Type} (val : List Bool → β) (rest : List Bool → List Bool) (u : List Bool) :
    List β × List Bool :=
  LinearChoresCLS.Codec.parseN val rest (min (natR u).length (natV u)) (natR u)

theorem length_le_sum {β : Type} (enc : β → List Bool) (hne : ∀ b, enc b ≠ []) (l : List β) :
    l.length ≤ (l.flatMap enc).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := List.length_pos_of_ne_nil (hne b); omega

theorem listC_spec {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (enc : β → List Bool) (hne : ∀ b, enc b ≠ [])
    (hval : ∀ b r, val (enc b ++ r) = b) (hrest : ∀ b r, rest (enc b ++ r) = r)
    (xs : List β) (r : List Bool) :
    listC val rest (encList enc xs ++ r) = (xs, r) := by
  unfold listC
  simp only [encList, List.append_assoc, natR_spec, natV_spec]
  have hlen : xs.length ≤ (xs.flatMap enc ++ r).length := by
    rw [List.length_append]; have := length_le_sum enc hne xs; omega
  rw [min_eq_right hlen]
  unfold LinearChoresCLS.Codec.parseN
  rw [LinearChoresCLS.Codec.parseN_spec val rest enc hval hrest xs [] r]; simp

theorem listC_le {β : Type} (val : List Bool → β) (rest : List Bool → List Bool)
    (hshrink : ∀ w, (rest w).length ≤ w.length) (w : List Bool) :
    (listC val rest w).2.length ≤ w.length :=
  (LinearChoresCLS.Codec.parseN_rest_le _ _ hshrink _ _).trans (natR_le _)

/-- Parse a vector (list) of rationals. -/
def vecP : List Bool → List ℚ × List Bool := listC ratV ratR

/-- The vector of rationals coded at the start of a word. -/
def parseVecL (w : List Bool) : List ℚ := (vecP w).1

/-- Code of a list of rationals (`encVec` on lists). -/
def encVecL (l : List ℚ) : List Bool := encList encRat l

theorem encVec_eq {d : ℕ} (z : Fin d → ℚ) : encVec z = encVecL (List.ofFn z) := rfl

theorem vecP_spec (l : List ℚ) (r : List Bool) : vecP (encVecL l ++ r) = (l, r) :=
  listC_spec ratV ratR _ encRat_ne ratV_spec ratR_spec l r

theorem parseVecL_enc {d : ℕ} (z : Fin d → ℚ) (r : List Bool) :
    parseVecL (encVec z ++ r) = List.ofFn z := by
  simp [parseVecL, encVec_eq, vecP_spec]

theorem parseVecL_enc' {d : ℕ} (z : Fin d → ℚ) : parseVecL (encVec z) = List.ofFn z := by
  simpa using parseVecL_enc z []

theorem vecP_le (w : List Bool) : (vecP w).2.length ≤ w.length := listC_le _ _ ratR_le w

theorem flatMap_map' {α β γ : Type} (f : α → β) (g : β → List γ) (l : List α) :
    (l.map f).flatMap g = l.flatMap (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Code of a matrix given as its list of rows. -/
def encMatL (rows : List (List ℚ)) : List Bool := encList encVecL rows

/-- The rows of a matrix. -/
def rowsL {m n : ℕ} (M : Fin m → Fin n → ℚ) : List (List ℚ) := List.ofFn fun i => List.ofFn (M i)

theorem encMat_eq {m n : ℕ} (M : Fin m → Fin n → ℚ) : encMat M = encMatL (rowsL M) := by
  simp only [encMat, encMatL, rowsL, encList, List.length_ofFn, encVec_eq]
  congr 1
  have : (List.ofFn fun i => List.ofFn (M i)) = (List.ofFn M).map List.ofFn := by
    rw [List.map_ofFn]; rfl
  rw [this, flatMap_map']

/-- Parse a matrix as a list of rows. -/
def rowsP : List Bool → List (List ℚ) × List Bool :=
  listC (fun u => (vecP u).1) (fun u => (vecP u).2)

theorem rowsP_spec (rows : List (List ℚ)) (r : List Bool) :
    rowsP (encMatL rows ++ r) = (rows, r) :=
  listC_spec _ _ encVecL (fun l => encList_ne _ _) (fun b r => by simp [vecP_spec])
    (fun b r => by simp [vecP_spec]) rows r

theorem rowsP_le (w : List Bool) : (rowsP w).2.length ≤ w.length := listC_le _ _ vecP_le w

/-- A pair of vectors coded one after the other (`encVec x ++ encVec y`). -/
def pairP (w : List Bool) : List ℚ × List ℚ := ((vecP w).1, (vecP (vecP w).2).1)

theorem pairP_spec {d : ℕ} (x y : Fin d → ℚ) (r : List Bool) :
    pairP (encVec x ++ encVec y ++ r) = (List.ofFn x, List.ofFn y) := by
  simp [pairP, encVec_eq, vecP_spec]

theorem pairP_ans {d : ℕ} (x y : Fin d → ℚ) :
    pairP (encAnsPair (some (x, y))).tail = (List.ofFn x, List.ofFn y) := by
  simpa [encAnsPair] using pairP_spec x y []

/-! ### LinVI instances -/

/-- Parse a LinVI instance: the dimension (capped by the input length), the rows of `D`, and `c`. -/
def parseLinVI (w : List Bool) : ℕ × List (List ℚ) × List ℚ :=
  (min w.length (natV w), (rowsP (natR w)).1, (vecP (rowsP (natR w)).2).1)

theorem linVI_d_le (I : LinVIInst) : I.d ≤ I.enc.length := by
  have h1 := length_le_sum (fun r : Fin I.d → ℚ => encVec r) (fun _ => encList_ne _ _)
    (List.ofFn I.D)
  simp only [List.length_ofFn] at h1
  simp only [LinVIInst.enc, encMat, encList, List.length_append, List.length_ofFn]
  omega

theorem parseLinVI_enc (I : LinVIInst) (r : List Bool) :
    parseLinVI (I.enc ++ r) = (I.d, rowsL I.D, List.ofFn I.c) := by
  have hd := linVI_d_le I
  simp only [parseLinVI, LinVIInst.enc, List.append_assoc, natV_spec, natR_spec, encMat_eq,
    rowsP_spec, encVec_eq, vecP_spec]
  simp only [LinVIInst.enc, List.length_append, encMat_eq, encVec_eq] at hd
  congr 1
  simp only [List.length_append]; omega

/-! ### Prefix codes and injectivity -/

/-- `f` is a prefix code: a code followed by anything determines the coded value and the rest. -/
def PrefixCode {α : Type} (f : α → List Bool) : Prop :=
  ∀ (a b : α) (r r' : List Bool), f a ++ r = f b ++ r' → a = b ∧ r = r'

theorem PrefixCode.injective {α : Type} {f : α → List Bool} (h : PrefixCode f) :
    Function.Injective f :=
  fun a b hab => (h a b [] [] (by simpa using hab)).1

theorem PrefixCode.of_parser {α : Type} {f : α → List Bool} (val : List Bool → α)
    (rest : List Bool → List Bool) (hv : ∀ a r, val (f a ++ r) = a)
    (hr : ∀ a r, rest (f a ++ r) = r) : PrefixCode f :=
  fun a b r r' h => ⟨by rw [← hv a r, h, hv], by rw [← hr a r, h, hr]⟩

theorem encNat_prefix : PrefixCode encNat := .of_parser natV natR natV_spec natR_spec
theorem encInt_prefix : PrefixCode encInt := .of_parser intV intR intV_spec intR_spec
theorem encRat_prefix : PrefixCode encRat := .of_parser ratV ratR ratV_spec ratR_spec

theorem flatMap_prefix {α : Type} {f : α → List Bool} (hf : PrefixCode f) :
    ∀ (a b : List α) (r r' : List Bool), a.length = b.length →
      a.flatMap f ++ r = b.flatMap f ++ r' → a = b ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: a, y :: b, r, r', hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h1⟩ := hf x y _ _ h
    obtain ⟨rfl, h2⟩ := flatMap_prefix hf a b r r' (by simpa using hl) h1
    exact ⟨rfl, h2⟩

theorem encList_prefix {α : Type} {f : α → List Bool} (hf : PrefixCode f) :
    PrefixCode (encList f) := by
  intro a b r r' h
  simp only [encList, List.append_assoc] at h
  obtain ⟨hl, h⟩ := encNat_prefix a.length b.length _ _ h
  exact flatMap_prefix hf a b r r' hl h

theorem PrefixCode.comp_inj {α β : Type} {f : α → List Bool} (hf : PrefixCode f) {g : β → α}
    (hg : Function.Injective g) : PrefixCode (fun b => f (g b)) :=
  fun a b r r' h => ⟨hg (hf _ _ _ _ h).1, (hf _ _ _ _ h).2⟩

theorem encVec_prefix (d : ℕ) : PrefixCode (fun v : Fin d → ℚ => encVec v) := by
  intro a b r r' h
  obtain ⟨h1, h2⟩ := encList_prefix encRat_prefix (List.ofFn a) (List.ofFn b) r r' h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem encMat_prefix (m n : ℕ) : PrefixCode (fun M : Fin m → Fin n → ℚ => encMat M) := by
  intro a b r r' h
  obtain ⟨h1, h2⟩ := encList_prefix (encVec_prefix n) (List.ofFn a) (List.ofFn b) r r' h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem encVec_injective (d : ℕ) : Function.Injective (fun v : Fin d → ℚ => encVec v) :=
  (encVec_prefix d).injective

theorem encPiece_prefix (d : ℕ) : PrefixCode (fun h : RPiece d => encPiece h) := by
  rintro ⟨B, b1, b2, c⟩ ⟨B', b1', b2', c'⟩ r r' h
  simp only [encPiece, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encMat_prefix d d B B' _ _ h
  obtain ⟨rfl, h2⟩ := encVec_prefix d b1 b1' _ _ h1
  obtain ⟨rfl, h3⟩ := encVec_prefix d b2 b2' _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix c c' _ _ h3
  exact ⟨rfl, h4⟩

/-- Parse a gate (any tag `≥ 5` reads as `scale`). -/
def gateV (w : List Bool) : Gate :=
  match natV w with
  | 0 => .input (natV (natR w))
  | 1 => .const (ratV (natR w))
  | 2 => .add (natV (natR w)) (natV (natR (natR w)))
  | 3 => .mul (natV (natR w)) (natV (natR (natR w)))
  | 4 => .max (natV (natR w)) (natV (natR (natR w)))
  | _ => .scale (ratV (natR w)) (natV (ratR (natR w)))

/-- What follows a gate code. -/
def gateR (w : List Bool) : List Bool :=
  match natV w with
  | 0 => natR (natR w)
  | 1 => ratR (natR w)
  | 2 => natR (natR (natR w))
  | 3 => natR (natR (natR w))
  | 4 => natR (natR (natR w))
  | _ => natR (ratR (natR w))

theorem gateV_spec (g : Gate) (r : List Bool) : gateV (encGate g ++ r) = g := by
  cases g <;> simp [gateV, encGate, List.append_assoc, natV_spec, natR_spec, ratV_spec,
    ratR_spec]

theorem gateR_spec (g : Gate) (r : List Bool) : gateR (encGate g ++ r) = r := by
  cases g <;> simp [gateR, encGate, List.append_assoc, natV_spec, natR_spec, ratV_spec,
    ratR_spec]

theorem encGate_prefix : PrefixCode encGate := .of_parser gateV gateR gateV_spec gateR_spec

theorem encGate_ne (g : Gate) : encGate g ≠ [] := by
  cases g <;> simp [encGate, encNat]

theorem encCircuit_prefix : PrefixCode encCircuit := by
  rintro ⟨g, o⟩ ⟨g', o'⟩ r r' h
  simp only [encCircuit, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encList_prefix encGate_prefix g g' _ _ h
  obtain ⟨rfl, h2⟩ := encList_prefix encNat_prefix o o' _ _ h1
  exact ⟨rfl, h2⟩

theorem mmcore_prefix : PrefixCode MMCore.enc := by
  rintro ⟨d, f, gr, g1, g2⟩ ⟨d', f', gr', g1', g2'⟩ r r' h
  simp only [MMCore.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encCircuit_prefix f f' _ _ h1
  obtain ⟨rfl, h3⟩ := encCircuit_prefix gr gr' _ _ h2
  obtain ⟨rfl, h4⟩ := encList_prefix (encPiece_prefix d) g1 g1' _ _ h3
  obtain ⟨rfl, h5⟩ := encList_prefix (encPiece_prefix d) g2 g2' _ _ h4
  exact ⟨rfl, h5⟩

theorem linVIInst_prefix : PrefixCode LinVIInst.enc := by
  rintro ⟨d, D, c⟩ ⟨d', D', c'⟩ r r' h
  simp only [LinVIInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encMat_prefix d d D D' _ _ h1
  obtain ⟨rfl, h3⟩ := encVec_prefix d c c' _ _ h2
  exact ⟨rfl, h3⟩

theorem lmmInst_prefix : PrefixCode LMMInst.enc := by
  rintro ⟨c, a1, a2, a3, a4, a5⟩ ⟨c', b1, b2, b3, b4, b5⟩ r r' h
  simp only [LMMInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := mmcore_prefix c c' _ _ h
  obtain ⟨rfl, h2⟩ := encRat_prefix a1 b1 _ _ h1
  obtain ⟨rfl, h3⟩ := encRat_prefix a2 b2 _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix a3 b3 _ _ h3
  obtain ⟨rfl, h5⟩ := encRat_prefix a4 b4 _ _ h4
  obtain ⟨rfl, h6⟩ := encRat_prefix a5 b5 _ _ h5
  exact ⟨rfl, h6⟩

theorem gdaInst_prefix : PrefixCode GDAInst.enc := by
  rintro ⟨c, a1, a2, a3, a4⟩ ⟨c', b1, b2, b3, b4⟩ r r' h
  simp only [GDAInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := mmcore_prefix c c' _ _ h
  obtain ⟨rfl, h2⟩ := encRat_prefix a1 b1 _ _ h1
  obtain ⟨rfl, h3⟩ := encRat_prefix a2 b2 _ _ h2
  obtain ⟨rfl, h4⟩ := encRat_prefix a3 b3 _ _ h3
  obtain ⟨rfl, h5⟩ := encRat_prefix a4 b4 _ _ h4
  exact ⟨rfl, h5⟩

theorem qviInst_prefix : PrefixCode QVIInst.enc := by
  rintro ⟨d, n, F, A, b, a1, a2, a3, a4⟩ ⟨d', n', F', A', b', b1, b2, b3, b4⟩ r r' h
  simp only [QVIInst.enc, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encNat_prefix d d' _ _ h
  obtain ⟨rfl, h2⟩ := encNat_prefix n n' _ _ h1
  obtain ⟨rfl, h3⟩ := encCircuit_prefix F F' _ _ h2
  obtain ⟨rfl, h4⟩ := encCircuit_prefix A A' _ _ h3
  obtain ⟨rfl, h5⟩ := encCircuit_prefix b b' _ _ h4
  obtain ⟨rfl, h6⟩ := encRat_prefix a1 b1 _ _ h5
  obtain ⟨rfl, h7⟩ := encRat_prefix a2 b2 _ _ h6
  obtain ⟨rfl, h8⟩ := encRat_prefix a3 b3 _ _ h7
  obtain ⟨rfl, h9⟩ := encRat_prefix a4 b4 _ _ h8
  exact ⟨rfl, h9⟩

theorem linVIInst_enc_injective : Function.Injective LinVIInst.enc := linVIInst_prefix.injective
theorem lmmInst_enc_injective : Function.Injective LMMInst.enc := lmmInst_prefix.injective
theorem gdaInst_enc_injective : Function.Injective GDAInst.enc := gdaInst_prefix.injective
theorem qviInst_enc_injective : Function.Injective QVIInst.enc := qviInst_prefix.injective
theorem mmcore_enc_injective : Function.Injective MMCore.enc := mmcore_prefix.injective
theorem encCircuit_injective : Function.Injective encCircuit := encCircuit_prefix.injective

/-- The two vectors of a pair answer are determined by its code. -/
theorem encAnsPair_some_inj {d : ℕ} {x y x' y' : Fin d → ℚ}
    (h : encAnsPair (some (x, y)) = encAnsPair (some (x', y'))) : x = x' ∧ y = y' := by
  simp only [encAnsPair, List.cons.injEq, true_and] at h
  have h' : encVec x ++ (encVec y ++ []) = encVec x' ++ (encVec y' ++ []) := by simpa using h
  obtain ⟨rfl, h2⟩ := encVec_prefix d x x' _ _ h'
  obtain ⟨rfl, -⟩ := encVec_prefix d y y' _ _ h2
  exact ⟨rfl, rfl⟩

theorem encAnsPair_some_ne_none {d : ℕ} (p : (Fin d → ℚ) × (Fin d → ℚ)) :
    encAnsPair (some p) ≠ encAnsPair (d := d) none := by
  simp [encAnsPair]

/-! ### Printers (polynomial time) -/

theorem encNat_tidy :
    ComputableTidilyInPolyTime CoupledMinMaxHardness.encNat Turing.MultiTapeTM.encNat encBits :=
  ComputableTidilyInPolyTime.of_linear (ComputableTidilyInLinearTimeAndSpace.of_frame fun _ => rfl)

theorem encNat_poly :
    ComputableInPolyTime CoupledMinMaxHardness.encNat Turing.MultiTapeTM.encNat encBits :=
  .of_tidy encNat_tidy

/-- `encNat` of a unary natural. -/
theorem encNat_poly_unary : ComputableInPolyTime CoupledMinMaxHardness.encNat encUnary encBits :=
  .of_tidy (encNat_tidy.comp ComputableTidilyInPolyTime.unary_to_binary)

theorem encInt_tidy : ComputableTidilyInPolyTime CoupledMinMaxHardness.encInt encIntBin encBits := by
  unfold CoupledMinMaxHardness.encInt
  exact ComputableTidilyInPolyTime.bitsCons ComputableTidilyInPolyTime.intBin_isNeg
    (encNat_tidy.comp ComputableTidilyInPolyTime.intBin_natAbs)

theorem encInt_poly : ComputableInPolyTime CoupledMinMaxHardness.encInt encIntBin encBits :=
  .of_tidy encInt_tidy

theorem encRat_tidy :
    ComputableTidilyInPolyTime CoupledMinMaxHardness.encRat Encoding.encRat encBits := by
  unfold CoupledMinMaxHardness.encRat
  exact ComputableTidilyInPolyTime.bitsAppend
    (encInt_tidy.comp (ComputableInPolyTime.rat_num' ComputableInPolyTime.id').tidy)
    (encNat_tidy.comp (ComputableInPolyTime.rat_den' ComputableInPolyTime.id').tidy)

theorem encRat_poly : ComputableInPolyTime CoupledMinMaxHardness.encRat Encoding.encRat encBits :=
  .of_tidy encRat_tidy

/-- Lifting an item printer to the `encList` printer. -/
theorem encList_tidy {α : Type} {encA : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (CoupledMinMaxHardness.encList f) (Turing.MultiTapeTM.encList encA)
      encBits := by
  unfold CoupledMinMaxHardness.encList
  exact ComputableTidilyInPolyTime.bitsAppend
    (encNat_tidy.comp (ComputableTidilyInPolyTime.unary_to_binary.comp
      (ComputableTidilyInPolyTime.length_list encA)))
    (ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id'
      (hf.comp (ComputableTidilyInPolyTime.snd _ _)))

theorem encList_poly {α : Type} {encA : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f encA encBits) :
    ComputableInPolyTime (CoupledMinMaxHardness.encList f) (Turing.MultiTapeTM.encList encA)
      encBits :=
  .of_tidy (encList_tidy hf.tidy)

theorem encVecL_tidy :
    ComputableTidilyInPolyTime encVecL (Turing.MultiTapeTM.encList Encoding.encRat) encBits :=
  encList_tidy encRat_tidy

theorem encVecL_poly :
    ComputableInPolyTime encVecL (Turing.MultiTapeTM.encList Encoding.encRat) encBits :=
  .of_tidy encVecL_tidy

theorem encMatL_tidy : ComputableTidilyInPolyTime encMatL
    (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat)) encBits :=
  encList_tidy encVecL_tidy

theorem encMatL_poly : ComputableInPolyTime encMatL
    (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat)) encBits :=
  .of_tidy encMatL_tidy

/-- A piece `(B, b1, b2, c)` at list level: rows of `B`, entries of `b1`, `b2`, and `c`. -/
abbrev PieceL := List (List ℚ) × List ℚ × List ℚ × ℚ

/-- The encoding of list-level pieces. -/
def pieceE : PieceL ↪ List Bool :=
  encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat))
    (encPair (Turing.MultiTapeTM.encList Encoding.encRat)
      (encPair (Turing.MultiTapeTM.encList Encoding.encRat) Encoding.encRat))

/-- Code of a list-level piece (`encPiece`). -/
def encPieceL (p : PieceL) : List Bool :=
  encMatL p.1 ++ encVecL p.2.1 ++ encVecL p.2.2.1 ++ encRat p.2.2.2

/-- The list-level form of a piece. -/
def pieceL {d : ℕ} (h : RPiece d) : PieceL := (rowsL h.B, List.ofFn h.b1, List.ofFn h.b2, h.c)

theorem encPiece_eq {d : ℕ} (h : RPiece d) : encPiece h = encPieceL (pieceL h) := by
  simp only [encPiece, encPieceL, pieceL, encMat_eq, encVec_eq]

theorem encPieceL_tidy : ComputableTidilyInPolyTime encPieceL pieceE encBits := by
  unfold encPieceL pieceE
  refine ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend
    (ComputableTidilyInPolyTime.bitsAppend (encMatL_tidy.comp (ComputableTidilyInPolyTime.fst _ _))
      (encVecL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp
        (ComputableTidilyInPolyTime.snd _ _))))
    (encVecL_tidy.comp ((ComputableTidilyInPolyTime.fst _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _)))))
    (encRat_tidy.comp ((ComputableTidilyInPolyTime.snd _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))))

theorem encPieceL_poly : ComputableInPolyTime encPieceL pieceE encBits := .of_tidy encPieceL_tidy

theorem encList_piece_eq {d : ℕ} (l : List (RPiece d)) :
    encList encPiece l = encList encPieceL (l.map pieceL) := by
  simp only [encList, List.length_map, flatMap_map']
  congr 2
  funext h
  exact encPiece_eq h

/-- Concatenation of two polynomial-time words. -/
theorem append_poly {γ : Type} {encG : γ ↪ List Bool} {f g : γ → List Bool}
    (hf : ComputableInPolyTime f encG encBits) (hg : ComputableInPolyTime g encG encBits) :
    ComputableInPolyTime (fun x => f x ++ g x) encG encBits :=
  .of_tidy (ComputableTidilyInPolyTime.bitsAppend hf.tidy hg.tidy)

/-- Prepending a polynomial-time bit. -/
theorem cons_poly {γ : Type} {encG : γ ↪ List Bool} {b : γ → Bool} {g : γ → List Bool}
    (hb : ComputableInPolyTime b encG encBool) (hg : ComputableInPolyTime g encG encBits) :
    ComputableInPolyTime (fun x => b x :: g x) encG encBits :=
  .of_tidy (ComputableTidilyInPolyTime.bitsCons hb.tidy hg.tidy)

/-- A constant word. -/
theorem const_poly {γ : Type} {encG : γ ↪ List Bool} (w : List Bool) :
    ComputableInPolyTime (fun _ : γ => w) encG encBits :=
  .of_tidy (ComputableTidilyInPolyTime.const w)

/-! ### Gates and circuits at list level -/

/-- A gate as a tuple `(tag, q, a, b)`: tag `0` input `a`, `1` constant `q`, `2`/`3`/`4`
addition/multiplication/maximum of `a`, `b`, and any other tag scaling `a` by `q`. -/
abbrev GateT := ℕ × ℚ × ℕ × ℕ

/-- Encoding of gate tuples. -/
def gateE : GateT ↪ List Bool :=
  encPair Turing.MultiTapeTM.encNat
    (encPair Encoding.encRat (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))

/-- The gate of a tuple. -/
def gateOf (t : GateT) : Gate :=
  match t.1 with
  | 0 => .input t.2.2.1
  | 1 => .const t.2.1
  | 2 => .add t.2.2.1 t.2.2.2
  | 3 => .mul t.2.2.1 t.2.2.2
  | 4 => .max t.2.2.1 t.2.2.2
  | _ => .scale t.2.1 t.2.2.1

/-- The tuple of a gate. -/
def toT : Gate → GateT
  | .input i => (0, 0, i, 0)
  | .const q => (1, q, 0, 0)
  | .add a b => (2, 0, a, b)
  | .mul a b => (3, 0, a, b)
  | .max a b => (4, 0, a, b)
  | .scale q a => (5, q, a, 0)

theorem gateOf_toT (g : Gate) : gateOf (toT g) = g := by cases g <;> rfl

/-- Code of a gate tuple (`encGate ∘ gateOf`). -/
def encGateL (t : GateT) : List Bool :=
  if t.1 = 0 then encNat 0 ++ encNat t.2.2.1
  else if t.1 = 1 then encNat 1 ++ encRat t.2.1
  else if t.1 = 2 then encNat 2 ++ encNat t.2.2.1 ++ encNat t.2.2.2
  else if t.1 = 3 then encNat 3 ++ encNat t.2.2.1 ++ encNat t.2.2.2
  else if t.1 = 4 then encNat 4 ++ encNat t.2.2.1 ++ encNat t.2.2.2
  else encNat 5 ++ encRat t.2.1 ++ encNat t.2.2.1

theorem encGate_gateOf (t : GateT) : encGate (gateOf t) = encGateL t := by
  obtain ⟨k, q, a, b⟩ := t
  rcases k with _ | _ | _ | _ | _ | k <;> simp [gateOf, encGateL, encGate]

theorem encGateL_tidy : ComputableTidilyInPolyTime encGateL gateE encBits := by
  unfold encGateL gateE
  have h1 : ComputableTidilyInPolyTime (fun t : GateT => t.1) gateE Turing.MultiTapeTM.encNat :=
    ComputableTidilyInPolyTime.fst _ _
  have hq : ComputableTidilyInPolyTime (fun t : GateT => t.2.1) gateE Encoding.encRat :=
    (ComputableTidilyInPolyTime.fst _ _).comp (ComputableTidilyInPolyTime.snd _ _)
  have ha : ComputableTidilyInPolyTime (fun t : GateT => t.2.2.1) gateE
      Turing.MultiTapeTM.encNat :=
    (ComputableTidilyInPolyTime.fst _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))
  have hb : ComputableTidilyInPolyTime (fun t : GateT => t.2.2.2) gateE
      Turing.MultiTapeTM.encNat :=
    (ComputableTidilyInPolyTime.snd _ _).comp
      ((ComputableTidilyInPolyTime.snd _ _).comp (ComputableTidilyInPolyTime.snd _ _))
  have hc : ∀ k : ℕ, ComputableTidilyInPolyTime (fun t : GateT => decide (t.1 = k)) gateE
      encBool := fun k => ComputableTidilyInPolyTime.decide_eq' h1 (ComputableTidilyInPolyTime.const k)
  have hn : ∀ k : ℕ, ComputableTidilyInPolyTime (fun _ : GateT => encNat k) gateE encBits :=
    fun k => ComputableTidilyInPolyTime.const _
  have hA := encNat_tidy.comp ha
  have hB := encNat_tidy.comp hb
  have hQ := encRat_tidy.comp hq
  exact ComputableTidilyInPolyTime.ite_decide (hc 0)
    (ComputableTidilyInPolyTime.bitsAppend (hn 0) hA)
    (ComputableTidilyInPolyTime.ite_decide (hc 1)
      (ComputableTidilyInPolyTime.bitsAppend (hn 1) hQ)
      (ComputableTidilyInPolyTime.ite_decide (hc 2)
        (ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend (hn 2) hA) hB)
        (ComputableTidilyInPolyTime.ite_decide (hc 3)
          (ComputableTidilyInPolyTime.bitsAppend
            (ComputableTidilyInPolyTime.bitsAppend (hn 3) hA) hB)
          (ComputableTidilyInPolyTime.ite_decide (hc 4)
            (ComputableTidilyInPolyTime.bitsAppend
              (ComputableTidilyInPolyTime.bitsAppend (hn 4) hA) hB)
            (ComputableTidilyInPolyTime.bitsAppend
              (ComputableTidilyInPolyTime.bitsAppend (hn 5) hQ) hA)))))

theorem encGateL_poly : ComputableInPolyTime encGateL gateE encBits := .of_tidy encGateL_tidy

/-- A circuit at list level: gate tuples and outputs. -/
abbrev CircL := List GateT × List ℕ

/-- Encoding of list-level circuits. -/
def circE : CircL ↪ List Bool :=
  encPair (Turing.MultiTapeTM.encList gateE) (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)

/-- The circuit of a list-level circuit. -/
def circOf (c : CircL) : ACircuit := ⟨c.1.map gateOf, c.2⟩

/-- The list-level form of a circuit. -/
def circL (C : ACircuit) : CircL := (C.gates.map toT, C.outputs)

theorem circOf_circL (C : ACircuit) : circOf (circL C) = C := by
  obtain ⟨g, o⟩ := C
  simp only [circOf, circL, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id g]
  exact List.map_congr_left (fun x _ => gateOf_toT x)

/-- Code of a list-level circuit (`encCircuit ∘ circOf`). -/
def encCircuitL (c : CircL) : List Bool := encList encGateL c.1 ++ encList encNat c.2

theorem encCircuit_circOf (c : CircL) : encCircuit (circOf c) = encCircuitL c := by
  simp only [encCircuit, circOf, encCircuitL, encList, List.length_map, flatMap_map',
    encGate_gateOf]

theorem encCircuit_eq (C : ACircuit) : encCircuit C = encCircuitL (circL C) := by
  rw [← encCircuit_circOf, circOf_circL]

theorem encCircuitL_tidy : ComputableTidilyInPolyTime encCircuitL circE encBits := by
  unfold encCircuitL circE
  exact ComputableTidilyInPolyTime.bitsAppend
    ((encList_tidy encGateL_tidy).comp (ComputableTidilyInPolyTime.fst _ _))
    ((encList_tidy encNat_tidy).comp (ComputableTidilyInPolyTime.snd _ _))

theorem encCircuitL_poly : ComputableInPolyTime encCircuitL circE encBits :=
  .of_tidy encCircuitL_tidy

/-! ### Parsers (polynomial time) -/

theorem natV_tidy : ComputableTidilyInPolyTime natV encBits Turing.MultiTapeTM.encNat := by
  unfold natV
  exact ComputableTidilyInPolyTime.bitsToNat.comp ComputableTidilyInPolyTime.unframe

theorem natR_tidy : ComputableTidilyInPolyTime natR encBits encBits := by
  unfold natR; exact ComputableTidilyInPolyTime.dropFrame

theorem intR_tidy : ComputableTidilyInPolyTime intR encBits encBits := by
  unfold intR; exact natR_tidy.comp ComputableTidilyInPolyTime.bitsTail

theorem ratR_tidy : ComputableTidilyInPolyTime ratR encBits encBits := by
  unfold ratR; exact natR_tidy.comp intR_tidy

theorem ratV_poly : ComputableInPolyTime ratV encBits Encoding.encRat := by
  unfold ratV
  have ha : ComputableInPolyTime (fun w : List Bool => natV w.tail) encBits
      Turing.MultiTapeTM.encNat :=
    .of_tidy (natV_tidy.comp ComputableTidilyInPolyTime.bitsTail)
  have hd : ComputableInPolyTime (fun w : List Bool => natV (intR w)) encBits
      Turing.MultiTapeTM.encNat := .of_tidy (natV_tidy.comp intR_tidy)
  have hs : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    .of_tidy (ComputableTidilyInPolyTime.headD (encA := encBool) false)
  have hq := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast' ha)
    (ComputableInPolyTime.rat_natCast' hd)
  exact .of_tidy (ComputableTidilyInPolyTime.cond hs.tidy
    (ComputableInPolyTime.rat_neg' hq).tidy hq.tidy)

theorem natV_poly : ComputableInPolyTime natV encBits Turing.MultiTapeTM.encNat := .of_tidy natV_tidy

theorem listC_tidy {β : Type} {encB : β ↪ List Bool} (val : List Bool → β)
    (rest : List Bool → List Bool)
    (hval : ComputableTidilyInPolyTime val encBits encB)
    (hrest : ComputableTidilyInPolyTime rest encBits encBits)
    (hshrink : ∀ w, (rest w).length ≤ w.length) :
    ComputableTidilyInPolyTime (listC val rest) encBits
      (encPair (Turing.MultiTapeTM.encList encB) encBits) := by
  unfold listC
  refine LinearChoresCLS.Codec.parseN_poly val rest hval hrest hshrink ?_ natR_tidy
  exact (ComputableInPolyTime.binary_min_unary'
    (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp natR_tidy)) natV_poly).tidy

theorem vecP_tidy : ComputableTidilyInPolyTime vecP encBits
    (encPair (Turing.MultiTapeTM.encList Encoding.encRat) encBits) :=
  listC_tidy ratV ratR ratV_poly.tidy ratR_tidy ratR_le

theorem parseVecL_poly :
    ComputableInPolyTime parseVecL encBits (Turing.MultiTapeTM.encList Encoding.encRat) :=
  .of_tidy vecP_tidy.fst'

theorem rowsP_tidy : ComputableTidilyInPolyTime rowsP encBits
    (encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat)) encBits) :=
  listC_tidy _ _ vecP_tidy.fst' vecP_tidy.snd' vecP_le

theorem pairP_poly : ComputableInPolyTime pairP encBits
    (encPair (Turing.MultiTapeTM.encList Encoding.encRat)
      (Turing.MultiTapeTM.encList Encoding.encRat)) := by
  unfold pairP
  exact .of_tidy (ComputableTidilyInPolyTime.prod vecP_tidy.fst' (vecP_tidy.fst'.comp vecP_tidy.snd'))

/-- The encoding of the output of `parseLinVI`. -/
def linVIE : ℕ × List (List ℚ) × List ℚ ↪ List Bool :=
  encPair encUnary (encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList Encoding.encRat))
    (Turing.MultiTapeTM.encList Encoding.encRat))

theorem parseLinVI_poly : ComputableInPolyTime parseLinVI encBits linVIE := by
  unfold parseLinVI linVIE
  refine .of_tidy (ComputableTidilyInPolyTime.prod ?_ (ComputableTidilyInPolyTime.prod
    (rowsP_tidy.fst'.comp natR_tidy) (vecP_tidy.fst'.comp (rowsP_tidy.snd'.comp natR_tidy))))
  exact (ComputableInPolyTime.binary_min_unary' ComputableInPolyTime.length_bits natV_poly).tidy

end CoupledMinMaxHardness.Codec


