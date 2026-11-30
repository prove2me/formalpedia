-- Prove2me | Definitions.hex_b8.hex_b6.Def_KarpPapadimitriou_Facial_KPC_Base
-- name    : KarpPapadimitriou_Facial_KPC_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:22.487524+00:00
-- url     : https://prove2.me/theorems/b8b65af9-807d-52a9-89a1-a38bfa337c00
-- title:
--   Karp–Papadimitriou Theorem 1: verifier specification and encoding lemmas
-- statement:
--   Infrastructure for the proof of Karp–Papadimitriou, Theorem 1 ($\mathrm{F}(C)\in\mathrm{NP}$ and small $\Rightarrow$ $D(C)\in\mathrm{coNP}$).
--
--   It defines the polynomial-time checking relation used to certify membership in the complement of the decision problem $D(C)$:
--
--   1. **Certificates.** A certificate for an instance $\langle z,c,k\rangle$ is a nonnegative integer $q$ together with at most $n(z)+1$ rows $(f_i,g_i,p_i,u_i)$, where $\langle z,f_i,g_i\rangle$ is a triple of the facial description $F$, $p_i\in\mathbb N$ is a multiplier, and $u_i$ is an NP witness that $\langle z,f_i,g_i\rangle\in F(C)$. The arithmetic part of the check is
--   $$\sum_i p_i f_i \ \ge\ q\,c \quad\text{(coordinatewise)},\qquad \sum_i p_i g_i \ <\ q\,k .$$
--   2. **Specification of the verifier.** Index-level parsing of the input word (`splitIdx`, `parseIdx`), the block words handed to the three polynomial-time deciders (for $L$, for $\{\langle z,y\rangle : |y|=n(z)\}$, and for the checking relation of $F(C)$), and the final Boolean decision `dSpec`.
--   3. **Codecs.** Finite-state transducers translating between symbol words and Complexitylib bit encodings (`encSyms`, its decoder), the language $\{[\mathtt{true}]\}\in\mathrm P$, and the parsing lemmas (`parseIdx` inverts the code $\langle z,f,g\rangle$).
--   4. **Length bound.** The encoded certificate has length polynomial in the length of the instance code (`MainB.cert_len`).
--
--   **Formalization Note** Everything lives in the namespace `KarpPapadimitriou.Facial.KPC`; Turing machines are Cook's one-tape machines of `CookPvsNP_defs`, connected to Complexitylib multi-tape machines through platform bridge theorems.
-- source:
--   Karp & Papadimitriou, On linear characterizations of combinatorial optimization problems, SIAM J. Comput. 11(4) (1982) 620-632, https://doi.org/10.1137/0211053, Theorem 1 (p. 623 of the journal version; MIT/LCS/TM-154 p. 6)

import Mathlib
import Definitions.hex_64.hex_cb.Def_KarpPapadimitriou_Facial_FacialDescription
import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Theorems.hex_a3.hex_6e.Thm_SetCoverThreshold_SetCover_SCT_mealy_polyTime

section
set_option autoImplicit false

namespace KarpPapadimitriou.Facial.KPC

open CookPvsNP ProjSchedTW.Complexity
open Turing.MultiTapeTM (frame Decoder)

def blocks {α : Type} : List (Option α) → List (List α)
  | [] => [[]]
  | none :: w => [] :: blocks w
  | some a :: w => ((a :: (blocks w).headD []) :: (blocks w).tail)

open Classical in

noncomputable def mapDec {α : Type} (A : Set (List α)) (w : List (Option α)) : List Bool :=
  (blocks w).map (fun b => decide (b ∈ A))

def bIdx : BSym → ℕ
  | .zero => 0
  | .one => 1
  | .minus => 2
  | .sep => 3

def bOf : ℕ → BSym
  | 0 => .zero
  | 1 => .one
  | 2 => .minus
  | _ => .sep

def sIdx : Option (BSym ⊕ Bool) → ℕ
  | none => 0
  | some (.inl b) => 1 + bIdx b
  | some (.inr b) => if b then 6 else 5

def encWY {S T : Type} (w : List S) (y : List T) : List (Option (S ⊕ T)) :=
  w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)

def encSyms {β : Type} (idx : β → ℕ) (l : List β) : List Bool :=
  l.flatMap (fun b => frame (Turing.MultiTapeTM.encNat (idx b)))

def encTripleL (z : List Bool) (fl : List ℤ) (g : ℤ) : List BSym :=
  encBits z ++ (encNat fl.length ++ encInts fl) ++ encInt g

def isW (i : ℕ) : Bool := decide (1 ≤ i ∧ i ≤ 4)

def isY (i : ℕ) : Bool := decide (i = 5 ∨ i = 6)

def splitIdx (l : List ℕ) : Option (List ℕ × List Bool) :=
  if (l.dropWhile isW).headD 1 = 0 ∧ ((l.dropWhile isW).tail.all isY = true) then
    some ((l.takeWhile isW).map (fun i => i - 1), (l.dropWhile isW).tail.map (fun i => decide (i = 6)))
  else none

def splitSep (l : List ℕ) : List (List ℕ) :=
  l.foldr (fun a acc => if a = 3 then [] :: acc else (a :: acc.headD []) :: acc.tail) [[]]

def ofDigits (d : List ℕ) : ℕ := d.foldr (fun a acc => (if a = 1 then 1 else 0) + 2 * acc) 0

def intOfChunk (ch : List ℕ) : ℤ :=
  if ch.headD 0 = 2 then -(ofDigits ch.tail : ℤ) else (ofDigits ch : ℤ)

def looseParse (wi : List ℕ) : List Bool × List ℤ × ℤ :=
  ((((splitSep wi).getD 0 []).map (fun i => decide (i = 1))),
   (((splitSep wi).drop 2).take (ofDigits ((splitSep wi).getD 1 []))).map intOfChunk,
   intOfChunk ((splitSep wi).getD (ofDigits ((splitSep wi).getD 1 []) + 2) []))

def parseIdx (wi : List ℕ) : Option (List Bool × List ℤ × ℤ) :=
  if (encTripleL (looseParse wi).1 (looseParse wi).2.1 (looseParse wi).2.2).map bIdx = wi then
    some (looseParse wi) else none

def intOf (p : Bool × ℕ) : ℤ := if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)

abbrev Row : Type := List (Bool × ℕ) × (Bool × ℕ) × ℕ × List ℕ

abbrev Cert : Type := ℕ × List Row

abbrev encZ : Bool × ℕ ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBool Turing.MultiTapeTM.encNat
abbrev encRow : Row ↪ List Bool :=
  Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encZ)
    (Turing.MultiTapeTM.encPair encZ (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat)))
abbrev encCert : Cert ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat (Turing.MultiTapeTM.encList encRow)

def decZ : Decoder encZ := Decoder.pair Decoder.bool Decoder.nat
def decRow : Decoder encRow :=
  Decoder.pair (Decoder.list decZ) (Decoder.pair decZ (Decoder.pair Decoder.nat (Decoder.list Decoder.nat)))
def decCert : Decoder encCert := Decoder.pair Decoder.nat (Decoder.list decRow)

def rowTriple (z : List Bool) (r : Row) : List BSym := encTripleL z (r.1.map intOf) (intOf r.2.1)

def gL (l : List ℕ) : List ℕ :=
  match splitIdx l with
  | none => []
  | some (wi, _) =>
    match parseIdx wi with
    | none => []
    | some (z, _, _) => (encBits z).map (fun b => 1 + bIdx b)

def gLen (l : List ℕ) : List ℕ :=
  match splitIdx l with
  | none => []
  | some (wi, _) =>
    match parseIdx wi with
    | none => []
    | some (z, fl, _) => (encBits z ++ encBits (List.replicate fl.length false)).map (fun b => 1 + bIdx b)

def tBlock (N : ℕ) (z : List Bool) (r : Row) : List ℕ :=
  (rowTriple z r).map (fun b => 2 + bIdx b) ++ 1 :: r.2.2.2.map (fun j => 6 + min j N)

def gT (N : ℕ) (l : List ℕ) : List ℕ :=
  match splitIdx l with
  | none => []
  | some (wi, y) =>
    match parseIdx wi with
    | none => []
    | some (z, _, _) => (decCert.decode y).2.flatMap (fun r => tBlock N z r ++ [0])

def certCheck (N k' : ℕ) (z : List Bool) (cs : List ℤ) (k : ℤ) (cert : Cert) (bT : List Bool) :
    Bool :=
  decide (bT.length = cert.2.length + 1) &&
  (bT.take cert.2.length).all id &&
  cert.2.all (fun r => decide (r.1.length = cs.length) && r.2.2.2.all (fun j => decide (j < N)) &&
    decide (r.2.2.2.length ≤ (rowTriple z r).length ^ k')) &&
  (List.range cs.length).all (fun j => decide ((cert.1 : ℤ) * cs.getD j 0 ≤
    (cert.2.map (fun r => (r.2.2.1 : ℤ) * intOf (r.1.getD j (false, 0)))).sum)) &&
  decide ((cert.2.map (fun r => (r.2.2.1 : ℤ) * intOf r.2.1)).sum < (cert.1 : ℤ) * k)

def dSpec (N k' : ℕ) (l : List ℕ) (bL bLen bT : List Bool) : Bool :=
  match splitIdx l with
  | none => false
  | some (wi, y) =>
    match parseIdx wi with
    | none => true
    | some (z, cs, k) =>
      if bL = [true] ∧ bLen = [true] then certCheck N k' z cs k (decCert.decode y) bT else true

def decL (i : ℕ) : Option BSym := if i = 0 then none else some (bOf (i - 1))

noncomputable def toSym {S : Type} [Fintype S] [Nonempty S] (j : ℕ) : S :=
  if h : j < Fintype.card S then (Fintype.equivFin S).symm ⟨j, h⟩ else Classical.arbitrary S

noncomputable def decT {S : Type} [Fintype S] [Nonempty S] (i : ℕ) : Option (Option (BSym ⊕ S)) :=
  if i = 0 then none
  else if i = 1 then some none
  else if i < 6 then some (some (.inl (bOf (i - 2))))
  else some (some (.inr (toSym (i - 6))))

def Lcode (C : COP) : Lang BSym := {w | ∃ z ∈ C.L, w = encBits z}

def LenLang (C : COP) : Lang BSym :=
  {w | ∃ z ∈ C.L, ∃ y : List Bool, y.length = C.n z ∧ w = encBits z ++ encBits y}

end KarpPapadimitriou.Facial.KPC

end

section
set_option autoImplicit false

namespace KarpPapadimitriou.Facial.KPC

open CookPvsNP ProjSchedTW.Complexity
open Turing.MultiTapeTM (frame encList encList_cons encNat_apply)
open SetCoverThreshold.SetCover.SCT (mealy)

theorem mealy_unit' {A B : Type} (h : A → List B) (w : List A) :
    mealy (fun (_ : Unit) a => ((), h a)) () w = w.flatMap h := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [mealy, ih]

theorem encSyms_polyTime_pf {β : Type} [Fintype β] (idx : β → ℕ) :
    PolyTimeComputable (encSyms idx) := by
  classical
  have h := SetCoverThreshold.SetCover.SCT.mealy_polyTime
    (fun (_ : Unit) (b : β) => ((), frame (Turing.MultiTapeTM.encNat (idx b)))) ()
  have e : (mealy (fun (_ : Unit) (b : β) => ((), frame (Turing.MultiTapeTM.encNat (idx b)))) ()) = encSyms idx := by
    funext l; rw [mealy_unit']; rfl
  rw [e] at h; exact h

theorem encSyms_eq {β : Type} (idx : β → ℕ) (l : List β) :
    encSyms idx l = encList Turing.MultiTapeTM.encNat (l.map idx) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [encSyms, List.flatMap_cons, List.map_cons, encList_cons] at ih ⊢; rw [ih]

abbrev DState (N : ℕ) : Type := Bool × {l : List Bool // l.length ≤ N}

noncomputable instance (N : ℕ) : Fintype {l : List Bool // l.length ≤ N} :=
  @Fintype.ofFinite _ (Set.Finite.to_subtype (List.finite_length_le Bool N))

open Classical in
noncomputable def decBits {β : Type} (dec : ℕ → β) (bs : List Bool) : β :=
  if h : ∃ i : ℕ, i.bits = bs then dec (Classical.choose h) else dec 0

theorem decBits_bits {β : Type} (dec : ℕ → β) (i : ℕ) : decBits dec i.bits = dec i := by
  have h : ∃ j : ℕ, j.bits = i.bits := ⟨i, rfl⟩
  unfold decBits
  rw [dif_pos h]
  congr 1
  have := Classical.choose_spec h
  exact Turing.MultiTapeTM.encNat.injective this

noncomputable def dδ {β : Type} (dec : ℕ → β) (N : ℕ) (q : DState N) (b : Bool) :
    DState N × List β :=
  if q.1 then
    ((false, if h : q.2.1.length < N then ⟨b :: q.2.1, by simp; omega⟩ else q.2), [])
  else if b then ((true, q.2), [])
  else ((false, ⟨[], by simp⟩), [decBits dec q.2.1.reverse])

theorem dδ_digits {β : Type} (dec : ℕ → β) (N : ℕ) (bs : List Bool) (acc : List Bool)
    (hacc : acc.length ≤ N) (hlen : acc.length + bs.length ≤ N) (rest : List Bool) :
    mealy (dδ dec N) (false, ⟨acc, hacc⟩) (bs.flatMap (fun b => [true, b]) ++ rest) =
      mealy (dδ dec N) (false, ⟨bs.reverse ++ acc, by simp; omega⟩) rest := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append]
    simp only [mealy, dδ, Bool.false_eq_true, if_false, if_true, List.nil_append]
    have hlt : acc.length < N := by simp at hlen; omega
    rw [dif_pos hlt]
    have h2 : (b :: acc).length + bs.length ≤ N := by simp at hlen ⊢; omega
    rw [ih (b :: acc) (by simp; omega) h2]
    simp

theorem decSyms_spec {β : Type} (dec : ℕ → β) (N : ℕ) (l : List ℕ) (hl : ∀ i ∈ l, i < N) :
    mealy (dδ dec N) (false, ⟨[], by simp⟩) (encList Turing.MultiTapeTM.encNat l) = l.map dec := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [encList_cons]
    have hi : i < N := hl i (by simp)
    have hsz : (Turing.MultiTapeTM.encNat i).length ≤ N := by
      simp only [encNat_apply]
      rw [Nat.size_eq_bits_len]
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := i))
      omega
    unfold frame
    rw [List.append_assoc, dδ_digits dec N _ [] (by simp) (by simpa using hsz)]
    simp only [List.cons_append, List.nil_append, mealy, dδ, Bool.false_eq_true, if_false,
      List.append_nil, List.reverse_reverse]
    rw [ih (fun j hj => hl j (by simp [hj]))]
    simp [decBits_bits]

theorem decSyms_exists_pf {β : Type} [Fintype β] (dec : ℕ → β) (N : ℕ) :
    ∃ D : List Bool → List β, PolyTimeComputable D ∧
      ∀ l : List ℕ, (∀ i ∈ l, i < N) → D (encList Turing.MultiTapeTM.encNat l) = l.map dec := by
  classical
  refine ⟨mealy (dδ dec N) (false, ⟨[], by simp⟩), ?_, fun l hl => decSyms_spec dec N l hl⟩
  exact SetCoverThreshold.SetCover.SCT.mealy_polyTime _ _

def tmTrue : TM Bool where
  Q := Fin 4
  q₀ := 0
  qaccept := 2
  qreject := 3
  accept_ne_reject := by decide
  δ := fun q s =>
    if q = 0 then (if s = some true then (1, s, Move.right) else (3, s, Move.right))
    else if q = 1 then (if s = none then (2, s, Move.right) else (3, s, Move.right))
    else (3, s, Move.right)

theorem tmTrue_run2 (w : List Bool) :
    (tmTrue.run 2 (tmTrue.init w)).state = (if w = [true] then (2 : Fin 4) else 3) := by
  rcases w with _ | ⟨b, t⟩
  · simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue]
  · rcases b with _ | _
    · simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue]
    · rcases t with _ | ⟨c, t⟩
      · simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue]
      · simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue]

theorem tmTrue_halting_after (w : List Bool) (n : ℕ) (hn : 2 ≤ n) :
    tmTrue.run n (tmTrue.init w) = tmTrue.run 2 (tmTrue.init w) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  have hh : tmTrue.IsHalting (tmTrue.run 2 (tmTrue.init w)) := by
    unfold TM.IsHalting; rw [tmTrue_run2]; split_ifs <;> simp [tmTrue]
  induction m with
  | zero => rfl
  | succ m ih =>
    have : tmTrue.run (m + 1 + 2) (tmTrue.init w) =
        tmTrue.step (tmTrue.run (m + 2) (tmTrue.init w)) := by
      simp only [TM.run]
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Function.iterate_succ_apply']
    rw [this, ih]
    unfold TM.step; rw [if_pos hh]

theorem map_refl_bool (w : List Bool) : w.map (Function.Embedding.refl Bool) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem trueLang_mem_P_pf : ({[true]} : Lang Bool) ∈ P Bool := by
  refine ⟨Bool, inferInstance, Function.Embedding.refl _, tmTrue, 2, fun w => ?_, fun w => ?_⟩
  · have h2 : 2 ≤ w.length ^ 2 + 2 := by omega
    unfold TM.HaltsWithin TM.IsHalting
    rw [map_refl_bool, tmTrue_halting_after w _ h2, tmTrue_run2]
    split_ifs <;> simp [tmTrue]
  · rw [map_refl_bool, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨2, by rw [tmTrue_run2]; simp [tmTrue]⟩
    · rintro ⟨n, hn⟩
      by_contra hne
      rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n
        · simp [TM.run, TM.init, tmTrue] at hn
        · rcases w with _ | ⟨b, t⟩
          · simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue] at hn
          · rcases b <;> simp [TM.run, TM.init, TM.step, TM.IsHalting, tmTrue] at hn
      · rw [tmTrue_halting_after w n h, tmTrue_run2, if_neg hne] at hn
        simp [tmTrue] at hn

end KarpPapadimitriou.Facial.KPC

end

section
set_option autoImplicit false

namespace KarpPapadimitriou.Facial.KPC

open CookPvsNP ProjSchedTW.Complexity

namespace F5

theorem bOf_bIdx (b : BSym) : bOf (bIdx b) = b := by cases b <;> rfl

theorem bIdx_lt (b : BSym) : bIdx b < 4 := by cases b <;> decide

def dg (b : Bool) : ℕ := if b then 1 else 0

theorem splitSep_nil : splitSep [] = [[]] := rfl

theorem splitSep_cons_sep (r : List ℕ) : splitSep (3 :: r) = [] :: splitSep r := by
  simp [splitSep]

theorem splitSep_cons_ne (a : ℕ) (r : List ℕ) (ha : a ≠ 3) :
    splitSep (a :: r) = (a :: (splitSep r).headD []) :: (splitSep r).tail := by
  simp [splitSep, ha]

theorem splitSep_chunk (d r : List ℕ) (hd : ∀ a ∈ d, a ≠ 3) :
    splitSep (d ++ 3 :: r) = d :: splitSep r := by
  induction d with
  | nil => simpa using splitSep_cons_sep r
  | cons a d ih =>
    have ha : a ≠ 3 := hd a (by simp)
    have ih' := ih (fun x hx => hd x (by simp [hx]))
    rw [List.cons_append, splitSep_cons_ne a _ ha, ih']
    rfl

theorem dg_ne3 (l : List Bool) : ∀ a ∈ l.map dg, a ≠ 3 := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  cases b <;> simp [dg]

theorem ofDigits_bits (m : ℕ) : ofDigits ((Nat.bits m).map dg) = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [ofDigits]
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h, List.map_cons]
    show (if dg b = 1 then 1 else 0) + 2 * ofDigits ((Nat.bits n).map dg) = Nat.bit b n
    rw [ih]
    cases b <;> simp [dg, Nat.bit]; omega

theorem map_dg_decide (z : List Bool) : (z.map dg).map (fun i => decide (i = 1)) = z := by
  induction z with
  | nil => rfl
  | cons b z ih => cases b <;> simp_all [dg]

def chunkInt (g : ℤ) : List ℕ := (if g < 0 then [2] else []) ++ (Nat.bits g.natAbs).map dg

theorem chunkInt_ne3 (g : ℤ) : ∀ a ∈ chunkInt g, a ≠ 3 := by
  intro a ha
  unfold chunkInt at ha
  rw [List.mem_append] at ha
  rcases ha with ha | ha
  · split_ifs at ha <;> simp_all
  · exact dg_ne3 _ a ha

theorem intOfChunk_chunkInt (g : ℤ) : intOfChunk (chunkInt g) = g := by
  unfold intOfChunk chunkInt
  by_cases hg : g < 0
  · simp only [hg, if_true, List.singleton_append, List.headD_cons, List.tail_cons]
    rw [ofDigits_bits, Int.natCast_natAbs, abs_of_neg hg, neg_neg]
  · simp only [hg, if_false, List.nil_append]
    have hh : ((Nat.bits g.natAbs).map dg).headD 0 ≠ 2 := by
      cases h : Nat.bits g.natAbs with
      | nil => simp
      | cons b t => cases b <;> simp [dg]
    rw [if_neg hh, ofDigits_bits]
    omega

theorem map_encBits (z : List Bool) : (encBits z).map bIdx = z.map dg ++ [3] := by
  simp only [encBits, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

theorem map_encNat (k : ℕ) : (encNat k).map bIdx = (Nat.bits k).map dg ++ [3] := by
  simp only [encNat, List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

theorem map_encInt (g : ℤ) : (encInt g).map bIdx = chunkInt g ++ [3] := by
  unfold encInt chunkInt
  rw [List.map_append, map_encNat]
  split_ifs <;> simp [bIdx]

theorem map_encInts (fl : List ℤ) : (encInts fl).map bIdx = (fl.map chunkInt).flatMap (· ++ [3]) := by
  induction fl with
  | nil => rfl
  | cons g fl ih =>
    simp only [encInts, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
    rw [map_encInt, ih]

theorem splitSep_ints (fl : List ℤ) (r : List ℕ) :
    splitSep ((fl.map chunkInt).flatMap (· ++ [3]) ++ r) = fl.map chunkInt ++ splitSep r := by
  induction fl with
  | nil => rfl
  | cons g fl ih =>
    simp only [List.map_cons, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [splitSep_chunk _ _ (chunkInt_ne3 g), ih]

theorem map_encTripleL (z : List Bool) (fl : List ℤ) (g : ℤ) :
    (encTripleL z fl g).map bIdx =
      z.map dg ++ 3 :: ((Nat.bits fl.length).map dg ++ 3 ::
        ((fl.map chunkInt).flatMap (· ++ [3]) ++ (chunkInt g ++ 3 :: []))) := by
  simp only [encTripleL, List.map_append, map_encBits, map_encNat, map_encInts, map_encInt,
    List.append_assoc, List.singleton_append]

theorem splitSep_encTripleL (z : List Bool) (fl : List ℤ) (g : ℤ) :
    splitSep ((encTripleL z fl g).map bIdx) =
      z.map dg :: (Nat.bits fl.length).map dg :: (fl.map chunkInt ++ [chunkInt g, []]) := by
  rw [map_encTripleL, splitSep_chunk _ _ (dg_ne3 _), splitSep_chunk _ _ (dg_ne3 _),
    splitSep_ints, splitSep_chunk _ _ (chunkInt_ne3 g)]
  rfl

theorem looseParse_enc (z : List Bool) (fl : List ℤ) (g : ℤ) :
    looseParse ((encTripleL z fl g).map bIdx) = (z, fl, g) := by
  unfold looseParse
  rw [splitSep_encTripleL]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero,
    ofDigits_bits, map_dg_decide]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show (List.take fl.length (fl.map chunkInt ++ [chunkInt g, []])).map intOfChunk = fl
    rw [List.take_left' (by simp), List.map_map]
    conv_rhs => rw [← List.map_id fl]
    apply List.map_congr_left
    intro x _
    exact intOfChunk_chunkInt x
  · show intOfChunk ((fl.map chunkInt ++ [chunkInt g, []]).getD fl.length []) = g
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [intOfChunk_chunkInt]

theorem isW_sIdx (x : Option (BSym ⊕ Bool)) :
    isW (sIdx x) = true ↔ ∃ b, x = some (.inl b) := by
  rcases x with _ | (b | b)
  · simp [isW, sIdx]
  · cases b <;> simp [isW, sIdx, bIdx]
  · cases b <;> simp [isW, sIdx]

theorem isY_sIdx (x : Option (BSym ⊕ Bool)) :
    isY (sIdx x) = true ↔ ∃ b, x = some (.inr b) := by
  rcases x with _ | (b | b)
  · simp [isY, sIdx]
  · cases b <;> simp [isY, sIdx, bIdx]
  · cases b <;> simp [isY, sIdx]

end F5

open F5

theorem splitIdx_encWY_pf (w : List BSym) (y : List Bool) :
    splitIdx ((encWY w y).map sIdx) = some (w.map bIdx, y) := by
  have hl : (encWY w y).map sIdx = w.map (fun b => 1 + bIdx b) ++ 0 :: y.map (fun b => sIdx (some (.inr b))) := by
    simp [encWY, sIdx, Function.comp_def]
  have hW : ∀ a ∈ w.map (fun b => 1 + bIdx b), isW a = true := by
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    cases b <;> decide
  have htake : ∀ (u r : List ℕ), (∀ a ∈ u, isW a = true) →
      (u ++ 0 :: r).takeWhile isW = u ∧ (u ++ 0 :: r).dropWhile isW = 0 :: r := by
    intro u r hu
    induction u with
    | nil => simp [isW]
    | cons a u ih =>
      have ha := hu a (by simp)
      have := ih (fun x hx => hu x (by simp [hx]))
      simp [ha, this.1, this.2]
  obtain ⟨h1, h2⟩ := htake _ (y.map (fun b => sIdx (some (.inr b)))) hW
  rw [hl]
  unfold splitIdx
  rw [h1, h2]
  have hy : ((y.map (fun b => sIdx (some (.inr b)))).all isY) = true := by
    simp only [List.all_map, List.all_eq_true]
    intro b _
    cases b <;> decide
  simp only [List.headD_cons, List.tail_cons, hy, and_self, if_true, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro b _
    simp
  · conv_rhs => rw [← List.map_id y]
    apply List.map_congr_left
    intro b _
    cases b <;> rfl

theorem splitIdx_some_pf (s : List (Option (BSym ⊕ Bool))) (wi : List ℕ) (y : List Bool)
    (h : splitIdx (s.map sIdx) = some (wi, y)) :
    ∃ w : List BSym, s = encWY w y ∧ wi = w.map bIdx := by
  unfold splitIdx at h
  split_ifs at h with hc
  obtain ⟨hc1, hc2⟩ := hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hwi, hy⟩ := h
  rw [List.takeWhile_map] at hwi
  rw [List.dropWhile_map] at hc1 hc2 hy
  set p : Option (BSym ⊕ Bool) → Bool := isW ∘ sIdx with hp
  let gw : Option (BSym ⊕ Bool) → BSym := fun x => match x with
    | some (.inl b) => b
    | _ => .zero
  refine ⟨(s.takeWhile p).map gw, ?_, ?_⟩
  · have hT : s.takeWhile p = ((s.takeWhile p).map gw).map (some ∘ Sum.inl) := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id (s.takeWhile p)]
      apply List.map_congr_left
      intro x hx
      have := List.mem_takeWhile_imp hx
      obtain ⟨b, rfl⟩ := (isW_sIdx x).1 this
      rfl
    cases hD : s.dropWhile p with
    | nil => rw [hD] at hc1; simp at hc1
    | cons x t =>
      rw [hD] at hc1 hc2 hy
      simp only [List.map_cons, List.headD_cons, List.tail_cons] at hc1 hc2 hy
      have hx : x = none := by
        rcases x with _ | (b | b)
        · rfl
        · simp [sIdx] at hc1
        · cases b <;> simp [sIdx] at hc1
      subst hx
      have ht : t = y.map (some ∘ Sum.inr) := by
        rw [← hy, List.map_map, List.map_map]
        conv_lhs => rw [← List.map_id t]
        apply List.map_congr_left
        intro x hx
        simp only [List.all_map, List.all_eq_true] at hc2
        obtain ⟨b, rfl⟩ := (isY_sIdx x).1 (hc2 x hx)
        cases b <;> rfl
      have hs := (List.takeWhile_append_dropWhile (p := p) (l := s)).symm
      rw [hD, ht] at hs
      refine hs.trans ?_
      unfold encWY
      rw [← hT]
  · rw [← hwi, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    have := List.mem_takeWhile_imp hx
    obtain ⟨b, rfl⟩ := (isW_sIdx x).1 this
    simp [sIdx, gw]

theorem parseIdx_enc_pf (z : List Bool) (fl : List ℤ) (g : ℤ) :
    parseIdx ((encTripleL z fl g).map bIdx) = some (z, fl, g) := by
  unfold parseIdx
  rw [looseParse_enc, if_pos rfl]

theorem encTripleL_inj_pf (z z' : List Bool) (fl fl' : List ℤ) (g g' : ℤ)
    (h : encTripleL z fl g = encTripleL z' fl' g') : z = z' ∧ fl = fl' ∧ g = g' := by
  have h1 := parseIdx_enc_pf z fl g
  rw [h, parseIdx_enc_pf] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩

theorem parseIdx_some_pf (wi : List ℕ) (x : List Bool × List ℤ × ℤ) (h : parseIdx wi = some x) :
    wi = (encTripleL x.1 x.2.1 x.2.2).map bIdx := by
  unfold parseIdx at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact hc.symm

theorem bOf_bIdx_pf (b : BSym) : bOf (bIdx b) = b := F5.bOf_bIdx b

theorem bIdx_lt_four_pf (b : BSym) : bIdx b < 4 := F5.bIdx_lt b

end KarpPapadimitriou.Facial.KPC

end

section
set_option autoImplicit false

namespace KarpPapadimitriou.Facial.KPC

open CookPvsNP ProjSchedTW.Complexity

namespace MainB

theorem blocks_some_append {α : Type} (u : List α) (rest : List (Option α)) :
    blocks (u.map some ++ none :: rest) = u :: blocks rest := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, List.cons_append, blocks, ih]; rfl

theorem blocks_map_some {α : Type} (u : List α) : blocks (u.map some) = [u] := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, blocks, ih]; rfl

theorem blocks_flatMap {α β : Type} (h : β → List α) (rs : List β) :
    blocks (rs.flatMap (fun r => (h r).map some ++ [none])) = rs.map h ++ [[]] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.cons_append]
    rw [blocks_some_append]
    simp only [List.nil_append, ih]

theorem encWY_inj {S T : Type} (w w' : List S) (y y' : List T)
    (h : encWY w y = encWY w' y') : w = w' ∧ y = y' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil =>
      simp only [encWY, List.map_nil, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨rfl, List.map_injective_iff.2 (fun a b hab => by
        simpa using hab) h⟩
    | cons a w' => simp [encWY] at h
  | cons a w ih =>
    cases w' with
    | nil => simp [encWY] at h
    | cons b w' =>
      simp only [encWY, List.map_cons, List.cons_append, List.cons.injEq, Function.comp,
        Option.some.injEq, Sum.inl.injEq] at h
      obtain ⟨hab, h⟩ := h
      have := ih w' (by simpa [encWY] using h)
      exact ⟨by rw [hab, this.1], this.2⟩

theorem encBits_append_inj (a a' : List Bool) (u u' : List BSym)
    (h : encBits a ++ u = encBits a' ++ u') : a = a' ∧ u = u' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simpa [encBits] using h
    | cons b a' => cases b <;> simp [encBits] at h
  | cons b a ih =>
    cases a' with
    | nil => cases b <;> simp [encBits] at h
    | cons b' a' =>
      have h1 : (if b then BSym.one else BSym.zero) = (if b' then BSym.one else BSym.zero) ∧
          encBits a ++ u = encBits a' ++ u' := by
        simpa [encBits] using h
      have hb : b = b' := by
        cases b <;> cases b' <;> simp_all
      have := ih a' h1.2
      exact ⟨by rw [hb, this.1], this.2⟩

theorem encBits_inj (a a' : List Bool) (h : encBits a = encBits a') : a = a' :=
  (encBits_append_inj a a' [] [] (by simpa using h)).1

theorem encTriple_eq {m : ℕ} (z : List Bool) (v : Fin m → ℤ) (a : ℤ) :
    encTriple z v a = encTripleL z (List.ofFn v) a := by
  simp [encTriple, encVec, encTripleL, List.append_assoc]

theorem bIdx_injective : Function.Injective bIdx := fun a b h => by
  cases a <;> cases b <;> simp_all [bIdx]

theorem map_bIdx_inj (w w' : List BSym) (h : w.map bIdx = w'.map bIdx) : w = w' :=
  (List.map_injective_iff.2 bIdx_injective) h

def toZ (i : ℤ) : Bool × ℕ := (decide (i < 0), i.natAbs)

theorem intOf_toZ (i : ℤ) : intOf (toZ i) = i := by
  unfold intOf toZ
  by_cases h : i < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.1 h)]

theorem intOf_natAbs (p : Bool × ℕ) : (intOf p).natAbs = p.2 := by
  unfold intOf; split_ifs <;> simp

theorem len_encNat (a : ℕ) : (encNat a).length = a.size + 1 := by
  simp [encNat, Nat.size_eq_bits_len]

theorem len_encInt_le (v : ℤ) : (encInt v).length ≤ v.natAbs.size + 2 := by
  unfold encInt; split_ifs <;> simp [len_encNat]

theorem one_le_len_encInt (v : ℤ) : 1 ≤ (encInt v).length := by
  unfold encInt; split_ifs <;> simp [len_encNat]

theorem len_encInts (fl : List ℤ) : fl.length ≤ (encInts fl).length := by
  induction fl with
  | nil => simp [encInts]
  | cons a fl ih =>
    simp only [encInts, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have := one_le_len_encInt a; omega

theorem len_encInts_le (fl : List ℤ) (b : ℕ) (h : ∀ v ∈ fl, (encInt v).length ≤ b) :
    (encInts fl).length ≤ fl.length * b := by
  induction fl with
  | nil => simp [encInts]
  | cons a fl ih =>
    simp only [encInts, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have h1 := h a (by simp)
    have h2 := ih (fun v hv => h v (by simp [hv]))
    nlinarith

theorem len_encTripleL (z : List Bool) (fl : List ℤ) (g : ℤ) :
    (encTripleL z fl g).length =
      (z.length + 1) + (fl.length.size + 1) + (encInts fl).length + (encInt g).length := by
  simp [encTripleL, encBits, len_encNat]; omega

theorem len_encTripleL_ge (z : List Bool) (fl : List ℤ) (g : ℤ) :
    z.length + fl.length + 3 ≤ (encTripleL z fl g).length := by
  rw [len_encTripleL]
  have := len_encInts fl; have := one_le_len_encInt g; omega

theorem size_le_of_le_two_pow (a E : ℕ) (h : a ≤ 2 ^ E) : a.size ≤ E + 1 := by
  rw [Nat.size_le]
  calc a ≤ 2 ^ E := h
    _ < 2 ^ (E + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem size_le_self (a : ℕ) : a.size ≤ a := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

section Pow
variable {M : ℕ} (hM : 5 ≤ M)
include hM

theorem pw_pos (i : ℕ) : 1 ≤ M ^ i := Nat.one_le_pow _ _ (by omega)

theorem pw_mono {i j : ℕ} (h : i ≤ j) : M ^ i ≤ M ^ j := Nat.pow_le_pow_right (by omega) h

theorem pw_const (c : ℕ) : c ≤ M ^ c :=
  le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left (by omega) c)

theorem pw_add {a b i : ℕ} (ha : a ≤ M ^ i) (hb : b ≤ M ^ i) : a + b ≤ M ^ (i + 1) := by
  rw [pow_succ]; nlinarith

theorem pw_mul {a b i j : ℕ} (ha : a ≤ M ^ i) (hb : b ≤ M ^ j) : a * b ≤ M ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pw_small {a i : ℕ} (ha : a ≤ M ^ i) (c : ℕ) (hc : c ≤ 3) : 2 * a + c ≤ M ^ (i + 1) := by
  have := pw_pos hM i
  have h5 := Nat.mul_le_mul_left (M ^ i) hM
  rw [pow_succ]; nlinarith

theorem pw_pow {a i : ℕ} (ha : a ≤ M ^ i) (k : ℕ) : a ^ k ≤ M ^ (i * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left ha k

end Pow

open Turing.MultiTapeTM (length_encPair length_frame) in
theorem cert_len (kS K₀ k' N : ℕ) (z : List Bool) (cs : List ℤ) (k : ℤ) (cert : Cert)
    (hq : cert.1 ≤ 2 ^ (((encTripleL z cs k).length + 2) ^ K₀))
    (hrows : cert.2.length ≤ cs.length + 1)
    (hr : ∀ r ∈ cert.2, r.1.length = cs.length ∧
      (∀ e ∈ r.1, e.2 ≤ 2 ^ ((z.length + cs.length) ^ kS + kS)) ∧
      r.2.1.2 ≤ 2 ^ ((z.length + cs.length) ^ kS + kS) ∧
      r.2.2.1 ≤ 2 ^ (((encTripleL z cs k).length + 2) ^ K₀) ∧
      r.2.2.2.length ≤ (rowTriple z r).length ^ k' ∧ ∀ j ∈ r.2.2.2, j < N) :
    (encCert cert).length ≤
      ((encTripleL z cs k).length + 2) ^ ((kS + 4) * k' + 2 * N + 1 + kS + 4 + K₀ + 1 + 5) := by
  set m := (encTripleL z cs k).length with hm
  set M := m + 2 with hMdef
  set R := (kS + 4) * k' + 2 * N + 1 + kS + 4 + K₀ + 1
  have hm3 := len_encTripleL_ge z cs k
  rw [← hm] at hm3
  have hM : 5 ≤ M := by omega
  have hzM : z.length ≤ M := by omega
  have hnM : cs.length + 1 ≤ M := by omega
  set E := (z.length + cs.length) ^ kS + kS with hE

  have hE1 : E ≤ M ^ (kS + 1) := by
    apply pw_add hM
    · exact Nat.pow_le_pow_left (by omega) kS
    · exact pw_const hM kS
  have hEE : E + 4 ≤ M ^ (kS + 2) := by
    have h4 : 4 ≤ M ^ (kS + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) M)
    have := pw_add hM hE1 h4; simpa using this
  have hR : ∀ i ≤ R, M ^ i ≤ M ^ R := fun i hi => pw_mono hM hi

  have hrow : ∀ r ∈ cert.2, (encRow r).length ≤ M ^ (R + 2) := by
    intro r hrm
    obtain ⟨hl, he, hg, hp, hu, hN⟩ := hr r hrm

    have hT : (rowTriple z r).length ≤ M ^ (kS + 4) := by
      unfold rowTriple
      rw [len_encTripleL]
      have hi : ∀ v ∈ r.1.map intOf, (encInt v).length ≤ M ^ (kS + 2) := by
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨e, he', rfl⟩ := hv
        have := len_encInt_le (intOf e)
        rw [intOf_natAbs] at this
        have := size_le_of_le_two_pow _ _ (he e he'); omega
      have h1 := len_encInts_le _ _ hi
      have h2 : (encInt (intOf r.2.1)).length ≤ M ^ (kS + 2) := by
        have := len_encInt_le (intOf r.2.1)
        rw [intOf_natAbs] at this
        have := size_le_of_le_two_pow _ _ hg; omega
      simp only [List.length_map, hl] at h1 ⊢
      have h3 : (cs.length.size) ≤ cs.length := size_le_self _
      have hX : M ≤ M ^ (kS + 2) := Nat.le_self_pow (by omega) M
      have h5 : cs.length * M ^ (kS + 2) ≤ M ^ (1 + (kS + 2)) :=
        pw_mul hM (by rw [pow_one]; omega) le_rfl
      have h6 : M ^ (1 + (kS + 2)) = M * M ^ (kS + 2) := by ring
      rw [h6] at h5
      have h7 : M ^ (kS + 4) = M * (M * M ^ (kS + 2)) := by ring
      rw [h7]; nlinarith
    have hu' : r.2.2.2.length ≤ M ^ ((kS + 4) * k') := by
      calc _ ≤ _ := hu
        _ ≤ (M ^ (kS + 4)) ^ k' := Nat.pow_le_pow_left hT k'
        _ = _ := by rw [← pow_mul]

    have hU : (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat r.2.2.2).length ≤ M ^ R := by
      have h1 := Turing.MultiTapeTM.length_encList_le Turing.MultiTapeTM.encNat r.2.2.2
        (b := N) (fun j hj => by
          simp only [Turing.MultiTapeTM.encNat_apply]
          rw [Nat.size_eq_bits_len]; have := size_le_self j; have := hN j hj; omega)
      have h2 : r.2.2.2.length * (2 * N + 1) ≤ M ^ ((kS + 4) * k' + (2 * N + 1)) :=
        pw_mul hM hu' (pw_const hM _)
      exact le_trans h1 (le_trans h2 (hR _ (by omega)))

    have hF : (Turing.MultiTapeTM.encList encZ r.1).length ≤ M ^ R := by
      have h1 := Turing.MultiTapeTM.length_encList_le encZ r.1 (b := M ^ (kS + 2)) (fun e he' => by
        rw [length_encPair]
        simp only [Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.encNat_apply,
          List.length_singleton]
        rw [Nat.size_eq_bits_len]
        have := size_le_of_le_two_pow _ _ (he e he'); omega)
      have h2 : 2 * M ^ (kS + 2) + 1 ≤ M ^ (kS + 3) := pw_small hM le_rfl 1 (by omega)
      have h3 : r.1.length * (2 * M ^ (kS + 2) + 1) ≤ M ^ (1 + (kS + 3)) :=
        pw_mul hM (by rw [hl]; simpa using (le_trans (by omega) (le_refl M))) h2
      exact le_trans h1 (le_trans h3 (hR _ (by omega)))
    have hG : (encZ r.2.1).length ≤ M ^ R := by
      rw [length_encPair]
      simp only [Turing.MultiTapeTM.encBool_apply, Turing.MultiTapeTM.encNat_apply,
        List.length_singleton]
      rw [Nat.size_eq_bits_len]
      have := size_le_of_le_two_pow _ _ hg
      exact le_trans (by omega) (le_trans hEE (hR _ (by omega)))
    have hP : (Turing.MultiTapeTM.encNat r.2.2.1).length ≤ M ^ R := by
      simp only [Turing.MultiTapeTM.encNat_apply]
      rw [Nat.size_eq_bits_len]
      have h1 := size_le_of_le_two_pow _ _ hp
      have h2 : M ^ K₀ + 1 ≤ M ^ (K₀ + 1) := by
        have := pw_add hM (le_refl (M ^ K₀)) (pw_pos hM K₀); simpa using this
      exact le_trans (by omega) (le_trans h2 (hR _ (by omega)))
    have hX := pw_pos hM R
    have hsq : M ^ (R + 2) = (M * M) * M ^ R := by ring
    have hrw : encRow r = Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encList encZ r.1) ++
        (Turing.MultiTapeTM.frame (encZ r.2.1) ++
          (Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encNat r.2.2.1) ++
            Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat r.2.2.2)) := rfl
    rw [hrw, hsq]
    simp only [List.length_append, length_frame]
    have h25 : 25 ≤ M * M := Nat.mul_le_mul hM hM
    have h10 : 10 * M ^ R ≤ (M * M) * M ^ R := Nat.mul_le_mul_right _ (by omega)
    generalize M ^ R = X at *
    generalize M * M = Y at *
    omega

  have hQ : (Turing.MultiTapeTM.encNat cert.1).length ≤ M ^ R := by
    simp only [Turing.MultiTapeTM.encNat_apply]
    rw [Nat.size_eq_bits_len]
    have h1 := size_le_of_le_two_pow _ _ hq
    have h2 : M ^ K₀ + 1 ≤ M ^ (K₀ + 1) := by
      have := pw_add hM (le_refl (M ^ K₀)) (pw_pos hM K₀); simpa using this
    exact le_trans (by omega) (le_trans h2 (hR _ (by omega)))
  have hL := Turing.MultiTapeTM.length_encList_le encRow cert.2 hrow
  have hX := pw_pos hM R
  have e5 : M ^ (R + 5) = (M * M) * (M * (M * M * M ^ R)) := by ring
  have e2 : M ^ (R + 2) = M * M * M ^ R := by ring
  have hrw : encCert cert = Turing.MultiTapeTM.frame (Turing.MultiTapeTM.encNat cert.1) ++
      Turing.MultiTapeTM.encList encRow cert.2 := rfl
  rw [hrw, e5]
  simp only [List.length_append, length_frame]
  rw [e2] at hL
  have h25 : 25 ≤ M * M := Nat.mul_le_mul hM hM
  have hc : cert.2.length ≤ M := by omega
  have hZ : 1 ≤ M * M * M ^ R := le_trans hX (Nat.le_mul_of_pos_left _ (by positivity))
  have h1 : cert.2.length * (2 * (M * M * M ^ R) + 1) ≤ M * (3 * (M * M * M ^ R)) :=
    Nat.mul_le_mul hc (by omega)
  have h3 : M * (3 * (M * M * M ^ R)) = 3 * (M * (M * M * M ^ R)) := by ring
  rw [h3] at h1
  have hW : M ^ R ≤ M * (M * M * M ^ R) := by
    calc M ^ R ≤ M * M * M ^ R := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : 25 * (M * (M * M * M ^ R)) ≤ (M * M) * (M * (M * M * M ^ R)) :=
    Nat.mul_le_mul_right _ h25
  generalize M * (M * M * M ^ R) = W at *
  generalize M ^ R = X at *
  generalize M * M = Y at *
  omega

end MainB

end KarpPapadimitriou.Facial.KPC

end


