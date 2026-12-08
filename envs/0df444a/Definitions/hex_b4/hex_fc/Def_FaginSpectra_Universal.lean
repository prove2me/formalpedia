-- Prove2me | Definitions.hex_b4.hex_fc.Def_FaginSpectra_Universal
-- name    : FaginSpectra_Universal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:55.843508+00:00
-- url     : https://prove2.me/theorems/b4fcdd21-e8fa-50e2-842f-462081c72f1c
-- title:
--   The machine class $M$, Gödel numbers $T_i$, $V(i,s,n)$, standard pairings $t$, $\mathrm{UNIV}$, $\mathrm{UNIV}_1$ and the clocked machines $T_i^r$
-- statement:
--   A machine of the class $M$ is a one-tape nondeterministic machine whose states and tape symbols are natural numbers, whose input symbols are the tape symbols 0 and 1, with one or two ordered options per move, recognizing a set of binary representations of positive integers (`MachM` with `InClass`). Each has a Gödel number (`godelNum`), and $T_i$ is the machine with Gödel number $i$ (`IsT i`). $V(i,s,n)$: $i$ is a Gödel number and the run of $T_i$ on $n$ whose $k$th step takes the first (second) option when the $k$th digit of $s$ is 0 (1), and which halts and rejects when step $k$ is due and $s$ has fewer than $k$ digits, accepts $n$. A standard pairing is a bijection $t:(\mathbb Z^+)^3\to\mathbb Z^+$ with $t,t^{-1}\in\Pi\cap\Pi_1$ and $a,b,c\le t(a,b,c)$. $\mathrm{UNIV}=\{t(i,a,n):\exists s\,(\mathrm{len}(s)=\mathrm{len}(a)\wedge V(i,s,n))\}$, $\mathrm{UNIV}_1=\{t(i,a,n):\exists s\,(\mathrm{len}(s)=a\wedge V(i,s,n))\}$. `clockedSet i r` is the set recognized by $T_i^r$: the $n$ that $T_i$ accepts within $(\mathrm{len}\,n)^r$ steps.
--
--   **Formalization Note** Readings: the page fixes Gödel numbers only up to 'the concatenation of the entries of the table of transitions, with the # sign used as a separator' ([13]); here the naturals $q_0,q_A,q_R,B,|K|,K,|\Gamma|,\Gamma$ and every table entry $q,a,\#\text{options},(p,a',d)\dots$ are written in binary separated by #, and the word over $\{0,1,\#\}$ is read as the positive integer $1c(x_1)c(x_2)\cdots$ with $c(0)=00,c(1)=01,c(\#)=10$. Triples are presented to machines as $a\#b\#c$, pairs (Theorem 27) as $i\#r$. The length test in $V$ applies at every step. $T_i^r$ is used only through the set it recognizes.
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Machine class M, Gödel numbers, V, UNIV and UNIV1 (Section 7, PDF 24), pp. 65, 68 (PDF 24, 27)

import Definitions.hex_bf.hex_64.Def_FaginSpectra_Classes
import Definitions.hex_4b.hex_0c.Def_FaginSpectra_Binary

set_option autoImplicit false

/-!
# The machine class `M`, Gödel numbers, `V`, `UNIV`, `UNIV₁` and `T_i^r` (Fagin 1974, pp. 65, 68)

PDF 24 (class `M`, Gödel numbers `T_i`, `V(i, s, n)`, the pairing `t`, `UNIV`, `UNIV₁`) and
PDF 27 (the clocked machine `T_i^r`).

* `M` (p. 65): one-tape nondeterministic machines with at most two options per move, states and
  tape symbols natural numbers (`K, Γ ⊆ ω`), input symbols `Σ = {0, 1}` (the tape symbols `0` and
  `1`), recognizing a set of binary representations of positive integers. `MachM` is the data
  of such a machine: the options for state `q` scanning `a` are the list `δ q a` (length 1 or 2),
  in the order "first option, second option".
* Gödel numbers (reading, declared). The page fixes them only up to "letting the Gödel number be
  the concatenation of the entries of the table of transitions, with the `#` sign used as a
  separator; each tape symbol and state is encoded by a string in `{0,1}*`" ([13, pp. 102–103]).
  Here: the list of naturals `q₀, q_A, q_R, B, |K|, K (increasing), |Γ|, Γ (increasing)`
  followed, for every `q ∈ K ∖ {q_A, q_R}` and `a ∈ Γ` in increasing order, by the table entry
  `q, a, (number of options), p₁, a₁, d₁ [, p₂, a₂, d₂]` (`d = 1` for `R`, `0` for `L`); each
  natural is written in binary (`0` as `0`), separated by `#`. The resulting word over
  `{0, 1, #}` is read as the positive integer with binary representation `1 c(x₁) c(x₂) ⋯`,
  `c(0) = 00`, `c(1) = 01`, `c(#) = 10`.
* `V(i, s, n)` (p. 65): `i` is the Gödel number of a machine `T_i` of `M`, and the run of `T_i` on
  `n` in which the `k`th step takes the first (second) option when the `k`th digit of `s` is `0`
  (`1`) accepts `n`; the run halts and rejects when step `k` is due and `s` has fewer than `k`
  digits, so at most `len(s)` steps are made.
* The pairing `t : (ℤ⁺)³ → ℤ⁺` is any bijection with `t, t⁻¹ ∈ Π ∩ Π₁` and `a, b, c ≤ t(a, b, c)`
  (reading: triples are presented as words `a # b # c` over `{0, 1, #}` in binary).
* `T_i^r` (p. 68) simulates `T_i` on `n` for at most `(len n)^r` steps; the set it recognizes is
  `clockedSet i r = {n : T_i accepts n within (len n)^r steps}` (reading: Theorem 27 uses `T_i^r`
  only through the set it recognizes).
-/

namespace FaginSpectra

/-- The data of a machine of the class `M` (p. 65). -/
structure MachM where
  /-- the states `K ⊆ ω` -/
  K : Finset ℕ
  /-- the tape symbols `Γ ⊆ ω`, containing the input symbols `0` and `1` -/
  Γ : Finset ℕ
  /-- the blank -/
  B : ℕ
  q0 : ℕ
  qA : ℕ
  qR : ℕ
  /-- the ordered options `⟨p, a', d⟩` for state `q` scanning `a` -/
  δ : ℕ → ℕ → List (ℕ × ℕ × Dir)
  hB : B ∈ Γ
  h0 : 0 ∈ Γ
  h1 : 1 ∈ Γ
  hB0 : B ≠ 0
  hB1 : B ≠ 1
  hq0 : q0 ∈ K
  hqA : qA ∈ K
  hqR : qR ∈ K
  /-- one or two options per move -/
  hδlen : ∀ q ∈ K, q ≠ qA → q ≠ qR → ∀ a ∈ Γ, 1 ≤ (δ q a).length ∧ (δ q a).length ≤ 2
  /-- options print a nonblank symbol of `Γ` and enter a state of `K` -/
  hδmem : ∀ q ∈ K, ∀ a ∈ Γ, ∀ o ∈ δ q a, o.1 ∈ K ∧ o.2.1 ∈ Γ ∧ o.2.1 ≠ B

namespace MachM

/-- The one-tape nondeterministic Turing machine (Section 3) described by `M`. -/
def toNTM (M : MachM) : NTM Bool where
  m := 1
  one_le_m := le_refl 1
  K := M.K
  Γ := M.Γ
  B := ⟨M.B, M.hB⟩
  inp := fun b => if b then ⟨1, M.h1⟩ else ⟨0, M.h0⟩
  inp_injective := by
    intro a b h
    cases a <;> cases b <;> simp_all
  inp_ne_blank := by
    intro a h
    cases a
    · exact M.hB0 (congrArg Subtype.val h).symm
    · exact M.hB1 (congrArg Subtype.val h).symm
  q0 := ⟨M.q0, M.hq0⟩
  qA := ⟨M.qA, M.hqA⟩
  qR := ⟨M.qR, M.hqR⟩
  δ := fun q s => {x | ∃ o ∈ M.δ q.1 (s 0).1, x.1.1 = o.1 ∧ (x.2.1 0).1 = o.2.1 ∧ x.2.2 0 = o.2.2}
  δ_nonempty := by
    intro q hA hR s
    have hl := M.hδlen q.1 q.2 (fun h => hA (Subtype.ext h)) (fun h => hR (Subtype.ext h))
      (s 0).1 (s 0).2
    obtain ⟨o, ho⟩ : ∃ o, o ∈ M.δ q.1 (s 0).1 := List.exists_mem_of_length_pos (by omega)
    have hm := M.hδmem q.1 q.2 (s 0).1 (s 0).2 o ho
    exact ⟨(⟨o.1, hm.1⟩, fun _ => ⟨o.2.1, hm.2.1⟩, fun _ => o.2.2), o, ho, rfl, rfl, rfl⟩
  δ_no_blank := by
    rintro q s x ⟨o, ho, -, h2, -⟩ j h
    have hm := (M.hδmem q.1 q.2 (s 0).1 (s 0).2 o ho).2.2
    rw [Fin.fin_one_eq_zero j] at h
    exact hm (h2.symm.trans (congrArg Subtype.val h))

/-- `M` belongs to the class `M` (p. 65): it recognizes a set of binary representations of
positive integers. -/
def InClass (M : MachM) : Prop := M.toNTM.lang ⊆ numLang Set.univ

/-- A natural number in binary over `{0, 1, #}` (`0` is written `0`). -/
def natWord (n : ℕ) : List Sym3 :=
  if h : 0 < n then binRep3 ⟨n, h⟩ else [Sym3.zero]

/-- The code of a direction. -/
def dirNat : Dir → ℕ
  | Dir.L => 0
  | Dir.R => 1

/-- The list of naturals coded by the Gödel number (see the module docstring). -/
def godelNats (M : MachM) : List ℕ :=
  [M.q0, M.qA, M.qR, M.B, M.K.card] ++ M.K.sort (· ≤ ·) ++ [M.Γ.card] ++ M.Γ.sort (· ≤ ·) ++
    ((M.K.sort (· ≤ ·)).filter (fun q => q ≠ M.qA ∧ q ≠ M.qR)).flatMap fun q =>
      (M.Γ.sort (· ≤ ·)).flatMap fun a =>
        [q, a, (M.δ q a).length] ++ (M.δ q a).flatMap fun o => [o.1, o.2.1, dirNat o.2.2]

/-- The Gödel word: the coded naturals in binary, separated by `#`. -/
def godelWord (M : MachM) : List Sym3 :=
  List.intercalate [Sym3.hash] ((godelNats M).map natWord)

/-- The two-bit code of a letter of `{0, 1, #}`. -/
def code3 : Sym3 → List Bool
  | Sym3.zero => [false, false]
  | Sym3.one => [false, true]
  | Sym3.hash => [true, false]

/-- The value of a binary word (most significant digit first). -/
def ofBits (l : List Bool) : ℕ := l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- The Gödel number of `M`: the positive integer with binary representation
`1 c(x₁) c(x₂) ⋯` for the Gödel word `x₁ x₂ ⋯`. -/
def godelNum (M : MachM) : ℕ := ofBits (true :: (godelWord M).flatMap code3)

/-- `M` is the machine `T_i` with Gödel number `i`. -/
def IsT (i : ℕ+) (M : MachM) : Prop := M.InClass ∧ M.godelNum = i

/-- One step of the run of `M` guided by the digit `b`: when there are two options, the first is
taken for `b = 0` (`false`), the second for `b = 1` (`true`). -/
def GuidedStep (M : MachM) (b : Bool) (I I' : M.toNTM.ID) : Prop :=
  I.q ≠ M.toNTM.qA ∧ I.q ≠ M.toNTM.qR ∧
    ∃ x ∈ M.toNTM.δ I.q I.scan,
      (let t0 : Fin M.toNTM.m := ⟨0, M.toNTM.one_le_m⟩
       let opts := M.δ I.q.1 (I.scan t0).1
       let o := opts.getD (if b = true ∧ opts.length = 2 then 1 else 0) (0, 0, Dir.L)
       x.1.1 = o.1 ∧ (x.2.1 t0).1 = o.2.1 ∧ x.2.2 t0 = o.2.2) ∧
      M.toNTM.Moves I x I'

/-- The run of `M` on `w` guided by `s` accepts: some `n ≤ len(s)` guided steps (the `k`th step
by the `k`th digit of `s`) lead from `w̄` to the accepting state. -/
def GuidedAccepts (M : MachM) (s : List Bool) (w : List Bool) : Prop :=
  ∃ n ≤ s.length, ∃ I : Fin (n + 1) → M.toNTM.ID, I 0 = M.toNTM.init w ∧
    (I (Fin.last n)).q = M.toNTM.qA ∧
    ∀ k : Fin n, M.GuidedStep (s.getD k.val false) (I k.castSucc) (I k.succ)

end MachM

/-- `V(i, s, n)` (p. 65). -/
def V (i : ℕ+) (s : List Bool) (n : ℕ+) : Prop :=
  ∃ M : MachM, M.IsT i ∧ M.GuidedAccepts s (binRep n)

/-- The word `a # b # c` over `{0, 1, #}` presenting a triple of positive integers. -/
def tripleWord (a b c : ℕ+) : List Sym3 :=
  binRep3 a ++ [Sym3.hash] ++ binRep3 b ++ [Sym3.hash] ++ binRep3 c

/-- A standard pairing (p. 65): a bijection `t : (ℤ⁺)³ → ℤ⁺` with `t ∈ Π ∩ Π₁`, `t⁻¹ ∈ Π ∩ Π₁`
and each of `a, b, c` bounded by `t(a, b, c)`. -/
def IsStdPairing (t : ℕ+ × ℕ+ × ℕ+ → ℕ+) : Prop :=
  Function.Bijective t ∧
  (∃ F : List Sym3 → List Bool,
    InPiOn (Set.range fun x : ℕ+ × ℕ+ × ℕ+ => tripleWord x.1 x.2.1 x.2.2) F ∧
    InPi1On (Set.range fun x : ℕ+ × ℕ+ × ℕ+ => tripleWord x.1 x.2.1 x.2.2) F ∧
    ∀ a b c, F (tripleWord a b c) = binRep (t (a, b, c))) ∧
  (∃ G : List Bool → List Sym3, InPiOn (numLang Set.univ) G ∧ InPi1On (numLang Set.univ) G ∧
    ∀ a b c, G (binRep (t (a, b, c))) = tripleWord a b c) ∧
  ∀ a b c, a ≤ t (a, b, c) ∧ b ≤ t (a, b, c) ∧ c ≤ t (a, b, c)

/-- `UNIV = {t(i, a, n) : i, a, n ∈ ℤ⁺ and ∃s (len(s) = len(a) and V(i, s, n))}` (p. 65). -/
def UNIV (t : ℕ+ × ℕ+ × ℕ+ → ℕ+) : Set ℕ+ :=
  {x | ∃ i a n : ℕ+, x = t (i, a, n) ∧ ∃ s : List Bool, s.length = len a ∧ V i s n}

/-- `UNIV₁ = {t(i, a, n) : i, a, n ∈ ℤ⁺ and ∃s (len(s) = a and V(i, s, n))}` (p. 65). -/
def UNIV1 (t : ℕ+ × ℕ+ × ℕ+ → ℕ+) : Set ℕ+ :=
  {x | ∃ i a n : ℕ+, x = t (i, a, n) ∧ ∃ s : List Bool, s.length = (a : ℕ) ∧ V i s n}

/-- The set recognized by the clocked machine `T_i^r` (p. 68): the positive integers `n` that
`T_i` accepts within `(len n)^r` steps. -/
def clockedSet (i : ℕ+) (r : ℕ) : Set ℕ+ :=
  {n | ∃ M : MachM, M.IsT i ∧ M.toNTM.AcceptsWithin (binRep n) (len n ^ r)}

/-- The word `i # r` over `{0, 1, #}` presenting the pair `(i, r)` (Theorem 27). -/
def pairWord (i r : ℕ+) : List Sym3 := binRep3 i ++ [Sym3.hash] ++ binRep3 r

end FaginSpectra


