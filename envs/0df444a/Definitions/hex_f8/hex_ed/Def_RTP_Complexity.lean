-- Prove2me | Definitions.hex_f8.hex_ed.Def_RTP_Complexity
-- name    : RTP_Complexity
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T13:08:49.125075+00:00
-- url     : https://prove2.me/theorems/f8ed4da2-4ebe-5e53-8724-413bc53933c8
-- title:
--   The CLIQUE language, deterministic time classes $ \mathrm{DTIME}(t)$, and $\mathrm{P}$
-- statement:
--   The complexity-theoretic vocabulary of the mission, fixed concretely:
--
--   1. **Encoding.** An instance is a bit string. `RTP.unaryLength` counts the leading `true` bits (the vertex count `n`), `RTP.dropUnary` removes them, `RTP.adjacencyBits` reads the section after the first separator, `RTP.decodeGraph n x` is the simple graph on `Fin n` whose edge `{i, j}` is present iff the adjacency bit at position $\min(i,j) \cdot n + \max(i,j)$ is set (so the decoded relation is symmetric and loopless for *every* string; missing bits read `false`), and `RTP.decodeK x` reads the unary block after the adjacency section.
--   2. **The language.** `RTP.CliqueLanguage` is the set of instances with `0 < decodeK x` whose decoded graph contains a clique of exactly `decodeK x` vertices — the CLIQUE problem under this fixed encoding.
--   3. **Time classes.** `RTP.InDTIME t L` says that some Turing machine (Mathlib's bundled `Turing.TM2ComputableInTime`, bit-list input, one-bit output) decides `L`, with running time at most `t` of the input length up to an additive constant `c`. `RTP.InP L` says `L ∈ DTIME(n ^ c)` for some exponent `c` — deterministic polynomial time.
--
--   **Formalization Note.** The additive slack `c` in `InDTIME` absorbs finite exceptional inputs and constant factors, which is what makes `InP` the standard class. No claim is made that the TM2 model computes exactly the functions of other machine models.
-- source:
--   S. A. Cook, "The complexity of theorem-proving procedures", STOC 1971, 151-158, https://doi.org/10.1145/800157.805047.R. M. Karp, "Reducibility among combinatorial problems", Complexity of Computer Computations, Plenum Press (1972), 85-103, https://doi.org/10.1007/978-1-4684-2001-2_9. — the P vs NP question, formalized here for a concrete encoding of CLIQUE over Mathlib Turing machines.

import Mathlib
import Definitions.hex_07.hex_6c.Def_RTP_Ramsey

namespace RTP

/-- The number of leading `true` bits of a list: the unary prefix. -/
def unaryLength : List Bool → ℕ := fun x => (x.takeWhile id).length

/-- The list with its leading `true` bits removed. -/
def dropUnary : List Bool → List Bool := fun x => x.dropWhile id

/-- The adjacency bits of an instance: everything after the unary prefix and its
separator bit. -/
def adjacencyBits : List Bool → List Bool := fun x => (dropUnary x).drop 1

/-- The graph decoded from an instance: on `Fin n` vertices (`n` = unary prefix length),
vertices `i, j` are adjacent iff the bit at position `min(i,j) * n + max(i,j)` of the
adjacency section is set. Taking the minimum first makes the relation symmetric and
loopless by construction; missing bits read as `false`. -/
def decodeGraph (n : ℕ) (x : List Bool) : SimpleGraph (Fin n) where
  Adj i j :=
    i.val ≠ j.val ∧ (adjacencyBits x).getD (min i.val j.val * n + max i.val j.val) false
  symm.symm i j h := ⟨Ne.symm h.1, by rw [min_comm j.val i.val, max_comm j.val i.val]; exact h.2⟩
  loopless.irrefl i h := (h.1 rfl).elim

/-- The clique-size parameter `k` of an instance: the unary block after the adjacency
section and its separator. -/
def decodeK (x : List Bool) : ℕ :=
  unaryLength ((dropUnary x).drop (unaryLength x * unaryLength x + 1))

/-- The CLIQUE decision problem as a language over bit strings. An instance is a string
whose unary prefix of length `n` names the vertex count, followed by a separator, `n * n`
adjacency bits (upper triangle, row-major), a separator, and a unary block of length `k`;
the string is in the language iff the decoded graph contains a clique of size `k`. -/
def CliqueLanguage : Set (List Bool) :=
  {x | 0 < decodeK x ∧ ∃ S : Finset (Fin (unaryLength x)),
    IsKClique (decodeK x) (decodeGraph (unaryLength x) x) S}

/-- A language is in deterministic time `t` when some Turing machine (Mathlib's bundled
two-tape model, bits in, one bit out) decides it within `t` of the input length, up to an
additive constant. -/
def InDTIME (t : ℕ → ℕ) (L : Set (List Bool)) : Prop :=
  ∃ (dec : List Bool → Bool) (M : Turing.TM2ComputableInTime id (fun b => [b]) dec) (c : ℕ),
    (∀ x, dec x = true ↔ x ∈ L) ∧ ∀ x : List Bool, M.time x.length ≤ t x.length + c

/-- A language is in deterministic polynomial time when it is in deterministic time `n ^ c`
for some exponent `c`; the additive slack in `InDTIME` absorbs constant factors. -/
def InP (L : Set (List Bool)) : Prop := ∃ c : ℕ, InDTIME (fun n => n ^ c) L

end RTP


