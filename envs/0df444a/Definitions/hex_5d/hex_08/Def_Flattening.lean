-- Prove2me | Definitions.hex_5d.hex_08.Def_Flattening
-- name    : Flattening
-- status  : Definition
-- author  : @zangetsu
-- created : 2026-12-18T01:00:03.669494+00:00
-- url     : https://prove2.me/theorems/5d0879de-bfbc-5ab8-902c-d90cc7edc4cd
-- title:
--   Adaptive strategies, envelopes, and flattening over finite types
-- statement:
--   Finite adaptive strategies over query and answer types: answer histories, decision paths and trees, the query envelope, path counts, and the flattened run that asks the whole envelope and replays offline. This bundle is the definition layer of the flattening theorem; no claim about $P$ versus $NP$ is made or needed.
-- source:
--   PvNP-Lean (LeanReceipts project), lean/Flattening.lean whole file, https://github.com/IsaiahN/PvNP-Lean/blob/cc093e1acdc0346a92866878f49a9414ba345157/lean/Flattening.lean; programme record Run 1495; summary paper v11, doi:10.5281/zenodo.25345243

-- Generated from Flattening.lean by skeleton subtraction: Node and Inline theorem spans
-- deleted; Def-material and def-embedded declarations kept verbatim (namespace kept).
-- Project imports rewritten to Def bundles; Mathlib imports are the union over the closure.
import Mathlib.Tactic

/-!
# Flattening - THE FLATTENING LEMMA: POLY ENVELOPE + POLY PATH COUNT => ADAPTIVITY IS NOT LOAD-BEARING

THE ONE QUESTION: when is a reduction's ADAPTIVITY load-bearing? The answer this
file kernel-checks: if the query ENVELOPE is small (polynomial) and the number of
answer PATHS is small (polynomial), then there is a NONADAPTIVE reduction with
the SAME OUTPUT on every path - the adaptive schedule can be flattened, and the
flattening asks at most one query per reachable history.

THE FIGURES (the corridor's voice): the adaptive-schedule room at Run 1475 wrote
a concrete schedule and REFUSED it by this lemma. The refusal is the point: a
schedule that asks its next query only after seeing an answer is a tree of
answer paths; if the tree is small and every query ever asked lies in a small
envelope, then asking the WHOLE envelope up front - nonadaptively - and
replaying the adaptive run offline on the recorded answers reproduces the
adaptive output EXACTLY. The adaptivity bought nothing the envelope did not
already pay for.

WHAT THIS FILE IS: a fully finite, self-contained toy model in the corridor's
style (`TwoCurrencies`, `HillAssemblySpec`): every run is a decidable recursion
with explicit fuel, the main theorems hold for ARBITRARY types `Q A B` with an
explicit finite answer alphabet `as : List A`, and the toy facts are closed by
`decide`.

THE ENVELOPE IS A LIST, NOT A SET (no `eraseDups`): `envelopeL` records every
query asked along every reachable history, WITH REPETITION. That is the honest
object a flattening schedule asks, and its length is the query count the lemma
bounds; the number of DISTINCT queries is at most that length. Nothing is
deduplicated.

WHAT IS PROVED (exactly what the file contains).
- THE MODEL: an oracle `O : Q → A`; an adaptive strategy (`next : List A →
  Option Q` reads the answer history, `out : List A → B` reads the final one);
  the adaptive RUN by recursion (with fuel); its OUTPUT.
- THE REPLAY: `replay` runs the strategy against a PARTIAL answer table
  `Q → Option A`, stuck exactly when the table does not know the next query.
  `replay_full`: against the full table `fun q => some (O q)` the replay IS the
  adaptive run - every history, every fuel. This needs no envelope at all.
- THE ENVELOPE AND THE PATH COUNT: `pathsL as i` is the list of answer
  histories of exactly `i` steps over the answer alphabet `as`; `treeL as n` is
  every reachable history of `≤ n` steps (THE PATH COUNT is its length, and it
  is duplicate-free - `treeL_nodup`); `envelopeL as n` is every query asked from
  a reachable history (THE ENVELOPE). Every history at depth `i` has length `i`;
  extending a reachable history along an asked query stays reachable.
- THE FLATTENING THEOREM: for every oracle `O`, if a fixed query list `L` covers
  the envelope then the flattened run - ask `L` nonadaptively, replay offline -
  returns `some` of the adaptive output (`flattening_of_covers`); in particular
  with `L` the envelope itself (`flattening`). The query list is a function of
  `L` alone, never of the oracle's answers (`queryPhase_nonadaptive`).
- THE ARITHMETIC: the flattened query count is `|envelopeL|`; it is at most the
  path count `|treeL|` (one query per history), which is at most the path count
  times the per-path query bound `n + 1`, and at most `sum_{i ≤ n} |as|^i`.
- THE TOY: `Q = Fin 3`, `A = Bool`, a three-query strategy whose envelope is
  `[0, 1, 2]` and whose tree has seven distinct histories; the adaptive and
  flattened runs are exhibited for two oracles and the equality checked by
  `decide`.

WHAT IS NOT PROVED (named, never claimed): nothing here is asymptotic, nothing
here is a claim about a real reduction, a machine model, or P vs NP. The real
lemma speaks of a POLYNOMIAL envelope and a POLYNOMIAL path count as functions
of an input length; here both are literally finite lists at a fixed fuel `n`,
and the "polynomial" reading is the arithmetic of Section 4, not a complexity
class. The real reduction queries an infinite oracle; here the answer alphabet
is the finite list `as` (assumed to cover `A`). The proof SHAPE - replay on
recorded answers, no classical choice - is what is certified.

THE HONEST SCOPE: the flattening is an identity of OUTPUTS, not of costs; the
flattened schedule asks every envelope query even on the paths that needed two.
That is the price the lemma names, and it is bounded by the path count times the
per-path bound. Circle.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace Flattening

/-! ### 0. THE MODEL: ORACLES, ADAPTIVE STRATEGIES, RUNS -/

variable {Q A B : Type}

/-- An oracle: a function from queries to answers. The only thing a run may
learn about it is the answer to a query it actually asks. -/
abbrev Oracle (Q A : Type) : Type := Q → A

/-- An ADAPTIVE strategy: `next` reads the answer history and returns the next
query (or `none`, stop); `out` reads the final history and returns the output.
The adaptivity is exactly the `List A` argument of `next`. -/
structure Adaptive (Q A B : Type) where
  next : List A → Option Q
  out : List A → B

/-- The adaptive run against `O`, from history `h`, with `n` steps of fuel: ask
the next query (if any) and append the oracle's answer, `n` times or until the
strategy stops. Fuel makes the recursion structural - every run here is
finite. -/
def runFrom (s : Adaptive Q A B) (O : Oracle Q A) : Nat → List A → List A
  | 0, h => h
  | n + 1, h =>
    match s.next h with
    | none => h
    | some q => runFrom s O n (h ++ [O q])

/-- The full adaptive run against `O`. -/
def run (s : Adaptive Q A B) (O : Oracle Q A) (n : Nat) : List A :=
  runFrom s O n []

/-- The adaptive OUTPUT against `O`. -/
def runOut (s : Adaptive Q A B) (O : Oracle Q A) (n : Nat) : B :=
  s.out (run s O n)

/-- Replay the strategy against a (possibly partial) answer table: `none` means
the table does not know that query and the replay is stuck. This is the offline
half of the flattened run. -/
def replay (s : Adaptive Q A B) (T : Q → Option A) : Nat → List A → Option (List A)
  | 0, h => some h
  | n + 1, h =>
    match s.next h with
    | none => some h
    | some q =>
      match T q with
      | none => none
      | some a => replay s T n (h ++ [a])



/-! ### 1. THE NONADAPTIVE QUERY PHASE AND THE FLATTENED RUN

The flattened reduction has two halves: a NONADAPTIVE query phase (ask every
query of a fixed list, in order, record the answers) and the offline replay.
The query list is the input - no answer ever influences a later query. -/

variable [DecidableEq Q]



/-- The table the query phase builds: every queried `q` answered by `O`. -/
def table (O : Oracle Q A) (L : List Q) : Q → Option A :=
  fun q => if q ∈ L then some (O q) else none

/-- The FLATTENED run: query the fixed list `L` once, then replay offline. -/
def flatRun (s : Adaptive Q A B) (O : Oracle Q A) (L : List Q) (n : Nat) : Option B :=
  (replay s (table O L) n []).map s.out







/-! ### 2. THE ANSWER TREE AND THE ENVELOPE

`as : List A` is the answer alphabet (a finite list covering `A`). `pathsL as i`:
the answer histories of exactly `i` steps. `treeL as n`: every reachable history
of at most `n` steps - its length is THE PATH COUNT. `envelopeL as n`: every
query asked from a history in the tree - THE ENVELOPE, with repetition. -/

/-- The query the strategy asks at `h`, as a list (empty if it stops). -/
def queryAtL (s : Adaptive Q A B) (h : List A) : List Q :=
  match s.next h with
  | none => []
  | some q => [q]

/-- The histories reachable in one more step from `h`: every answer `a ∈ as`
appended to `h`, if the strategy asks a query at `h`; nothing if it stops. (The
query VALUE is not needed to extend - every answer of the alphabet is
possible.) -/
def stepL (s : Adaptive Q A B) (as : List A) (h : List A) : List (List A) :=
  match s.next h with
  | none => []
  | some _ => as.map (fun a => h ++ [a])

/-- The answer histories of exactly `i` steps: `[]` at depth 0; one step
extended along every answer of the alphabet at depth `i + 1`. -/
def pathsL (s : Adaptive Q A B) (as : List A) : Nat → List (List A)
  | 0 => [[]]
  | i + 1 => (pathsL s as i).flatMap (stepL s as)

/-- The reachable histories of at most `n` steps. Its length is THE PATH
COUNT. -/
def treeL (s : Adaptive Q A B) (as : List A) (n : Nat) : List (List A) :=
  (List.range (n + 1)).flatMap (pathsL s as)

/-- THE ENVELOPE: every query asked from a reachable history of at most `n`
steps, with repetition. Its length is the flattened schedule's query count. -/
def envelopeL (s : Adaptive Q A B) (as : List A) (n : Nat) : List Q :=
  (treeL s as n).flatMap (queryAtL s)























/-! ### 3. THE FLATTENING THEOREM -/









/-! ### 4. THE PATH-COUNT / ENVELOPE ARITHMETIC

The flattened query count is `|envelopeL|`. The envelope is at most the tree (one
query per history), the tree is at most the path count times the per-path bound
`n + 1`, and at most the geometric sum `sum_{i ≤ n} |as|^i`. -/























/-! ### 4b. THE PATH COUNT IS A COUNT: `treeL` is duplicate-free -/















/-! ### 5. THE TOY: `Q = Fin 3`, `A = Bool`, an adaptive strategy whose envelope
is `[0, 1, 2]` and whose tree has seven distinct histories - the adaptive and
flattened runs exhibited, the equality checked by `decide`. -/

namespace Toy

/-- The toy query type. -/
abbrev Q3 : Type := Fin 3

/-- The toy strategy: ask `0`; then `1` if the answer was `true`, `2` if it was
`false`; stop after the second answer. -/
def toyNext : List Bool → Option Q3
  | [] => some 0
  | [true] => some 1
  | [false] => some 2
  | _ => none

/-- The toy output: "every answer was true". -/
def toyOut (h : List Bool) : Bool := h.all id

/-- The toy adaptive strategy. -/
def toyS : Adaptive Q3 Bool Bool := ⟨toyNext, toyOut⟩

/-- The answer alphabet: both Booleans. -/
def toyAs : List Bool := [true, false]



































end Toy

/-! ### 6. THE NAMED GAPS (remarks - never claimed)

(a) THE ASYMPTOTICS: the real lemma speaks of polynomial envelope and
    polynomial path count as functions of an input length. Here both are
    literal finite lists at a fixed fuel `n`, and the "polynomial" reading is
    the arithmetic of Section 4 (`|envelope| ≤ sum |as|^i`), not a complexity
    class.
(b) THE INFINITE ORACLE: the real reduction queries an infinite oracle; here
    the answer alphabet is the finite list `as` (assumed to cover `A`). The
    flattening identity itself is proved for an arbitrary oracle `O : Q → A`.
(c) THE ENVELOPE IS A LIST: `envelopeL` keeps repetitions (no `eraseDups`), so
    its length bounds the number of DISTINCT queries from above; `toy_envelope`
    shows the toy's envelope is exactly `[0, 1, 2]`, no repetition.
(d) THE OUTPUT IDENTITY IS NOT A COST IDENTITY: the flattened run asks every
    envelope query; the adaptive run may ask fewer. The outputs agree, the
    query counts need not (`toy_overhead`).
(e) THE TWO-GRADE DISCIPLINE: no theorem here claims P = NP, P != NP, or
    anything about a real reduction's complexity. The formal grade stays open;
    this file certifies the SHAPE of the flattening argument.
-/

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited)

THE EXPECTATION: everything here is finite/definitional and constructive - the
corridor's clean standard [propext, Quot.sound] or cleaner, 0 sorryAx, no
Classical.choice. -/



end Flattening


