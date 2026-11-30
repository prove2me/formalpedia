-- Prove2me | Definitions.hex_1d.hex_0f.Def_Def_OrderIdealQuotaEndpointHardness
-- name    : Def_OrderIdealQuotaEndpointHardness
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:19:32.223339+00:00
-- url     : https://prove2.me/theorems/1d0f3117-dde9-520a-b2b3-42b3d18a3256
-- title:
--   Machine-level NP, Karp reductions, and encoded two-layer quota instances
-- statement:
--   Def.lean specifies instances by a red-vertex count, exact-red and minimum-blue quotas, and an ordered list of blue objects' two distinct red endpoints; duplicate endpoint pairs represent distinct blue objects. Natural fields use mathlib's binary natural digits, escaped as (true, bit) pairs and terminated by false. The quota language accepts exactly valid decoded instances with an ideal witness. NP uses a polynomial-length Boolean witness, a self-delimiting pairing of input and witness, and an actual mathlib TM2 verifier with a polynomial running-time bound. Karp reductions likewise require an actual mathlib polynomial-time TM2 and equivalence on every input. The NP-completeness statement is an open target; no proof is supplied.
-- source:
--   S03:306

import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Computability.Encoding

namespace OrderIdealQuotaEndpointHardness


/-- A quota instance uses red labels `0,...,n-1`; blue objects are indexed by
their positions in `edges`, so repeated endpoint pairs are allowed and still
denote distinct blue objects. -/
structure QuotaInput where
  redCount : ℕ
  redQuota : ℕ
  blueQuota : ℕ
  edges : List (ℕ × ℕ)

/-- Binary digits are escaped in pairs `(true, digit)` and terminated by a
single `false`; this is a prefix-free token even for the binary code of zero. -/
def encodeNatToken (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [true, b]) ++ [false]

def encodeQuotaInput (I : QuotaInput) : List Bool :=
  let fields := [I.redCount, I.redQuota, I.blueQuota, I.edges.length] ++
    I.edges.flatMap fun e => [e.1, e.2]
  fields.flatMap encodeNatToken

/-- Parse one escaped binary-natural token, returning its digits and suffix. -/
def decodeNatToken : List Bool → Option (List Bool × List Bool)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest => do
      let (digits, suffix) ← decodeNatToken rest
      pure (b :: digits, suffix)
  | true :: [] => none

def decodeFieldsAux : ℕ → List Bool → Option (List ℕ)
  | 0, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, [] => some []
  | fuel + 1, input => do
      let (digits, suffix) ← decodeNatToken input
      let fields ← decodeFieldsAux fuel suffix
      pure (Computability.decodeNat digits :: fields)

def decodeFields (input : List Bool) : Option (List ℕ) :=
  decodeFieldsAux (input.length + 1) input

def decodeEdgePairs : List ℕ → Option (List (ℕ × ℕ))
  | [] => some []
  | u :: v :: rest => do
      let edges ← decodeEdgePairs rest
      pure ((u, v) :: edges)
  | [_] => none

/-- Reject malformed, truncated, or trailing-field encodings. -/
def decodeQuotaInput (input : List Bool) : Option QuotaInput := do
  let fields ← decodeFields input
  match fields with
  | n :: k :: t :: m :: endpoints =>
      if endpoints.length = 2 * m then
        let edges ← decodeEdgePairs endpoints
        if edges.length = m then
          some ⟨n, k, t, edges⟩
        else none
      else none
  | _ => none

def ValidQuotaInput (I : QuotaInput) : Prop :=
  ∀ e ∈ I.edges, e.1 < I.redCount ∧ e.2 < I.redCount ∧ e.1 ≠ e.2

/-- A selected blue index is feasible exactly when both of its endpoints
belong to the selected red set. -/
def QuotaAccepts (I : QuotaInput) : Prop :=
  ∃ red : Finset ℕ, ∃ blue : Finset (Fin I.edges.length),
    red.card = I.redQuota ∧
    (∀ r ∈ red, r < I.redCount) ∧
    I.blueQuota ≤ blue.card ∧
    ∀ b ∈ blue,
      let e := I.edges.getD b.val (0, 0)
      e.1 ∈ red ∧ e.2 ∈ red

/-- Invalid encodings are no-instances, rather than being interpreted by a
default graph or quota. -/
def QuotaLanguage (input : List Bool) : Prop :=
  ∃ I, decodeQuotaInput input = some I ∧ ValidQuotaInput I ∧ QuotaAccepts I

/-- Standard self-delimiting input/witness pairing over the Boolean alphabet:
each input bit is escaped as `(true, bit)`, followed by the lone delimiter
`false`, then the unmodified witness. -/
def encodeInputWitness (input witness : List Bool) : List Bool :=
  (input.flatMap fun b => [true, b]) ++ (false :: witness)

/-- NP over Boolean strings, with a genuine mathlib TM2 verifier and an
explicit polynomial bound on witness length. -/
def IsNP (language : List Bool → Prop) : Prop :=
  ∃ verifier : List Bool → Bool, ∃ bound : Polynomial ℕ,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) Computability.encodeBool verifier) ∧
    ∀ input, language input ↔
      ∃ witness, witness.length ≤ bound.eval input.length ∧
        verifier (encodeInputWitness input witness) = true

/-- A Karp reduction is represented by an actual mathlib polynomial-time TM2
computing its Boolean-string output, with language equivalence on every input. -/
def HasKarpReduction (source : List Bool → Prop)
    (target : List Bool → Prop) : Prop :=
  ∃ reduction : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime
      (fun x : List Bool => x) (fun x : List Bool => x) reduction) ∧
    ∀ input, source input ↔ target (reduction input)

/-- The machine-level NP-completeness claim: the concrete quota language is
in NP and every NP language has a polynomial-time many-one reduction to it. -/
def QuotaNPCompleteStatement : Prop :=
  IsNP QuotaLanguage ∧
    ∀ language : List Bool → Prop, IsNP language →
      HasKarpReduction language QuotaLanguage

end OrderIdealQuotaEndpointHardness


