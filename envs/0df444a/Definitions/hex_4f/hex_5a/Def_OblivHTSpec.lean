-- Prove2me | Definitions.hex_4f.hex_5a.Def_OblivHTSpec
-- name    : OblivHTSpec
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-11T12:29:10.243263+00:00
-- url     : https://prove2.me/theorems/4f5a5ddc-b1a5-5315-9b15-f22907adc04f
-- title:
--   White-box hash-table sub-table interfaces (CuckooSpec, BinSpec)
-- statement:
--   Shared vocabulary for OptORAMa hash-table composition: two-choice hash `hsh`, cuckoo good event `GoodC`, and two white-box sub-table interfaces stated on the machine's run law. `CuckooSpec`: stash set a relabelling-equivariant function of the hash vector, Build law with fixed trace representing the table minus stashed elements in input order, exported stash cells holding exactly the stashed elements, deterministic Lookup with hash-determined trace, fixed-trace Extract. `BinSpec`: Build averaged over input order yields uniform layout coins and stash permutation independent of the trace; layout and stash placement depend only on the hash vector, are relabelling-equivariant and place each real element exactly once; canonical stash encodings; Lookup as above; Extract via coins and a bijective slot map. Both take a hash-oracle map Hk so retagged tables are covered.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT)

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

-- Rationale: shared vocabulary (two-choice hash, cuckoo good event, layouts) and the two white-box sub-table interfaces that CombHT's composite security proof consumes, so the heavy sub-table proofs can be published separately.

/-!
# White-box hash-table interfaces (proposed published definitions, `Def_OblivHTSpec`)

Two sub-table interfaces stated at the level of the machine's run law, for callers that embed a
hash table as a sub-machine and need more than the black-box `HTSecureX` (CombHT visits a
data-dependent bin per Lookup, so bins receive a history-dependent number of lookups).

* `hsh j O k`: the two bins `(O(k,0,0) mod 2^j, O(k,1,0) mod 2^j)` of key `k` (two-choice hashing).
* `GoodC j s O I`: the real elements of `I` have a cuckoo assignment to the bins of their keys with
  at most `s` elements unassigned.
* Both interfaces take a hash-oracle map `Hk` (`id`, or `(· ∘ tagF τ b)` for a retagged table): the
  table runs with the oracle `O` and hashes with `Hk O`.
* `CuckooSpec`: the stash set is `St (hvec (hsh j O) I)`, a relabelling-equivariant function of the
  hash vector; Build from `loadArr (I ∘ π)` is a law `μ` with a fixed trace `tb` whose final
  states represent the table `dropS St I ∘ π` (stashed indices removed, input order kept) and
  whose exported stash cells `[3n, 3n + 3m)` hold exactly the elements of `St`, `|St| ≤ m`;
  Lookup of `k` (command `1` or `2`) is deterministic with trace `LT (hsh j O k)`, answers from the
  table and removes `k`; Lookup `⊥` has trace `LT b` with `b` uniform; Extract has the fixed trace
  `te` and outputs the table in order.
* `BinSpec`: Build averaged over the input order is a law over (layout coins `l`, stash
  permutation `σ`, trace, state) with `(l, σ)` uniform and independent of the trace (law `ν`); the
  layout `lay (hvec (hsh j O) I) l` and the stash placement `stp (hvec (hsh j O) I) l ∘ σ` depend on
  the input only through its hash vector, relabel equivariantly (`act`), and place each real element
  exactly once; every Build run ends with the exported stash cells `[3n, 3n + 3m)` holding canonical
  encodings (`encElem` of the record they decode to; so, with `build`, the cells are
  `encElem ∘ placeArr I (stp … ∘ σ)`); Lookup / `⊥` as above (command `1`); Extract draws coins
  `z ~ κE (marks)` and outputs slot `θ' marks z p` at position `p`, `θ'` a bijection from some
  positions onto the occupied slots.
-/

set_option autoImplicit false

namespace OblivHTSpec

open OblivRAM OblivHT OblivHT2

variable {w n K : ℕ}

/-- A pair of bins of `2^j` bins each. -/
abbrev Bins (j : ℕ) := Fin (2 ^ j) × Fin (2 ^ j)

/-- The two bins of key `k`: the oracle at `(k, 0, 0)` and `(k, 1, 0)`, reduced mod `2^j`. -/
def hsh (j : ℕ) (O : Oracle w) (k : Word w) : Bins j :=
  (⟨(O ![k, Word.zero w, Word.zero w]).val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩,
   ⟨(O ![k, Word.ofNat w 1, Word.zero w]).val % 2 ^ j, Nat.mod_lt _ (Nat.two_pow_pos j)⟩)

/-- The key of an element (`0` for a dummy). -/
def keyOf : Elem w → Word w
  | some (k, _) => k
  | none => Word.zero w

/-- A cuckoo assignment of the real elements of `I`, at most `s` of them unassigned. -/
def GoodC (j s : ℕ) (O : Oracle w) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) →
      asg i = none ∨ asg i = some (hsh j O k).1 ∨ asg i = some (hsh j O k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s

/-- The input with the indices in `St` removed. -/
def dropS (St : Finset (Fin n)) (I : Fin n → Elem w) : Fin n → Elem w :=
  fun i => if i ∈ St then none else I i

/-- The hash pairs of the real elements of `I` (`none` for dummies). -/
def hvec {j : ℕ} (F : Word w → Bins j) (I : Fin n → Elem w) : Fin n → Option (Bins j) :=
  fun i => (I i).map fun kv => F kv.1

/-- The indices placed by a placement. -/
noncomputable def placedSet {m : ℕ} (s : Fin m → Option (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i => Placed s i)

/-- Relabel a placement by a permutation of the input indices. -/
def relab {m : ℕ} (γ : Equiv.Perm (Fin n)) (A : Fin m → Option (Fin n)) : Fin m → Option (Fin n) :=
  Option.map γ.symm ∘ A

/-- Occupied slots of a table with layout `ℓ` and contents `X`. -/
def marks {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w) : Fin L → Bool :=
  fun t => ((ℓ t).bind X).isSome

/-- Number of marked slots. -/
def cntM {L : ℕ} (mk : Fin L → Bool) : ℕ := (Finset.univ.filter fun t => mk t = true).card

/-- Extract output: position `p` shows the element in slot `θ p`. -/
def outArr {L : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (θ : Fin n → Option (Fin L)) : Fin n → Elem w :=
  fun p => ((θ p).bind ℓ).bind X

/-- A valid layout: table slots and stash slots hold each real element exactly once. -/
def LayOK {L m₁ : ℕ} {β : Type*} (hv : Fin n → Option β) (ℓ : Fin L → Option (Fin n))
    (s : Fin m₁ → Option (Fin n)) : Prop :=
  (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') ∧
  (∀ p q i, s p = some i → s q = some i → p = q) ∧
  (∀ t p i, ℓ t = some i → s p = some i → False) ∧
  (∀ i, (hv i).isSome ↔ ((∃ t, ℓ t = some i) ∨ (∃ p, s p = some i)))

/-- For every coin outcome in the support, the output-position map is a bijection from some
positions onto the occupied slots. -/
def ThetaOK2 {L : ℕ} {Z : Type} (κE : (Fin L → Bool) → PMF Z)
    (θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)) : Prop :=
  ∀ mk, cntM mk ≤ n → ∀ z ∈ (κE mk).support,
    (∀ p q t, θ' mk z p = some t → θ' mk z q = some t → p = q) ∧
    (∀ p t, θ' mk z p = some t → mk t = true) ∧
    (∀ t, mk t = true → ∃ p, θ' mk z p = some t)

/-- Cuckoo-style sub-table with `m` exported stash slots, hash `hsh j (Hk O)` (`Hk` the hash
oracle seen by the table: `id` for a plain table, `(· ∘ tagF τ b)` for a retagged one), good event
`GoodC j s (Hk O)`, stash set `St (hvec (hsh j (Hk O)) I)` (a relabelling-equivariant function of the hash vector), build
trace `tb`, extract trace `te`, lookup traces `LT`. -/
structure CuckooSpec (M : Machine w K) (Hk : Oracle w → Oracle w) (fuel j m s : ℕ)
    (Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (St : (Fin n → Option (Bins j)) → Finset (Fin n))
    (tb te : Trace) (LT : Bins j → Trace) : Prop where
  equiv : ∀ (γ : Equiv.Perm (Fin n)) hv i, i ∈ St (hv ∘ ⇑γ) ↔ γ i ∈ St hv
  stash : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → GoodC j s (Hk O) I →
    (St (hvec (hsh j (Hk O)) I)).card ≤ m ∧ ∀ i ∈ St (hvec (hsh j (Hk O)) I), I i ≠ none
  build : ∀ (O : Oracle w) (I : Fin n → Elem w) (π : Equiv.Perm (Fin n)), DistinctKeys I →
    GoodC j s (Hk O) I → ∃ μ : PMF (Regs w K × Mem w),
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)) =
        μ.map (fun x => some (x.1, x.2, tb)) ∧
      ∀ x ∈ μ.support, Rep O (dropS (St (hvec (hsh j (Hk O)) I)) I ∘ π) x.1 x.2 ∧
        ∃ A : Fin m → Option (Fin n), (∀ p q i, A p = some i → A q = some i → p = q) ∧
          (∀ i, i ∈ St (hvec (hsh j (Hk O)) I) ↔ ∃ p, A p = some i) ∧
          readArrAt (3 * n) m x.2 = placeArr I A
  lookup : ∀ (O : Oracle w) X r m (k c : Word w), (c = Word.ofNat w 1 ∨ c = Word.ofNat w 2) →
    Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r ![Word.ofNat w 1, k, c]) m = PMF.pure (some (r', m', LT (hsh j (Hk O) k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) X r m, Rep O X r m →
    ∃ f : Bins j → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) X r m, Rep O X r m → ∃ r' m',
    M.run O fuel (setIn r extractCmd) m = PMF.pure (some (r', m', te)) ∧ readArr n m' = X
  regs : ∀ (O : Oracle w) X r m, Rep O X r m → Rep O X (fun _ => Word.zero w) m

/-- Bin-style sub-table (`L` table slots, `m` exported stash slots, layout coins `Λ`), hash
`hsh j (Hk O)`, good event `GoodC j s (Hk O)`. -/
structure BinSpec (M : Machine w K) (Hk : Oracle w → Oracle w) (fuel j m s L : ℕ)
    (Λ : Type) [Fintype Λ] [Nonempty Λ] (act : Equiv.Perm (Fin n) → Equiv.Perm Λ)
    (lay : (Fin n → Option (Bins j)) → Λ → Fin L → Option (Fin n))
    (stp : (Fin n → Option (Bins j)) → Λ → Fin m → Option (Fin n))
    (ν : PMF Trace) (Z : Type) (κE : (Fin L → Bool) → PMF Z)
    (θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L))
    (Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop)
    (te : Trace) (LT : Bins j → Trace) : Prop where
  valid : ∀ hv l, LayOK hv (lay hv l) (stp hv l)
  equiv : ∀ (γ : Equiv.Perm (Fin n)) hv l,
    lay (hv ∘ γ) (act γ l) = relab γ (lay hv l) ∧ stp (hv ∘ γ) (act γ l) = relab γ (stp hv l)
  theta : ThetaOK2 κE θ'
  build : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I →
    GoodC j s (Hk O) I → ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (hvec (hsh j (Hk O)) I) x.1.1) (dropS (placedSet (stp (hvec (hsh j (Hk O)) I) x.1.1)) I)
          x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m x.2.2.2 = placeArr I (stp (hvec (hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2)
  stashEnc : ∀ (O : Oracle w) (I : Fin n → Elem w), DistinctKeys I → GoodC j s (Hk O) I →
    ∀ (π : Equiv.Perm (Fin n)) (r : Regs w K) (mem : Mem w) (t : Trace),
      some (r, mem, t) ∈
        (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).support →
      ∀ (i : Fin m) (c : Fin 3),
        mem (3 * n + 3 * i.val + c.val) = encElem (readArrAt (3 * n) m mem i) c
  lookup : ∀ (O : Oracle w) ℓ X r m (k : Word w), Rep O ℓ X r m → ∃ r' m',
    M.run O fuel (setIn r (lookupCmd (some k))) m = PMF.pure (some (r', m', LT (hsh j (Hk O) k))) ∧
      answer r' = idealAnswer X (some k) ∧ Rep O ℓ (unvisited X [some k]) r' m'
  lookupNone : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m →
    ∃ f : Bins j → Regs w K × Mem w,
      M.run O fuel (setIn r (lookupCmd none)) m =
        (PMF.uniformOfFintype _).map (fun b => some ((f b).1, (f b).2, LT b)) ∧
      ∀ b, answer (f b).1 = none ∧ Rep O ℓ X (f b).1 (f b).2
  extract : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m → ∃ g : Z → Regs w K × Mem w,
    M.run O fuel (setIn r extractCmd) m =
      (κE (marks ℓ X)).map (fun z => some ((g z).1, (g z).2, te)) ∧
    ∀ z ∈ (κE (marks ℓ X)).support,
      readArr n (g z).2 = outArr ℓ X (θ' (marks ℓ X) z)
  regs : ∀ (O : Oracle w) ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m

end OblivHTSpec


