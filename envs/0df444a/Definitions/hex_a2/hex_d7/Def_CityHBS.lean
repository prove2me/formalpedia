-- Prove2me | Definitions.hex_a2.hex_d7.Def_CityHBS
-- name    : CityHBS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-02T02:13:49.733165+00:00
-- url     : https://prove2.me/theorems/a2d74b31-5828-59fa-894a-837fe445e152
-- title:
--   Lamport one-time signatures and Merkle tree signatures
-- statement:
--   Uniform probability; inverters and `advInv`; Lamport's one-time signature with forgers `LForger` and reduction `lamportRed`; Merkle trees (`root`, `climb`, `authPath`, collision extractor `extract`); generic one-time signatures `OTS`, the $2^d$-leaf Merkle signature scheme with adaptive forgers `MForger`, the history `hist`, win event `mwins`, and the fixed reductions `otsRed` and `crRed`.
-- source:
--   Lamport, Constructing Digital Signatures from a One Way Function, SRI CSL-98, 1979; Merkle, A Certified Digital Signature, CRYPTO 1989, https://doi.org/10.1007/0-387-34805-0_21

import Mathlib

/-!
# Hash-based signatures (Lamport 1979, Merkle 1989)

* Lamport's one-time signature for `ℓ`-bit messages from a function `f : X → Y`.
* Merkle's tree construction of a `2^d`-time signature scheme from any one-time signature
  scheme and a compressing hash `h : Y → Y → Y` (with a leaf hash `g : PK → Y`).

All randomness is uniform over finite types. Security is stated through explicit
reductions, fixed in this file before any function, scheme or adversary.
-/

namespace CityHBS

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## One-way functions -/

/-- An inverter with (nonempty) coins `Ω`. -/
structure Inverter (X Y : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  inv : Ω → Y → X

attribute [instance] Inverter.fintypeΩ Inverter.nonemptyΩ

/-- Inversion advantage: on `y = f x` for uniform `x`, the inverter outputs some preimage
of `y`. -/
noncomputable def advInv {X Y : Type} [Fintype X] (f : X → Y) (B : Inverter X Y) : ℝ :=
  prob (fun w : B.Ω × X => f (B.inv w.1 (f w.2)) = f w.2)

/-! ## Lamport's one-time signature -/

/-- `ℓ`-bit messages. -/
abbrev Msg (ℓ : ℕ) := Fin ℓ → Bool

/-- Lamport secret keys: two preimages per message bit. -/
abbrev LSK (X : Type) (ℓ : ℕ) := Fin ℓ → Bool → X

/-- Lamport public keys. -/
abbrev LPK (Y : Type) (ℓ : ℕ) := Fin ℓ → Bool → Y

/-- Public key of `sk`. -/
def lpk {X Y : Type} {ℓ : ℕ} (f : X → Y) (sk : LSK X ℓ) : LPK Y ℓ := fun i b => f (sk i b)

/-- Lamport signature on `m`: reveal `sk i (m i)` for every `i`. -/
def lsign {X : Type} {ℓ : ℕ} (sk : LSK X ℓ) (m : Msg ℓ) : Fin ℓ → X := fun i => sk i (m i)

/-- Lamport verification. -/
def lverify {X Y : Type} {ℓ : ℕ} (f : X → Y) (pk : LPK Y ℓ) (m : Msg ℓ) (σ : Fin ℓ → X) :
    Prop :=
  ∀ i, f (σ i) = pk i (m i)

/-- A one-time forger against Lamport: on the public key it chooses one message to have
signed, then outputs a message and a signature. -/
structure LForger (X Y : Type) (ℓ : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  query : Ω → LPK Y ℓ → Msg ℓ
  forge : Ω → LPK Y ℓ → (Fin ℓ → X) → Msg ℓ × (Fin ℓ → X)

attribute [instance] LForger.fintypeΩ LForger.nonemptyΩ

/-- The forger wins: its output message differs from the queried one and verifies. -/
def lwins {X Y : Type} {ℓ : ℕ} (f : X → Y) (A : LForger X Y ℓ) (w : A.Ω × LSK X ℓ) : Prop :=
  let pk := lpk f w.2
  let m := A.query w.1 pk
  let o := A.forge w.1 pk (lsign w.2 m)
  o.1 ≠ m ∧ lverify f pk o.1 o.2

/-- One-time unforgeability advantage (uniform secret key). -/
noncomputable def advLamport {X Y : Type} [Fintype X] {ℓ : ℕ} (f : X → Y)
    (A : LForger X Y ℓ) : ℝ :=
  prob (lwins f A)

/-- The public key with entry `(i₀, b₀)` replaced by the challenge `y`. -/
def plant {X Y : Type} {ℓ : ℕ} [DecidableEq Y] (f : X → Y) (sk : LSK X ℓ) (i₀ : Fin ℓ)
    (b₀ : Bool) (y : Y) : LPK Y ℓ :=
  fun i b => if i = i₀ ∧ b = b₀ then y else f (sk i b)

/-- The reduction from Lamport forgery to inverting `f`: guess a position `(i₀, b₀)`, plant
the challenge there, sample the rest of the key, run the forger; give up (output the sampled
entry) if the query needs the planted preimage, otherwise answer it and return the forgery's
entry at `i₀`. -/
def lamportRed {X Y : Type} [Fintype X] [Nonempty X] [DecidableEq Y] {ℓ : ℕ} [NeZero ℓ]
    (f : X → Y) (A : LForger X Y ℓ) : Inverter X Y where
  Ω := A.Ω × Fin ℓ × Bool × LSK X ℓ
  inv w y :=
    let i₀ := w.2.1
    let b₀ := w.2.2.1
    let sk := w.2.2.2
    let pk := plant f sk i₀ b₀ y
    let m := A.query w.1 pk
    if m i₀ = b₀ then sk i₀ b₀ else (A.forge w.1 pk (lsign sk m)).2 i₀

/-! ## Merkle trees -/

/-- Leaves of a depth-`d` tree, addressed by their root-to-leaf path (bit `0` is the top
level; `false` = left). -/
abbrev Leaf (d : ℕ) := Fin d → Bool

/-- The root of the depth-`d` Merkle tree with leaf values `L`, hashing with `h`. -/
def root {Y : Type} (h : Y → Y → Y) : (d : ℕ) → (Leaf d → Y) → Y
  | 0, L => L Fin.elim0
  | d + 1, L => h (root h d fun p => L (Fin.cons false p)) (root h d fun p => L (Fin.cons true p))

/-- Recompute a root from a leaf value `v` at leaf `j` and sibling values `s`
(`s 0` is the top-level sibling). -/
def climb {Y : Type} (h : Y → Y → Y) : (d : ℕ) → Y → Leaf d → (Fin d → Y) → Y
  | 0, v, _, _ => v
  | d + 1, v, j, s =>
    if j 0 then h (s 0) (climb h d v (Fin.tail j) (Fin.tail s))
    else h (climb h d v (Fin.tail j) (Fin.tail s)) (s 0)

/-- The authentication path (sibling values) of leaf `j`. -/
def authPath {Y : Type} (h : Y → Y → Y) : (d : ℕ) → (Leaf d → Y) → Leaf d → (Fin d → Y)
  | 0, _, _ => Fin.elim0
  | d + 1, L, j =>
    Fin.cons (root h d fun p => L (Fin.cons (!(j 0)) p))
      (authPath h d (fun p => L (Fin.cons (j 0) p)) (Fin.tail j))

/-- The collision extractor: walking down from the root, return the first pair of distinct
inputs to `h` that the claimed path and the true tree hash at the same node. -/
def extract {Y : Type} [DecidableEq Y] (h : Y → Y → Y) :
    (d : ℕ) → (Leaf d → Y) → Y → Leaf d → (Fin d → Y) → Option ((Y × Y) × (Y × Y))
  | 0, _, _, _, _ => none
  | d + 1, L, v, j, s =>
    let r := climb h d v (Fin.tail j) (Fin.tail s)
    let sub : Leaf d → Y := fun p => L (Fin.cons (j 0) p)
    let sib := root h d fun p => L (Fin.cons (!(j 0)) p)
    let pa : Y × Y := if j 0 then (s 0, r) else (r, s 0)
    let pb : Y × Y := if j 0 then (sib, root h d sub) else (root h d sub, sib)
    if pa ≠ pb then some (pa, pb) else extract h d sub v (Fin.tail j) (Fin.tail s)

/-! ## Merkle signatures from one-time signatures -/

/-- A one-time signature scheme: key coins `Rk`, public key `pk rk`, signing with the coins
`rk` as secret key, and verification. `sig0` is a fixed signature value (used only as a
placeholder by the reduction). -/
structure OTS where
  Rk : Type
  [fintypeRk : Fintype Rk]
  [nonemptyRk : Nonempty Rk]
  PK : Type
  Msg : Type
  Sig : Type
  sig0 : Sig
  pk : Rk → PK
  sign : Rk → Msg → Sig
  vrfy : PK → Msg → Sig → Prop

attribute [instance] OTS.fintypeRk OTS.nonemptyRk

/-- A forger against a one-time signature scheme: on the public key it asks for at most one
signature (`none` = no query), then outputs a message and a signature. -/
structure OTForger (S : OTS) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  query : Ω → S.PK → Option S.Msg
  forge : Ω → S.PK → Option S.Sig → S.Msg × S.Sig

attribute [instance] OTForger.fintypeΩ OTForger.nonemptyΩ

/-- The one-time forger wins: its message differs from the queried one (if any) and its
signature verifies. -/
def otsWins (S : OTS) (A : OTForger S) (w : A.Ω × S.Rk) : Prop :=
  let pk := S.pk w.2
  let q := A.query w.1 pk
  let o := A.forge w.1 pk (q.map (S.sign w.2))
  (∀ m, q = some m → o.1 ≠ m) ∧ S.vrfy pk o.1 o.2

/-- One-time unforgeability advantage (uniform key coins). -/
noncomputable def advOTS (S : OTS) (A : OTForger S) : ℝ :=
  prob (otsWins S A)

variable (S : OTS) {Y : Type} (d : ℕ)

/-- A Merkle signature: the leaf used, the one-time signature, the one-time public key, and
the authentication path. -/
abbrev MSig := Leaf d × S.Sig × S.PK × (Fin d → Y)

/-- A history entry: leaf, message, and the signature returned. -/
abbrev MEntry := Leaf d × S.Msg × MSig S (Y := Y) d

/-- Merkle verification against root `R`: the one-time signature verifies under the
included public key, and that key (hashed with `g`) climbs to `R` along the path. -/
def mvrfy (h : Y → Y → Y) (g : S.PK → Y) (R : Y) (m : S.Msg) (σ : MSig S (Y := Y) d) : Prop :=
  S.vrfy σ.2.2.1 m σ.2.1 ∧ climb h d (g σ.2.2.1) σ.1 σ.2.2.2 = R

/-- A forger against the Merkle scheme: it makes `q` adaptive queries, each naming a leaf
and a message, seeing the root and all previous answers; then it outputs a forgery. -/
structure MForger where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  q : ℕ
  query : Ω → Y → List (MEntry S (Y := Y) d) → Leaf d × S.Msg
  forge : Ω → Y → List (MEntry S (Y := Y) d) → S.Msg × MSig S (Y := Y) d

attribute [instance] MForger.fintypeΩ MForger.nonemptyΩ

variable {S d}

/-- The history of a run in which the query `(j, m)` is answered by `(j, ans j m, path j)`
where `ans j m` gives the one-time signature and public key, and `L` gives the tree. -/
def hist (h : Y → Y → Y) (A : MForger S (Y := Y) d) (ω : A.Ω) (L : Leaf d → Y)
    (ans : Leaf d → S.Msg → S.Sig × S.PK) : ℕ → List (MEntry S (Y := Y) d)
  | 0 => []
  | k + 1 =>
    let H := hist h A ω L ans k
    let qm := A.query ω (root h d L) H
    H ++ [(qm.1, qm.2, (qm.1, (ans qm.1 qm.2).1, (ans qm.1 qm.2).2, authPath h d L qm.1))]

/-- Honest leaf values for key coins `κ`. -/
def leaves (g : S.PK → Y) (κ : Leaf d → S.Rk) : Leaf d → Y := fun j => g (S.pk (κ j))

/-- Honest answers for key coins `κ`. -/
def honest (κ : Leaf d → S.Rk) : Leaf d → S.Msg → S.Sig × S.PK :=
  fun j m => (S.sign (κ j) m, S.pk (κ j))

/-- The Merkle forger wins: its queries used distinct leaves (the signer never reuses a
one-time key), the forged message was never queried, and the forgery verifies. -/
def mwins (h : Y → Y → Y) (g : S.PK → Y) (A : MForger S (Y := Y) d)
    (w : A.Ω × (Leaf d → S.Rk)) : Prop :=
  let L := leaves g w.2
  let H := hist h A w.1 L (honest w.2) A.q
  let o := A.forge w.1 (root h d L) H
  (H.map (·.1)).Nodup ∧ (∀ e ∈ H, e.2.1 ≠ o.1) ∧ mvrfy S d h g (root h d L) o.1 o.2

/-- Merkle unforgeability advantage (uniform key coins for all leaves). -/
noncomputable def advMerkle (h : Y → Y → Y) (g : S.PK → Y) (A : MForger S (Y := Y) d) : ℝ :=
  prob (mwins h g A)

/-! ### The two reductions -/

/-- Simulated answers with the challenge key planted at leaf `j₀`. -/
def simAns (κ : Leaf d → S.Rk) (j₀ : Leaf d) (pk₀ : S.PK) (σ₀ : S.Sig) :
    Leaf d → S.Msg → S.Sig × S.PK :=
  fun j m => if j = j₀ then (σ₀, pk₀) else (S.sign (κ j) m, S.pk (κ j))

/-- Simulated leaves with the challenge key planted at leaf `j₀`. -/
def simLeaves (g : S.PK → Y) (κ : Leaf d → S.Rk) (j₀ : Leaf d) (pk₀ : S.PK) : Leaf d → Y :=
  fun j => if j = j₀ then g pk₀ else g (S.pk (κ j))

/-- The reduction to the one-time scheme: guess a leaf `j₀`, plant the challenge public key
there, sample the other keys, and run the Merkle forger. Its query is the message of the
forger's first query at `j₀`, or no query if there is none (found by a run that answers
`j₀` with the placeholder `sig0`); its forgery is the one-time part of the Merkle forgery, from a run that answers
`j₀` with the challenge signature. -/
def otsRed (h : Y → Y → Y) (g : S.PK → Y) (A : MForger S (Y := Y) d) : OTForger S where
  Ω := A.Ω × Leaf d × (Leaf d → S.Rk)
  query w pk₀ :=
    ((hist h A w.1 (simLeaves g w.2.2 w.2.1 pk₀) (simAns w.2.2 w.2.1 pk₀ S.sig0) A.q).find?
      (fun e => decide (e.1 = w.2.1))).map (·.2.1)
  forge w pk₀ σ :=
    let L := simLeaves g w.2.2 w.2.1 pk₀
    let o := A.forge w.1 (root h d L)
      (hist h A w.1 L (simAns w.2.2 w.2.1 pk₀ (σ.getD S.sig0)) A.q)
    (o.1, o.2.2.1)

/-- A collision for `h` (two distinct input pairs) or for `g` (two distinct public keys). -/
def IsCollision (h : Y → Y → Y) (g : S.PK → Y) :
    Option ((Y × Y) × (Y × Y) ⊕ S.PK × S.PK) → Prop
  | some (Sum.inl (a, b)) => a ≠ b ∧ h a.1 a.2 = h b.1 b.2
  | some (Sum.inr (a, b)) => a ≠ b ∧ g a = g b
  | none => False

/-- The collision-finding reduction: run the whole Merkle game honestly; if the forged
public key hashes to a leaf value different from the true one, extract an `h`-collision
from its path, otherwise output the forged and the true public key. -/
def crRed [DecidableEq Y] (h : Y → Y → Y) (g : S.PK → Y) (A : MForger S (Y := Y) d)
    (w : A.Ω × (Leaf d → S.Rk)) : Option ((Y × Y) × (Y × Y) ⊕ S.PK × S.PK) :=
  let L := leaves g w.2
  let o := A.forge w.1 (root h d L) (hist h A w.1 L (honest w.2) A.q)
  if g o.2.2.2.1 = L o.2.1 then some (Sum.inr (o.2.2.2.1, S.pk (w.2 o.2.1)))
  else (extract h d L (g o.2.2.2.1) o.2.1 o.2.2.2.2).map Sum.inl

/-- Collision advantage of the reduction `crRed` (uniform coins). -/
noncomputable def advCR [DecidableEq Y] (h : Y → Y → Y) (g : S.PK → Y)
    (A : MForger S (Y := Y) d) : ℝ :=
  prob (fun w : A.Ω × (Leaf d → S.Rk) => IsCollision h g (crRed h g A w))

end CityHBS


