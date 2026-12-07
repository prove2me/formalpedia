-- Prove2me | Definitions.hex_58.hex_65.Def_CityHBS2
-- name    : CityHBS2
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-06T16:35:17.118745+00:00
-- url     : https://prove2.me/theorems/5865c9b3-ad2f-51ac-95cc-7f6612ffa142
-- title:
--   Winternitz, HORS and randomized hash-and-sign signatures
-- statement:
--   Extends `CityHBS` (Lamport and Merkle signatures). Winternitz encoding (`digits`, `checksum`, `wenc`): $\ell_1$ base-$w$ message digits followed by the $\ell_2$ base-$w$ digits of the checksum $\sum_i (w-1-m_i)$. Winternitz one-time signatures `wots f w ℓ₁ ℓ₂` over $f : X \to X$ (chains of length $w-1$), as a `CityHBS.OTS`, with the fixed inversion reduction `wotsRed` (guess a chain and a position, plant the challenge there). HORS few-time signatures (Reyzin–Reyzin 2002): adaptive $r$-time forgers `HORSForger`, signing `hsign`, verification `hvrfy`, history `hhist`, win event `hwins`, advantage `advHORS`; subset-resilience event `Covers` with the fixed reduction `srRed` and advantage `advSR`; inversion reduction `horsRed`. Hash-and-sign with a target-collision-resistant hash: target-collision finders `TCRAdv` and `advTCR`; the scheme `tcrSign S H e` (hash key sampled at key generation, revealed in the signature, signed together with the hash value); fixed reductions `tcrOtsRed` and `tcrRed`.
-- source:
--   https://doi.org/10.1007/0-387-34805-0_21

import Definitions.hex_a2.hex_d7.Def_CityHBS

/-!
# Hash-based signatures II: Winternitz, HORS, and randomized hashing

Builds on `CityHBS` (uniform probability `prob`, inverters `advInv`, generic one-time
signatures `OTS` with forgers `OTForger`, Merkle signatures `MForger`/`advMerkle`).

* Winternitz one-time signatures (Merkle 1989, Winternitz): base-`w` message digits plus a
  base-`w` checksum, one hash chain of length `w - 1` per digit.
* HORS few-time signatures (Reyzin–Reyzin 2002).
* Hash-and-sign with a target-collision-resistant hash and a fresh secret key per
  signature (Bellare–Rogaway 1997, in the spirit of Naor–Yung 1989).

All randomness is uniform over finite types. Every security statement is phrased through
an explicit reduction, fixed in this file before any function, scheme or adversary.
-/

namespace CityHBS2

open CityHBS

/-! ## Winternitz encoding -/

/-- The `ℓ₂` least significant base-`w` digits of `n` (digit `j` has weight `w ^ j`). -/
def digits (w ℓ₂ : ℕ) [NeZero w] (n : ℕ) : Fin ℓ₂ → Fin w :=
  fun j => ⟨n / w ^ (j : ℕ) % w, Nat.mod_lt _ (Nat.pos_of_neZero w)⟩

/-- The Winternitz checksum `∑ᵢ (w - 1 - mᵢ)` of a message of `ℓ₁` base-`w` digits. -/
def checksum {w ℓ₁ : ℕ} (m : Fin ℓ₁ → Fin w) : ℕ :=
  ∑ i, (w - 1 - (m i : ℕ))

/-- The Winternitz encoding: the `ℓ₁` message digits followed by the `ℓ₂` base-`w` digits of
the checksum. -/
def wenc (w ℓ₁ ℓ₂ : ℕ) [NeZero w] (m : Fin ℓ₁ → Fin w) : Fin (ℓ₁ + ℓ₂) → Fin w :=
  Fin.append m (digits w ℓ₂ (checksum m))

/-! ## Winternitz one-time signatures -/

/-- The Winternitz one-time signature scheme over `f : X → X` with `L = ℓ₁ + ℓ₂` chains of
length `w - 1`: the secret key is `sk : Fin L → X`, the public key is `f^[w-1] ∘ sk`, the
signature on `m` is `(f^[bᵢ] (sk i))ᵢ` where `b = wenc m`, and verification checks
`f^[w-1-bᵢ] (σ i) = pk i` for all `i`. -/
noncomputable def wots {X : Type} [Fintype X] [Nonempty X] (f : X → X) (w ℓ₁ ℓ₂ : ℕ)
    [NeZero w] : OTS where
  Rk := Fin (ℓ₁ + ℓ₂) → X
  PK := Fin (ℓ₁ + ℓ₂) → X
  Msg := Fin ℓ₁ → Fin w
  Sig := Fin (ℓ₁ + ℓ₂) → X
  sig0 := fun _ => Classical.arbitrary X
  pk sk := fun i => f^[w - 1] (sk i)
  sign sk m := fun i => f^[(wenc w ℓ₁ ℓ₂ m i : ℕ)] (sk i)
  vrfy pk m σ := ∀ i, f^[w - 1 - (wenc w ℓ₁ ℓ₂ m i : ℕ)] (σ i) = pk i

instance {ℓ₁ ℓ₂ : ℕ} [NeZero ℓ₂] : NeZero (ℓ₁ + ℓ₂) :=
  ⟨by have := NeZero.ne ℓ₂; omega⟩

/-- The reduction from Winternitz forgery to inverting `f`. It guesses a chain `i₀` and a
position `c` on it, plants the challenge `y` at position `c` of chain `i₀` (so that chain's
public key is `f^[w-1-c] y`), and samples the other chains itself. It gives up (outputs the
sampled `sk i₀`) if the forger's query needs a chain value below position `c`; otherwise it
answers it. From a forgery whose digit at `i₀` is below `c` it returns
`f^[c-1-b'] (σ' i₀)`. -/
noncomputable def wotsRed {X : Type} [Fintype X] [Nonempty X] (f : X → X)
    (w ℓ₁ ℓ₂ : ℕ) [NeZero w] [NeZero ℓ₂] (A : OTForger (wots f w ℓ₁ ℓ₂)) : Inverter X X where
  Ω := A.Ω × Fin (ℓ₁ + ℓ₂) × Fin w × (Fin (ℓ₁ + ℓ₂) → X)
  inv ω y :=
    let i₀ := ω.2.1
    let c : ℕ := ω.2.2.1
    let sk := ω.2.2.2
    let pk : Fin (ℓ₁ + ℓ₂) → X := fun i => if i = i₀ then f^[w - 1 - c] y else f^[w - 1] (sk i)
    let sim : (Fin ℓ₁ → Fin w) → Fin (ℓ₁ + ℓ₂) → X := fun m i =>
      if i = i₀ then f^[(wenc w ℓ₁ ℓ₂ m i₀ : ℕ) - c] y else f^[(wenc w ℓ₁ ℓ₂ m i : ℕ)] (sk i)
    let finish : Option (Fin (ℓ₁ + ℓ₂) → X) → X := fun σ =>
      let o := A.forge ω.1 pk σ
      if (wenc w ℓ₁ ℓ₂ o.1 i₀ : ℕ) < c then f^[c - 1 - (wenc w ℓ₁ ℓ₂ o.1 i₀ : ℕ)] (o.2 i₀)
      else sk i₀
    match A.query ω.1 pk with
    | some m => if c ≤ (wenc w ℓ₁ ℓ₂ m i₀ : ℕ) then finish (some (sim m)) else sk i₀
    | none => finish none

/-! ## HORS few-time signatures -/

/-- An `r`-time forger against HORS with `t` secrets and `k` revealed values per signature:
it sees the public key and makes `r` adaptive signing queries, each seeing all previous
answers, then outputs a message and a signature. -/
structure HORSForger (X Y M : Type) (t k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  r : ℕ
  query : Ω → (Fin t → Y) → List (M × (Fin k → X)) → M
  forge : Ω → (Fin t → Y) → List (M × (Fin k → X)) → M × (Fin k → X)

attribute [instance] HORSForger.fintypeΩ HORSForger.nonemptyΩ

/-- HORS signature on `m` under message hash `H : M → Fin k → Fin t`: reveal the secrets
indexed by `H m`. -/
def hsign {X M : Type} {t k : ℕ} (H : M → Fin k → Fin t) (sk : Fin t → X) (m : M) :
    Fin k → X :=
  fun j => sk (H m j)

/-- HORS verification against public key `pk = f ∘ sk`. -/
def hvrfy {X Y M : Type} {t k : ℕ} (f : X → Y) (H : M → Fin k → Fin t) (pk : Fin t → Y)
    (m : M) (σ : Fin k → X) : Prop :=
  ∀ j, f (σ j) = pk (H m j)

/-- The history of the first `n` queries, answered by `sgn`. -/
def hhist {X Y M : Type} {t k : ℕ} (A : HORSForger X Y M t k) (ω : A.Ω) (pk : Fin t → Y)
    (sgn : M → Fin k → X) : ℕ → List (M × (Fin k → X))
  | 0 => []
  | n + 1 =>
    let L := hhist A ω pk sgn n
    let m := A.query ω pk L
    L ++ [(m, sgn m)]

/-- The HORS forger wins: the forged message was never queried and the signature verifies. -/
def hwins {X Y M : Type} {t k : ℕ} (f : X → Y) (H : M → Fin k → Fin t)
    (A : HORSForger X Y M t k) (w : A.Ω × (Fin t → X)) : Prop :=
  let pk : Fin t → Y := fun i => f (w.2 i)
  let L := hhist A w.1 pk (hsign H w.2) A.r
  let o := A.forge w.1 pk L
  (∀ e ∈ L, e.1 ≠ o.1) ∧ hvrfy f H pk o.1 o.2

/-- HORS unforgeability advantage (uniform secret key). -/
noncomputable def advHORS {X Y M : Type} [Fintype X] {t k : ℕ} (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) : ℝ :=
  prob (hwins f H A)

/-- `m` is a fresh message whose index set `H m` is covered by the index sets of the
messages in `Q` (a break of subset resilience of `H`). -/
def Covers {M : Type} {t k : ℕ} (H : M → Fin k → Fin t) (Q : List M) (m : M) : Prop :=
  m ∉ Q ∧ ∀ j, ∃ m' ∈ Q, ∃ j', H m' j' = H m j

/-- The subset-resilience reduction: run the HORS game honestly and output the queried
messages and the forged message. -/
def srRed {X Y M : Type} {t k : ℕ} (f : X → Y) (H : M → Fin k → Fin t)
    (A : HORSForger X Y M t k) (w : A.Ω × (Fin t → X)) : List M × M :=
  let pk : Fin t → Y := fun i => f (w.2 i)
  let L := hhist A w.1 pk (hsign H w.2) A.r
  (L.map (·.1), (A.forge w.1 pk L).1)

/-- Subset-resilience advantage of the reduction `srRed` (uniform coins). -/
noncomputable def advSR {X Y M : Type} [Fintype X] {t k : ℕ} (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) : ℝ :=
  prob (fun w : A.Ω × (Fin t → X) => Covers H (srRed f H A w).1 (srRed f H A w).2)

/-- The reduction from HORS forgery to inverting `f`: guess an index `i₀`, plant the
challenge `y` as public-key entry `i₀`, sample the other secrets, and answer all queries
with the sampled secrets (the entry at `i₀` is wrong, but is only used in runs that reveal
`i₀`). Return the forged value at the first position `j` with `H m* j = i₀`, if any. -/
def horsRed {X Y M : Type} [Fintype X] [Nonempty X] {t k : ℕ} [NeZero t] (f : X → Y)
    (H : M → Fin k → Fin t) (A : HORSForger X Y M t k) : Inverter X Y where
  Ω := A.Ω × Fin t × (Fin t → X)
  inv w y :=
    let i₀ := w.2.1
    let sk := w.2.2
    let pk : Fin t → Y := fun i => if i = i₀ then y else f (sk i)
    let o := A.forge w.1 pk (hhist A w.1 pk (hsign H sk) A.r)
    match (List.finRange k).find? (fun j => decide (H o.1 j = i₀)) with
    | some j => o.2 j
    | none => sk i₀

/-! ## Hash-and-sign with a target-collision-resistant hash -/

/-- A target-collision finder against a keyed hash `H : K → M → Y`: it commits to a target
(or to none) before seeing the key, then outputs a second message given the key. -/
structure TCRAdv (K M : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  target : Ω → Option M
  find : Ω → K → M

attribute [instance] TCRAdv.fintypeΩ TCRAdv.nonemptyΩ

/-- Target-collision advantage (uniform coins and key). -/
noncomputable def advTCR {K M Y : Type} [Fintype K] (H : K → M → Y) (B : TCRAdv K M) : ℝ :=
  prob (fun w : B.Ω × K =>
    ∃ x, B.target w.1 = some x ∧ B.find w.1 w.2 ≠ x ∧ H w.2 (B.find w.1 w.2) = H w.2 x)

/-- Hash-and-sign with randomized hashing: the key generator also samples a hash key `κ`,
kept secret; the signature on `m` is `(κ, σ)` with `σ` a signature of the one-time scheme
`S` on `e (κ, H κ m)`; verification recomputes the hash with the key in the signature. -/
noncomputable def tcrSign (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K]
    (H : K → M → Y) (e : K × Y → S.Msg) : OTS where
  Rk := S.Rk × K
  PK := S.PK
  Msg := M
  Sig := K × S.Sig
  sig0 := (Classical.arbitrary K, S.sig0)
  pk r := S.pk r.1
  sign r m := (r.2, S.sign r.1 (e (r.2, H r.2 m)))
  vrfy pk m σ := S.vrfy pk (e (σ.1, H σ.1 m)) σ.2

/-- The reduction to the underlying one-time scheme: sample the hash key itself, forward
the hashed query, and return the hashed forgery. -/
def tcrOtsRed (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K] (H : K → M → Y)
    (e : K × Y → S.Msg) (A : OTForger (tcrSign S H e)) : OTForger S where
  Ω := A.Ω × K
  query w pk := (A.query w.1 pk).map (fun m => e (w.2, H w.2 m))
  forge w pk σ :=
    let o := A.forge w.1 pk (σ.map (fun s => (w.2, s)))
    (e (o.2.1, H o.2.1 o.1), o.2.2)

/-- The target-collision reduction: sample the one-time key itself, take the forger's query
as the target, and, given the hash key, answer the query honestly and return the forged
message. -/
def tcrRed (S : OTS) {K M Y : Type} [Fintype K] [Nonempty K] (H : K → M → Y)
    (e : K × Y → S.Msg) (A : OTForger (tcrSign S H e)) : TCRAdv K M where
  Ω := A.Ω × S.Rk
  target w := A.query w.1 (S.pk w.2)
  find w κ :=
    (A.forge w.1 (S.pk w.2)
      ((A.query w.1 (S.pk w.2)).map (fun m => (κ, S.sign w.2 (e (κ, H κ m)))))).1

end CityHBS2


