-- Prove2me | Definitions.hex_67.hex_7a.Def_CityEtM
-- name    : CityEtM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-02T19:35:13.653527+00:00
-- url     : https://prove2.me/theorems/677ac3f6-b0d9-5e6d-9532-04e93fab91d7
-- title:
--   Encrypt-then-MAC: IND-CPA, IND-CCA, INT-CTXT and SUF-CMA
-- statement:
--   Uniform probability on finite types; adaptive oracle computations `OComp` run against stateful oracles; symmetric encryption schemes `SE` and deterministic MACs `MAC`; the Encrypt-then-MAC composition `EtM`; IND-CPA (left-or-right), IND-CCA, INT-CTXT and single-forgery SUF-CMA games with challenger-enforced query budgets and per-query encryption coins; and the fixed reductions `cpaRed`, `cpaOfCca`, `intOfCca`, `intRed`.
-- source:
--   Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025

import Mathlib

/-!
# Encrypt-then-MAC (Bellare–Namprempre 2000)

* Symmetric encryption schemes `SE` and deterministic MACs `MAC`.
* Adaptive oracle adversaries are finite trees of oracle queries (`OComp`), run against a
  stateful oracle (`OComp.run`). Every adversary has a finite coin set `Ω`.
* Games: IND-CPA (left-or-right, at most `qE` encryption queries), IND-CCA (additionally at
  most `qD` decryption queries; challenge ciphertexts decrypt to `none`), INT-CTXT (at most
  `qE` encryption and `qV` verification queries) and single-forgery SUF-CMA for MACs.
  Encryption queries beyond the budget are answered with `none`; decryption or verification
  queries beyond the budget are answered with `none`/`false` and never count as a win.
* The Encrypt-then-MAC composition `EtM` and four explicit reductions, all fixed in this
  file before any scheme or adversary.

All randomness is uniform over finite types. The `i`-th encryption query of a game uses
coins `r i`, where `r : Fin qE → ρ` is uniform.
-/

namespace CityEtM

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`,
returning a value of type `α`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- An oracle adversary: finite coins `Ω` and, for each coin value, an oracle computation. -/
structure OAdv (Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → OComp Q R α

attribute [instance] OAdv.fintypeΩ

/-! ## Schemes -/

/-- A symmetric encryption scheme with keys `K`, encryption coins `ρ`, messages `M` and
ciphertexts `C`. Decryption returns `none` on rejection. -/
structure SE where
  K : Type
  ρ : Type
  M : Type
  C : Type
  [fintypeK : Fintype K]
  [fintypeρ : Fintype ρ]
  [decEqC : DecidableEq C]
  enc : K → M → ρ → C
  dec : K → C → Option M

attribute [instance] SE.fintypeK SE.fintypeρ SE.decEqC

/-- A deterministic message authentication code on messages `C`, with keys `Kt` and tags
`T`. -/
structure MAC (C : Type) where
  Kt : Type
  T : Type
  [fintypeKt : Fintype Kt]
  [decEqT : DecidableEq T]
  tag : Kt → C → T
  vrfy : Kt → C → T → Bool

attribute [instance] MAC.fintypeKt MAC.decEqT

/-- Encrypt-then-MAC: encrypt with `Sc`, then tag the ciphertext with `Mac`. Decryption
first verifies the tag. -/
abbrev EtM (Sc : SE) (Mac : MAC Sc.C) : SE where
  K := Sc.K × Mac.Kt
  ρ := Sc.ρ
  M := Sc.M
  C := Sc.C × Mac.T
  enc k m r := (Sc.enc k.1 m r, Mac.tag k.2 (Sc.enc k.1 m r))
  dec k ct := if Mac.vrfy k.2 ct.1 ct.2 then Sc.dec k.1 ct.1 else none

/-! ## IND-CPA -/

/-- Left-or-right encryption oracle with challenge bit `b`; state = number of encryption
queries so far. -/
def cpaO (Sc : SE) (qE : ℕ) (k : Sc.K) (r : Fin qE → Sc.ρ) (b : Bool) :
    ℕ → Sc.M × Sc.M → Option Sc.C × ℕ := fun i mm =>
  if h : i < qE then (some (Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩)), i + 1)
  else (none, i)

/-- Output of the IND-CPA game with challenge bit `b`. -/
def cpaOut (Sc : SE) (qE : ℕ) (A : OAdv (Sc.M × Sc.M) (Option Sc.C) Bool) (b : Bool)
    (w : A.Ω × Sc.K × (Fin qE → Sc.ρ)) : Bool :=
  ((A.comp w.1).run (cpaO Sc qE w.2.1 w.2.2 b) 0).1

/-- IND-CPA advantage: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCPA (Sc : SE) (qE : ℕ) (A : OAdv (Sc.M × Sc.M) (Option Sc.C) Bool) : ℝ :=
  |prob (fun w => cpaOut Sc qE A false w = true) - prob (fun w => cpaOut Sc qE A true w = true)|

/-! ## IND-CCA -/

/-- Oracle of the IND-CCA game. State = (encryption count, challenge ciphertexts,
decryption count). Decryption of a challenge ciphertext returns `none`. -/
def ccaO (Sc : SE) (qE qD : ℕ) (k : Sc.K) (r : Fin qE → Sc.ρ) (b : Bool) :
    ℕ × List Sc.C × ℕ → (Sc.M × Sc.M) ⊕ Sc.C → (Option Sc.C ⊕ Option Sc.M) × (ℕ × List Sc.C × ℕ)
  | (i, L, v), .inl mm =>
    if h : i < qE then
      (.inl (some (Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩))),
        (i + 1, L ++ [Sc.enc k (if b then mm.2 else mm.1) (r ⟨i, h⟩)], v))
    else (.inl none, (i, L, v))
  | (i, L, v), .inr c =>
    if v < qD then (.inr (if c ∈ L then none else Sc.dec k c), (i, L, v + 1))
    else (.inr none, (i, L, v))

/-- Output of the IND-CCA game with challenge bit `b`. -/
def ccaOut (Sc : SE) (qE qD : ℕ) (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool)
    (b : Bool) (w : A.Ω × Sc.K × (Fin qE → Sc.ρ)) : Bool :=
  ((A.comp w.1).run (ccaO Sc qE qD w.2.1 w.2.2 b) (0, [], 0)).1

/-- IND-CCA advantage. -/
noncomputable def advCCA (Sc : SE) (qE qD : ℕ)
    (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool) : ℝ :=
  |prob (fun w => ccaOut Sc qE qD A false w = true) -
    prob (fun w => ccaOut Sc qE qD A true w = true)|

/-! ## INT-CTXT -/

/-- Oracle of the INT-CTXT game. State = (encryption count, ciphertexts returned,
verification count, win flag). A verification query wins if its ciphertext decrypts and was
not returned by the encryption oracle. -/
def intO (Sc : SE) (qE qV : ℕ) (k : Sc.K) (r : Fin qE → Sc.ρ) :
    ℕ × List Sc.C × ℕ × Bool → Sc.M ⊕ Sc.C → (Option Sc.C ⊕ Bool) × (ℕ × List Sc.C × ℕ × Bool)
  | (i, L, v, w), .inl m =>
    if h : i < qE then
      (.inl (some (Sc.enc k m (r ⟨i, h⟩))), (i + 1, L ++ [Sc.enc k m (r ⟨i, h⟩)], v, w))
    else (.inl none, (i, L, v, w))
  | (i, L, v, w), .inr c =>
    if v < qV then
      (.inr (Sc.dec k c).isSome,
        (i, L, v + 1, w || ((Sc.dec k c).isSome && decide (c ∉ L))))
    else (.inr false, (i, L, v, w))

/-- `A` wins the INT-CTXT game. -/
def intWins (Sc : SE) (qE qV : ℕ) (A : OAdv (Sc.M ⊕ Sc.C) (Option Sc.C ⊕ Bool) Unit)
    (w : A.Ω × Sc.K × (Fin qE → Sc.ρ)) : Prop :=
  ((A.comp w.1).run (intO Sc qE qV w.2.1 w.2.2) (0, [], 0, false)).2.2.2.2 = true

/-- INT-CTXT advantage. -/
noncomputable def advINT (Sc : SE) (qE qV : ℕ)
    (A : OAdv (Sc.M ⊕ Sc.C) (Option Sc.C ⊕ Bool) Unit) : ℝ :=
  prob (intWins Sc qE qV A)

/-! ## SUF-CMA (single forgery) -/

/-- Tagging oracle; state = transcript of (message, tag) pairs. -/
def sufO {C : Type} (Mac : MAC C) (kt : Mac.Kt) :
    List (C × Mac.T) → C → Mac.T × List (C × Mac.T) := fun L c =>
  (Mac.tag kt c, L ++ [(c, Mac.tag kt c)])

/-- The forger outputs a pair that verifies and is not in the tagging transcript. -/
def sufWins {C : Type} [DecidableEq C] (Mac : MAC C) (A : OAdv C Mac.T (Option (C × Mac.T)))
    (w : A.Ω × Mac.Kt) : Prop :=
  match (A.comp w.1).run (sufO Mac w.2) [] with
  | (none, _) => False
  | (some ct, L) => Mac.vrfy w.2 ct.1 ct.2 = true ∧ ct ∉ L

/-- SUF-CMA advantage (one forgery attempt). -/
noncomputable def advSUF {C : Type} [DecidableEq C] (Mac : MAC C)
    (A : OAdv C Mac.T (Option (C × Mac.T))) : ℝ :=
  prob (sufWins Mac A)

/-! ## Reductions -/

/-- Answer the EtM adversary's encryption queries by tagging the SE ciphertexts with `kt`. -/
def tagLR (Sc : SE) (Mac : MAC Sc.C) (kt : Mac.Kt) {α : Type} :
    OComp (Sc.M × Sc.M) (Option (Sc.C × Mac.T)) α → OComp (Sc.M × Sc.M) (Option Sc.C) α
  | .ret a => .ret a
  | .query mm k => .query mm (fun oc => tagLR Sc Mac kt (k (oc.map fun c => (c, Mac.tag kt c))))

/-- IND-CPA reduction from EtM to the underlying scheme: sample a MAC key and tag. -/
def cpaRed (Sc : SE) (Mac : MAC Sc.C)
    (A : OAdv ((EtM Sc Mac).M × (EtM Sc Mac).M) (Option (EtM Sc Mac).C) Bool) :
    OAdv (Sc.M × Sc.M) (Option Sc.C) Bool where
  Ω := A.Ω × Mac.Kt
  comp w := tagLR Sc Mac w.2 (A.comp w.1)

/-- Answer every decryption query with `none`. -/
def noDec (Sc : SE) {α : Type} :
    OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) α → OComp (Sc.M × Sc.M) (Option Sc.C) α
  | .ret a => .ret a
  | .query (.inl mm) k => .query mm (fun oc => noDec Sc (k (.inl oc)))
  | .query (.inr _) k => noDec Sc (k (.inr none))

/-- IND-CPA adversary from an IND-CCA adversary: decryption queries are answered `none`. -/
def cpaOfCca (Sc : SE) (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool) :
    OAdv (Sc.M × Sc.M) (Option Sc.C) Bool where
  Ω := A.Ω
  comp := fun w => noDec Sc (A.comp w)

/-- With a fixed bit `b`, encrypt `m_b` for each left-or-right query, forward each
decryption query as a verification query, and answer it `none`. -/
def fwdDec (Sc : SE) (b : Bool) {α : Type} :
    OComp ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) α → OComp (Sc.M ⊕ Sc.C) (Option Sc.C ⊕ Bool) Unit
  | .ret _ => .ret ()
  | .query (.inl mm) k => .query (.inl (if b then mm.2 else mm.1)) (fun a =>
      match a with
      | .inl oc => fwdDec Sc b (k (.inl oc))
      | .inr _ => fwdDec Sc b (k (.inl none)))
  | .query (.inr c) k => .query (.inr c) (fun _ => fwdDec Sc b (k (.inr none)))

/-- INT-CTXT adversary from an IND-CCA adversary: pick a uniform bit `b` and run `fwdDec`. -/
def intOfCca (Sc : SE) (A : OAdv ((Sc.M × Sc.M) ⊕ Sc.C) (Option Sc.C ⊕ Option Sc.M) Bool) :
    OAdv (Sc.M ⊕ Sc.C) (Option Sc.C ⊕ Bool) Unit where
  Ω := A.Ω × Bool
  comp w := fwdDec Sc w.2 (A.comp w.1)

/-- Simulation of the INT-CTXT game for EtM inside the SUF-CMA game. The forger encrypts
itself (key `ke`, coins `r`) and obtains tags from its oracle. It answers a verification
query `true` iff the pair was returned by the encryption oracle, and outputs the `j`-th
verification query (counting from `0`) as its forgery. State: encryption count, returned
ciphertexts, verification count. -/
def simInt (Sc : SE) (Mac : MAC Sc.C) (qE qV : ℕ) (ke : Sc.K) (r : Fin qE → Sc.ρ) (j : ℕ) :
    OComp (Sc.M ⊕ (Sc.C × Mac.T)) (Option (Sc.C × Mac.T) ⊕ Bool) Unit →
      ℕ → List (Sc.C × Mac.T) → ℕ → OComp Sc.C Mac.T (Option (Sc.C × Mac.T))
  | .ret _, _, _, _ => .ret none
  | .query (.inl m) k, i, L, v =>
    if h : i < qE then
      .query (Sc.enc ke m (r ⟨i, h⟩)) (fun t =>
        simInt Sc Mac qE qV ke r j (k (.inl (some (Sc.enc ke m (r ⟨i, h⟩), t))))
          (i + 1) (L ++ [(Sc.enc ke m (r ⟨i, h⟩), t)]) v)
    else simInt Sc Mac qE qV ke r j (k (.inl none)) i L v
  | .query (.inr ct) k, i, L, v =>
    if v < qV then
      (if v = j then .ret (some ct)
       else simInt Sc Mac qE qV ke r j (k (.inr (decide (ct ∈ L)))) i L (v + 1))
    else simInt Sc Mac qE qV ke r j (k (.inr false)) i L v

/-- SUF-CMA forger from an INT-CTXT adversary against EtM: sample an encryption key, the
encryption coins and a guess `j < qV` for the first winning verification query. -/
def intRed (Sc : SE) (Mac : MAC Sc.C) (qE qV : ℕ)
    (A : OAdv ((EtM Sc Mac).M ⊕ (EtM Sc Mac).C) (Option (EtM Sc Mac).C ⊕ Bool) Unit) :
    OAdv Sc.C Mac.T (Option (Sc.C × Mac.T)) where
  Ω := A.Ω × Sc.K × (Fin qE → Sc.ρ) × Fin qV
  comp w := simInt Sc Mac qE qV w.2.1 w.2.2.1 w.2.2.2 (A.comp w.1) 0 [] 0

end CityEtM


