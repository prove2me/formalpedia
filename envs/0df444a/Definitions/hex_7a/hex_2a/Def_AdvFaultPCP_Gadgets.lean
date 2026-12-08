-- Prove2me | Definitions.hex_7a.hex_2a.Def_AdvFaultPCP_Gadgets
-- name    : AdvFaultPCP_Gadgets
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:44.705085+00:00
-- url     : https://prove2.me/theorems/7a2a23f7-c74d-5fff-8bd0-1e7f702a38a3
-- title:
--   Bad sets, avoiding, $2^N|_{\ge\lambda}$, per-timestep families, decorated codes and deviations, fault-tolerant / fault-detecting / mending gadgets, radius-$\lambda$ decoders
-- statement:
--   Definitions 2.14-2.18 (pp. 17-19), 2.23 (p. 21), 3.2 (p. 25), 5.4 (p. 55).
--
--   - $S$ is $\mathcal E$-avoiding if no $E\in\mathcal E$ has $E\subseteq S$; $\mathcal E|_{\ge\lambda}$; $\mathcal E^{\sqcup T}$ (a copy of $\mathcal E$ at each timestep); $\bigsqcup_t2^{E_{det,t}}|_{\ge\lambda}$; families placed on later timesteps or on one block.
--   - A decorated code $(C,\mathrm{Enc},\mathcal E)$ (recorded by its encoding map on a message type and its bad family); $y$ is an $\mathcal E$-deviation of $S$ if $\mathrm{supp}(y-c)$ is $\mathcal E$-avoiding for some $c\in S$; disjoint unions and powers; the trivial code $\emptyset$; Definition 5.4's restriction of messages to a subfield $\mathbb F_r\subseteq\mathbb F_q$.
--   - Fault-tolerant gadget (Definition 2.17), fault-detecting gadget (Definition 2.18, Items 1-2), the mending property (Items (c), (d)), also restricted to a class of faults (additive faults, Lemma 2.21).
--   - Radius-$\lambda$ decoder (Definition 3.2 as described in the prose of p. 25).
--
--   **Formalization Note** (1) Item 1 of Definition 2.18 is read as "for every $x$, $R\circ\mathrm{Enc}_{in}(x)\in\mathrm{Enc}_{out}\circ\bar{\mathcal O}(x)$, and every $E\in\mathcal E_{det}$ is disjoint from the transcript's support", so that Fact 2.19 holds. (2) Definition 3.2 as printed has $\mathcal E_{run}=2^{N'}$ and $\mathcal E_{out}=2^{[n]}$; both contain $\emptyset$, so no fault would be avoiding and no output a deviation. It is repaired to $(2^{N'}|_{\ge1})^{\sqcup T}$ (only the zero fault avoids) and $2^{[n]}|_{\ge1}$ (exact output), which is the paper's prose: "on any $y$ within $<\lambda$ of a codeword $c$ it outputs $c$; it need not output anything meaningful in the presence of a fault". (3) The trivial decorated code has no bad sets.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Definitions 2.14-2.18, 2.23, 3.2, 5.4, pp. 17-25, 55

import Mathlib
import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits

set_option autoImplicit false

/-!
# Bad sets, decorated codes, fault-tolerant, fault-detecting and mending gadgets, decoders

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Definitions 2.14-2.18 (pp. 17-19),
Definition 2.23 (p. 21), Definition 3.2 (p. 25), Definition 5.4 (p. 55).

* A family of bad sets is a `Set (Finset α)`. `S` is `ℰ`-avoiding when no `E ∈ ℰ` has `E ⊆ S`
  (Definition 2.14); a fault is `ℰ`-avoiding when its support is.
* `atLeast λ = 2^α|_{≥λ}` is the family of all subsets of size `≥ λ` (Definition 2.15).
* `perStep ℰ T = ℰ^{⊔T}`: a copy of each set of the single-timestep family `ℰ` at every
  timestep `t ∈ [T]` (p. 17). A fault avoids `(2^N|_{≥λ})^{⊔T}` iff `|supp F_t| < λ` for every `t`.
* `detFamily T E λ = ⊔_{t ∈ [T]} 2^{E_t}|_{≥λ}`: subsets of size `≥ λ` of one detector set
  `E_t × {t}`.
* `shiftFam`, `inlFam`, `inrFam` place a family on a later time range or on one block; the `⊔`
  of two families (Lemmas 2.22, 2.24, Definition 2.23) is the union of the placed families.
* A decorated code `D = (C, Enc, ℰ)` (Definition 2.16) is recorded by its encoding map `enc` on a
  message type `M` (the code is its image) and its bad family `bad` on the codeword dits `ι`.
  `y` is a `ℰ`-deviation of a set `S` of codewords if `supp(y - c)` is `ℰ`-avoiding for some
  `c ∈ S`. Messages are a general type, so Definition 5.4 (messages over a subfield
  `F_r ⊆ F_q`) is the instance `M = (K → F_r)` with encoding `Enc ∘ ι` (`DCode.ofSub`).
* `IsFTGadget` is Definition 2.17, `IsFDGadget` Definition 2.18 Items 1-2, `IsMending` the
  mending property of Definition 2.18. The `…P` versions only quantify over faults satisfying a
  predicate `P` (used for additive faults in Lemma 2.21). Item 1 of Definition 2.18 is read as
  "for every `x`, `R ∘ Enc_in(x) ∈ Enc_out ∘ Ō(x)`, and for every `E ∈ ℰ_det`,
  `E ∩ supp(tran(R; Enc_in(x))) = ∅`", so that a fault-detecting gadget with `ℰ_det = ∅` is a
  fault-tolerant gadget (Fact 2.19); the literal quantifier order would drop the correctness
  requirement when `ℰ_det = ∅`.
* `IsRadiusDecoder` is Definition 3.2 as the paper's prose describes it (p. 25): a fault-tolerant
  gadget for the identity with `ℰ_run = (2^{N'}|_{≥1})^{⊔T}` (only the zero fault avoids it) and
  output family `2^{[n]}|_{≥1}` (exact output). The printed `ℰ_run = 2^{N'}` and
  `ℰ_out = 2^{[n]}` contain `∅`, so no fault (not even the zero fault) would be avoiding and no
  output would be a deviation; the repair is recorded in the mission notes.
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- `S` is `ℰ`-avoiding: no bad set `E ∈ ℰ` is contained in `S` (Definition 2.14). -/
def Avoids {α : Type*} (ℰ : Set (Finset α)) (S : Set α) : Prop :=
  ∀ E ∈ ℰ, ¬ ((↑E : Set α) ⊆ S)

/-- `2^α|_{≥λ}`: all subsets of size `≥ λ` (Definition 2.15). -/
def atLeast {α : Type*} (lam : ℝ) : Set (Finset α) := {E | lam ≤ (E.card : ℝ)}

/-- `ℰ^{⊔T}` (p. 17): a copy of each `E ∈ ℰ` at each timestep `t ∈ [T]`, inside `N × ℕ`. -/
def perStep {N : Type*} (ℰ : Set (Finset N)) (T : ℕ) : Set (Finset (N × ℕ)) :=
  {E' | ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ E ∈ ℰ, E' = E.image (fun j => (j, t))}

/-- `⊔_{t ∈ [T]} (2^{E_t}|_{≥λ})`: subsets of size `≥ λ` of one detector set `E_t × {t}`. -/
def detFamily {N : Type*} (T : ℕ) (Edet : ℕ → Finset N) (lam : ℝ) : Set (Finset (N × ℕ)) :=
  {E' | ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ E ⊆ Edet t, lam ≤ (E.card : ℝ) ∧ E' = E.image (fun j => (j, t))}

/-- Every set of the family lies in the timesteps `1, …, T` (the typing `ℰ ⊆ 2^{N^{⊔T}}`). -/
def WithinTimes {N : Type*} (ℰ : Set (Finset (N × ℕ))) (T : ℕ) : Prop :=
  ∀ E ∈ ℰ, ∀ p ∈ E, 1 ≤ p.2 ∧ p.2 ≤ T

/-- A family placed `T₁` timesteps later (the second family of a sequential composition). -/
def shiftFam {N : Type*} (T1 : ℕ) (ℰ : Set (Finset (N × ℕ))) : Set (Finset (N × ℕ)) :=
  {E' | ∃ E ∈ ℰ, E' = E.image (fun p => (p.1, p.2 + T1))}

/-- A space-time family placed on the left block of `N₁ ⊔ N₂`. -/
def inlFam {N1 N2 : Type*} (ℰ : Set (Finset (N1 × ℕ))) : Set (Finset ((N1 ⊕ N2) × ℕ)) :=
  {E' | ∃ E ∈ ℰ, E' = E.image (fun p => (Sum.inl p.1, p.2))}

/-- A space-time family placed on the right block of `N₁ ⊔ N₂`. -/
def inrFam {N1 N2 : Type*} (ℰ : Set (Finset (N2 × ℕ))) : Set (Finset ((N1 ⊕ N2) × ℕ)) :=
  {E' | ∃ E ∈ ℰ, E' = E.image (fun p => (Sum.inr p.1, p.2))}

/-- A decorated code (Definition 2.16): an encoding map on messages `M` with codeword dits `ι`,
and a family of bad sets on `ι`. -/
structure DCode (F : Type*) (ι : Type*) (M : Type*) where
  /-- the encoding map `Enc` -/
  enc : M → (ι → F)
  /-- the bad sets `ℰ ⊆ 2^ι` -/
  bad : Set (Finset ι)

namespace DCode

variable {F : Type*}

/-- The decorated code `(C, Enc, 2^ι|_{≥λ})` of a linear code with encoding map
`Enc : F^κ ≃ C`. -/
def ofLinear [Field F] {ι κ : Type*} {C : Submodule F (ι → F)} (Enc : (κ → F) ≃ₗ[F] C)
    (lam : ℝ) : DCode F ι (κ → F) :=
  ⟨fun x => (Enc x : ι → F), atLeast lam⟩

/-- Definition 5.4: the decorated code `(C, Enc, 2^ι|_{≥λ})` over `F_q` restricted to messages in
the subfield `F_r` (embedded by `algebraMap`). -/
def ofSub {Fr : Type*} [Field Fr] [Field F] [Algebra Fr F] {ι κ : Type*}
    {C : Submodule F (ι → F)} (Enc : (κ → F) ≃ₗ[F] C) (lam : ℝ) : DCode F ι (κ → Fr) :=
  ⟨fun x => (Enc (fun i => algebraMap Fr F (x i)) : ι → F), atLeast lam⟩

/-- The disjoint union `D¹ ⊔ D²` (Definition 2.23): encoding `Enc¹ ⊔ Enc²` on message pairs,
bad sets those of either block. -/
def sum {ι1 ι2 M1 M2 : Type*} (D1 : DCode F ι1 M1) (D2 : DCode F ι2 M2) :
    DCode F (ι1 ⊕ ι2) (M1 × M2) :=
  ⟨fun x => Sum.elim (D1.enc x.1) (D2.enc x.2),
    {E | ∃ E1 ∈ D1.bad, E = E1.map Function.Embedding.inl} ∪
      {E | ∃ E2 ∈ D2.bad, E = E2.map Function.Embedding.inr}⟩

/-- `D^{⊔m}`: `m` copies of `D` (Lemma 3.11), on codeword dits `m × ι`. -/
def pow {ι M : Type*} (m : Type*) (D : DCode F ι M) : DCode F (m × ι) (m → M) :=
  ⟨fun x p => D.enc (x p.1) p.2, {E | ∃ a, ∃ E0 ∈ D.bad, E = E0.image (fun i => (a, i))}⟩

/-- The trivial decorated code `∅` of length `0` (Definition 2.16), with no bad sets. -/
def trivial [Zero F] : DCode F Empty Unit := ⟨fun _ e => e.elim, ∅⟩

end DCode

/-- `y` is a `ℰ`-deviation of the set `S` of codewords (Definition 2.16). -/
def IsDev {F ι : Type*} [AddGroup F] (bad : Set (Finset ι)) (S : Set (ι → F)) (y : ι → F) :
    Prop :=
  ∃ c ∈ S, Avoids bad (supp (y - c))

variable {F N ιin ιout Min Mout : Type*} [AddGroup F]

/-- Item 1 of Definition 2.18 (with the reading of the module docstring): fault-free, `R` maps
`Enc_in(x)` into `Enc_out ∘ Ō(x)` and no detector set meets the transcript's support. -/
def FDCorrect (R : Circuit F N) (ein : ιin → N) (eout : ιout → N) (Din : DCode F ιin Min)
    (Dout : DCode F ιout Mout) (Edet : Set (Finset (N × ℕ))) (O : Set (Min → Mout)) : Prop :=
  ∀ x, (∃ o ∈ O, R.outF Circuit.noFault ein eout (Din.enc x) = Dout.enc (o x)) ∧
    ∀ E ∈ Edet, ∀ p ∈ E, p ∉ R.tranSupp Circuit.noFault (Circuit.push ein (Din.enc x))

/-- Definition 2.18, Items 1-2, for the faults satisfying `P`: `(R, ℰ_run, D_in, D_out, ℰ_det)`
is a fault-detecting gadget for the set `O` of functions. -/
def IsFDGadgetP (P : Fault F N → Prop) (R : Circuit F N) (ein : ιin → N) (eout : ιout → N)
    (Erun : Set (Finset (N × ℕ))) (Din : DCode F ιin Min) (Dout : DCode F ιout Mout)
    (Edet : Set (Finset (N × ℕ))) (O : Set (Min → Mout)) : Prop :=
  R.IOLabels ein eout ∧ FDCorrect R ein eout Din Dout Edet O ∧
  ∀ x (y : ιin → F), IsDev Din.bad {Din.enc x} y → ∀ Fa : Fault F N, P Fa →
    Avoids Erun (R.faultSupp Fa) →
      IsDev Dout.bad ((fun o => Dout.enc (o x)) '' O) (R.outF Fa ein eout y) ∨
        ∃ E ∈ Edet, (↑E : Set (N × ℕ)) ⊆ R.tranSupp Fa (Circuit.push ein y)

/-- The mending property of Definition 2.18 (Items (c), (d)), for the faults satisfying `P`. -/
def IsMendingP (P : Fault F N → Prop) (R : Circuit F N) (ein : ιin → N) (eout : ιout → N)
    (Erun : Set (Finset (N × ℕ))) (Dout : DCode F ιout Mout) (Edet : Set (Finset (N × ℕ)))
    (O : Set (Min → Mout)) : Prop :=
  ∀ (y : ιin → F) (Fa : Fault F N), P Fa → Avoids Erun (R.faultSupp Fa) →
    (∃ x', IsDev Dout.bad ((fun o => Dout.enc (o x')) '' O) (R.outF Fa ein eout y)) ∨
      ∃ E ∈ Edet, (↑E : Set (N × ℕ)) ⊆ R.tranSupp Fa (Circuit.push ein y)

/-- Definition 2.18: a fault-detecting gadget (all faults). -/
def IsFDGadget (R : Circuit F N) (ein : ιin → N) (eout : ιout → N)
    (Erun : Set (Finset (N × ℕ))) (Din : DCode F ιin Min) (Dout : DCode F ιout Mout)
    (Edet : Set (Finset (N × ℕ))) (O : Set (Min → Mout)) : Prop :=
  IsFDGadgetP (fun _ => True) R ein eout Erun Din Dout Edet O

/-- Definition 2.18: the gadget is mending (all faults). -/
def IsMending (R : Circuit F N) (ein : ιin → N) (eout : ιout → N)
    (Erun : Set (Finset (N × ℕ))) (Dout : DCode F ιout Mout) (Edet : Set (Finset (N × ℕ)))
    (O : Set (Min → Mout)) : Prop :=
  IsMendingP (fun _ => True) R ein eout Erun Dout Edet O

/-- Definition 2.17: `(R, ℰ_run, D_in, D_out)` is a fault-tolerant gadget for the set `O`. -/
def IsFTGadget (R : Circuit F N) (ein : ιin → N) (eout : ιout → N)
    (Erun : Set (Finset (N × ℕ))) (Din : DCode F ιin Min) (Dout : DCode F ιout Mout)
    (O : Set (Min → Mout)) : Prop :=
  R.IOLabels ein eout ∧
  (∀ x, ∃ o ∈ O, R.outF Circuit.noFault ein eout (Din.enc x) = Dout.enc (o x)) ∧
  ∀ x (y : ιin → F), IsDev Din.bad {Din.enc x} y → ∀ Fa : Fault F N,
    Avoids Erun (R.faultSupp Fa) →
      IsDev Dout.bad ((fun o => Dout.enc (o x)) '' O) (R.outF Fa ein eout y)

/-- Definition 3.2 (repaired as in the module docstring): `R` on dits `NDec` with labels
`ein`, `eout : [n] → NDec` is a radius-`λ` decoder for the code with encoding map `Enc`:
a fault-tolerant gadget `(R, (2^{N'}|_{≥1})^{⊔T}, (C, Enc, 2^{[n]}|_{≥λ}), (C, Enc, 2^{[n]}|_{≥1}))`
for the identity. -/
def IsRadiusDecoder {NDec κ : Type*} {n : ℕ} (Enc : (κ → F) → (Fin n → F)) (lam : ℝ)
    (R : Circuit F NDec) (ein eout : Fin n → NDec) : Prop :=
  IsFTGadget R ein eout (perStep (atLeast 1) R.T) ⟨Enc, atLeast lam⟩ ⟨Enc, atLeast 1⟩
    {fun x => x}

end AdvFaultPCP


