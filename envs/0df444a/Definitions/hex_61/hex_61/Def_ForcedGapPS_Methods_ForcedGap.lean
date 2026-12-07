-- Prove2me | Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap
-- name    : ForcedGapPS_Methods_ForcedGap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:38.34781+00:00
-- url     : https://prove2.me/theorems/6161a75b-7908-56d0-a561-775f11bff9fd
-- title:
--   Decoders that may give up, forced runs, the Gap and the Forced Gap $(T)$ strategy
-- statement:
--   A **decoder** operates on arbitrary decoding instances $(H',A,p,\sigma')$ and either returns a valid correction $e$ (with $H'\cdot e=\sigma'$) or gives up (an **un-converged run**). For a decoding problem $(H,A,p)$ and a syndrome $\sigma$:
--
--   1. the **baseline run** applies the decoder to $(H,A,p,\sigma)$; if it converges to $e^{(0)}$, its logical class is $L^{(0)}=A\cdot e^{(0)}$;
--   2. if the baseline converged, the $i$-th **forced run** ($i=1,\dots,K$) applies the decoder to the modified instance $(H^{(i)},A,p,\sigma^{(i)})$ with $\sigma^{(i)}=(\sigma,1\oplus L^{(0)}_i)$; if the baseline did not converge (an **erasure**) no forced run takes place;
--   3. $\Lambda$, Eq. (2), is the set of distinct logical classes $A\cdot e$ of the corrections $e$ found by converged runs, and for $\lambda\in\Lambda$, Eq. (3),
--   $$\mathbb P[\lambda]=\max\{\mathbb P[e^{(i)}]:\ \text{run } i \text{ converged},\ A\cdot e^{(i)}=\lambda\};$$
--   4. with $\mathbb P[\lambda^{(0)}]\ge\mathbb P[\lambda^{(1)}]\ge\cdots$ the class likelihoods in decreasing order, the **Gap**, Eq. (4), is
--   $$\text{Gap}=\log\mathbb P[\lambda^{(0)}]-\log\mathbb P[\lambda^{(1)}],$$
--   with the conventions $\text{Gap}=\infty$ if $|\Lambda|=1$ and $\text{Gap}=0$ if $\Lambda=\emptyset$;
--   5. for a threshold $T\in\mathbb R_{\ge0}$, **Forced Gap $(T)$**, Eq. (5), rejects the instance iff $\text{Gap}<T$.
--
--   These definitions are the paper's practical post-selection strategy; the theorems of the mission are stated for every decoder.
--
--   **Formalization Note** The decoder is a structure holding a function from instances with $N$ faults and $K$ observables to `Option (Fin N → ZMod 2)` and the validity property; one correction per run. The likelihoods $\mathbb P[\lambda]$ are in $[0,\infty]$ (`ENNReal`), the Gap in the extended reals with $\log 0=-\infty$; $\mathbb P[\lambda^{(1)}]$ is the second entry of the decreasingly ordered list of class likelihoods, computed as the largest $\min(\mathbb P[\lambda],\mathbb P[\lambda'])$ over distinct $\lambda,\lambda'\in\Lambda$, so it does not depend on how ties are ordered. If $|\Lambda|\ge2$ and $\mathbb P[\lambda^{(0)}]=0$ (the paper's expression is undefined; both top classes tie), $\text{Gap}=0$.
-- source:
--   Wills, Yoder, Chuang, Forced Gap Post-Selection for Quantum LDPC Codes and their Operations, arXiv:2605.20346v2, Methods, Forced gap post-selection, Eqs. (2)-(5), PDF 3; Fig. 1, PDF 4

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

/-!
Decoders that may give up, the baseline run and the `K` forced runs, the set `Λ` of found
logical classes with their likelihoods, the Gap (Eqs. (2)-(4)) and the Forced Gap (T) strategy
(Eq. (5)) (Wills, Yoder, Chuang, arXiv:2605.20346v2, Methods, "Forced gap post-selection",
PDF 3; Fig. 1, PDF 4).
-/

namespace ForcedGapPS.Methods

open Matrix

/-- A decoder that operates on arbitrary decoding instances `(H', A, p, σ')` with `N` faults and
`K` observables and either returns a valid correction `e` (`H'·e = σ'`) or gives up
(`none`, an "un-converged run") (PDF 3). One correction per run. -/
structure Decoder (N K : ℕ) where
  /-- the output of the decoder on an instance: `some e` (converged) or `none` (un-converged) -/
  run : ∀ {m : ℕ}, DecodingProblem m N K → (Fin m → ZMod 2) → Option (Fin N → ZMod 2)
  /-- a returned correction is consistent with the syndrome -/
  valid : ∀ {m : ℕ} (D : DecodingProblem m N K) (σ : Fin m → ZMod 2) (e : Fin N → ZMod 2),
    run D σ = some e → D.H *ᵥ e = σ

namespace Decoder

variable {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)

/-- The baseline run: the decoder on the instance `(H, A, p, σ)`. -/
def baseline : Option (Fin N → ZMod 2) := dec.run D σ

/-- The `i`-th forced run, given the baseline correction `e^(0)`: the decoder on the modified
instance `(H^(i), A, p, σ^(i))` with `σ^(i) = (σ, 1 ⊕ L^(0)_i)` and `L^(0) = A·e^(0)`
(PDF 3; Fig. 1, PDF 4). -/
def forcedRun (e0 : Fin N → ZMod 2) (i : Fin K) : Option (Fin N → ZMod 2) :=
  dec.run (D.modified i) (appendBit σ (1 + (D.A *ᵥ e0) i))

/-- The corrections found by the converged runs. Forced runs take place only when the baseline
run converged; an erasure (baseline un-converged) finds nothing. -/
noncomputable def found : Finset (Fin N → ZMod 2) :=
  match dec.baseline D σ with
  | none => ∅
  | some e0 => insert e0 (Finset.univ.biUnion fun i : Fin K => (dec.forcedRun D σ e0 i).toFinset)

/-- `Λ`, Eq. (2): the set of distinct logical classes `A·e` of the found corrections. -/
noncomputable def classes : Finset (Fin K → ZMod 2) :=
  (dec.found D σ).image (fun e => D.A *ᵥ e)

/-- `P[λ]`, Eq. (3): the largest likelihood `P[e]` of a found correction with logical class `λ`
(`0` if there is none), as an element of `[0, ∞]`. -/
noncomputable def classLik (lam : Fin K → ZMod 2) : ENNReal :=
  ((dec.found D σ).filter (fun e => D.A *ᵥ e = lam)).sup (fun e => ENNReal.ofReal (D.prob e))

/-- `P[λ^(0)]`: the largest class likelihood over `Λ`. -/
noncomputable def topLik : ENNReal :=
  (dec.classes D σ).sup (dec.classLik D σ)

/-- `P[λ^(1)]`: the second largest class likelihood over `Λ` (the second entry of the list of class
likelihoods sorted in decreasing order, counted with multiplicity), i.e. the largest value of
`min (P[λ], P[λ'])` over two distinct classes `λ ≠ λ'` of `Λ`. It does not depend on how ties in
the ordering of `Λ` are broken. -/
noncomputable def secondLik : ENNReal :=
  (((dec.classes D σ) ×ˢ (dec.classes D σ)).filter (fun q => q.1 ≠ q.2)).sup
    (fun q => min (dec.classLik D σ q.1) (dec.classLik D σ q.2))

/-- The Gap, Eq. (4) (PDF 3), with the paper's conventions: `Gap = 0` if `Λ = ∅` (an erasure),
`Gap = ∞` if `|Λ| = 1`, and otherwise `Gap = log P[λ^(0)] - log P[λ^(1)]` in `EReal` with
`log 0 = -∞` (so `Gap = ∞` when `P[λ^(1)] = 0 < P[λ^(0)]`). When `|Λ| ≥ 2` and
`P[λ^(0)] = P[λ^(1)] = 0` the paper's expression is undefined; both classes then tie and `Gap = 0`
is set. -/
noncomputable def gap : EReal :=
  if dec.classes D σ = ∅ then 0
  else if (dec.classes D σ).card = 1 then ⊤
  else if dec.topLik D σ = 0 then 0
  else ENNReal.log (dec.topLik D σ) - ENNReal.log (dec.secondLik D σ)

/-- Forced Gap (T), Eq. (5) (PDF 3): the instance is rejected iff `Gap < T`. -/
def Rejects (T : ℝ) : Prop := dec.gap D σ < (T : EReal)

end Decoder

end ForcedGapPS.Methods


