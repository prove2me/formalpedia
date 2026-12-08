-- Prove2me | Definitions.hex_3a.hex_6c.Def_MegaQuOpDecoder_DEM
-- name    : MegaQuOpDecoder_DEM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:43.892599+00:00
-- url     : https://prove2.me/theorems/3a6cd7c3-5361-5e41-b05f-cbb897909570
-- title:
--   Detector error models, their syndrome law, $p_{\mathrm{comb}}$, updated priors, decoders and the readout-error probability
-- statement:
--   A **detector error model** (DEM) on a finite set $D$ of detectors and a finite set $E$ of error mechanisms is a pair $(H,p)$: a binary parity-check matrix $H\in\mathbb F_2^{D\times E}$ (the Tanner graph; $H_{de}=1$ iff mechanism $e$ triggers detector $d$) and a vector of prior probabilities $p\in\mathbb R^E$. It is **valid** when $0\le p_e\le 1$ for every $e$.
--
--   The mechanisms occur **independently**: a configuration $x\in\mathbb F_2^E$ ($x_e=1$ iff mechanism $e$ occurs) has probability
--   $$\Pr_p(x)=\prod_{e\in E}\begin{cases}p_e & x_e=1\\ 1-p_e & x_e=0.\end{cases}$$
--   The decoder sees only the **syndrome** $Hx\in\mathbb F_2^D$, and the **syndrome law** of $(H,p)$ is $s\mapsto \Pr_p(Hx=s)=\sum_{x:\,Hx=s}\Pr_p(x)$.
--
--   Given additional mechanisms $F$ (finite) with detector columns $G\in\mathbb F_2^{D\times F}$ and priors $q\in\mathbb R^F$, the **enlarged DEM** is $([H\mid G],(p,q))$ over the mechanisms $E\sqcup F$. The DEM $(H,p')$ is the same Tanner graph with another prior vector.
--
--   The **combined prior** is $p_{\mathrm{comb}}(p_1,p_2)=p_1(1-p_2)+p_2(1-p_1)$; it is commutative and associative. For a map $\iota:F\to E$ the **updated prior** of $e\in E$ is $p_{\mathrm{comb}}$ folded over $\{e\}\cup\iota^{-1}(e)$: starting from $p_e$, combine successively with $q_f$ for every $f$ with $\iota(f)=e$ (and $p'_e=p_e$ when $\iota^{-1}(e)=\varnothing$).
--
--   A **decoder** for the cat-state readout is any function from syndromes $\mathbb F_2^D$ to a readout correction bit in $\mathbb F_2$. For a readout-flip row $L\in\mathbb F_2^E$ ($L_e=1$ iff mechanism $e$ flips the CM outcome), configuration $x$ flips the readout by $L\cdot x$, and the **readout-error probability** of a decoder $f$ is $\Pr_p\big(f(Hx)\ne L\cdot x\big)$.
--
--   **Formalization Note** Bits are `ZMod 2`. Priors are real numbers; validity ($0\le p_e\le1$) is a separate predicate `DEM.IsValid` that the theorems assume. Probabilities are finite sums of the product weights, so no measurability or integrability conventions enter. `updatedPrior` is `Finset.fold pComb (p e) q (ι⁻¹(e))`, well defined because `pComb` is commutative and associative (instances proved by `ring`).
-- source:
--   Ye, Maksymov, Delfosse, arXiv:2608.25027v2, Sec. II C, p. 4 (DEM, independent mechanisms, p_comb); Sec. II B, p. 3 (decoders, cat-state readout)

import Mathlib

set_option autoImplicit false

open Finset

/-!
Detector error models (Ye, Maksymov, Delfosse, *Real-time decoder for a MegaQuOp quantum computer
using a single CPU*, arXiv:2608.25027v2, Sec. II C, p. 4; decoders and the cat-state readout,
Sec. II B, p. 3).

A DEM on a finite set `D` of detectors and a finite set `E` of error mechanisms is a binary
parity-check matrix (the Tanner graph) together with a prior probability for every mechanism.
Mechanisms occur independently: a configuration `x : E → ZMod 2` (`x e = 1` iff mechanism `e`
occurs) has probability `∏ e, (p e if x e = 1, 1 - p e otherwise)`. The decoder sees only the
syndrome `H x` (the detector outcomes). All probabilities are finite sums of these weights.
-/

namespace MegaQuOpDecoder

/-- A detector error model on detectors `D` and error mechanisms `E` (Sec. II C, p. 4):
the parity-check matrix `check` (`check d e = 1` iff mechanism `e` triggers detector `d`) and the
prior probability `prior e` of each mechanism. -/
structure DEM (D E : Type*) where
  /-- The parity-check matrix (Tanner graph): `check d e = 1` iff `e` triggers detector `d`. -/
  check : Matrix D E (ZMod 2)
  /-- The prior probability of each error mechanism. -/
  prior : E → ℝ

namespace DEM

variable {D E F : Type*}

/-- The priors are probabilities: `0 ≤ prior e ≤ 1` for every mechanism `e`. -/
def IsValid (M : DEM D E) : Prop :=
  ∀ e, 0 ≤ M.prior e ∧ M.prior e ≤ 1

/-- The same Tanner graph with another prior vector. -/
def withPriors (M : DEM D E) (p' : E → ℝ) : DEM D E :=
  ⟨M.check, p'⟩

/-- The DEM enlarged by a family `F` of additional error mechanisms (e.g. those introduced by the
cat-based measurements of a cat SEC) with detector columns `G` and priors `q`: the matrix is
`[H | G]` over the mechanisms `E ⊕ F` and the priors are `p` on `E` and `q` on `F`. -/
def addMechanisms (M : DEM D E) (G : Matrix D F (ZMod 2)) (q : F → ℝ) : DEM D (E ⊕ F) :=
  ⟨Matrix.fromCols M.check G, Sum.elim M.prior q⟩

end DEM

/-- Probability of the configuration `x` when every mechanism `e` occurs independently with
probability `p e`: `∏ e, (p e if x e = 1, else 1 - p e)`. -/
def configProb {E : Type*} [Fintype E] (p : E → ℝ) (x : E → ZMod 2) : ℝ :=
  ∏ e, if x e = 1 then p e else 1 - p e

/-- The law of the syndrome of a DEM: `syndromeLaw M s` is the probability that the random
configuration `x` (independent mechanisms with the priors of `M`) has syndrome `M.check x = s`. -/
def DEM.syndromeLaw {D E : Type*} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
    (M : DEM D E) (s : D → ZMod 2) : ℝ :=
  ∑ x ∈ univ.filter (fun x : E → ZMod 2 => M.check.mulVec x = s), configProb M.prior x

/-- The combined prior of two independent mechanisms with identical detector signatures,
`p_comb(p₁, p₂) = p₁ (1 - p₂) + p₂ (1 - p₁)` (Sec. II C, p. 4). -/
def pComb (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - p₂) + p₂ * (1 - p₁)

instance : Std.Commutative pComb := ⟨fun a b => by unfold pComb; ring⟩

instance : Std.Associative pComb := ⟨fun a b c => by unfold pComb; ring⟩

/-- The updated prior of the base mechanism `e` after adding the mechanisms `f` with `ι f = e`
(each with the detector column of `e`) with priors `q f`: `p_comb` folded over
`{e} ∪ ι⁻¹(e)`, starting from `p e`. With no added mechanism on `e` it is `p e`. -/
def updatedPrior {E F : Type*} [Fintype F] [DecidableEq E]
    (p : E → ℝ) (q : F → ℝ) (ι : F → E) (e : E) : ℝ :=
  (univ.filter (fun f => ι f = e)).fold pComb (p e) q

/-- A decoder for the cat-state readout: any function from syndromes to a readout
correction bit (Sec. II B, p. 3). -/
abbrev Decoder (D : Type*) := (D → ZMod 2) → ZMod 2

/-- The probability that the decoder `dec` mispredicts the readout flip: `L e = 1` iff
mechanism `e` flips the CM outcome, so configuration `x` flips the readout by `L ⬝ᵥ x`, and the
decoder errs on `x` when `dec (H x) ≠ L ⬝ᵥ x`. -/
def readoutErrorProb {D E : Type*} [Fintype E] [DecidableEq E]
    (M : DEM D E) (L : E → ZMod 2) (dec : Decoder D) : ℝ :=
  ∑ x ∈ univ.filter (fun x : E → ZMod 2 => dec (M.check.mulVec x) ≠ dotProduct L x),
    configProb M.prior x

end MegaQuOpDecoder


