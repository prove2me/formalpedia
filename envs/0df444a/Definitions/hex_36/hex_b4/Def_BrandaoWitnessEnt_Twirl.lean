-- Prove2me | Definitions.hex_36.hex_b4.Def_BrandaoWitnessEnt_Twirl
-- name    : BrandaoWitnessEnt_Twirl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:48.53325+00:00
-- url     : https://prove2.me/theorems/36b4137d-2f74-5cda-91b0-750e6da534f1
-- title:
--   Closed groups of product unitaries and the twirl $P(A)=\int UAU^\dagger\,dU$ (Eq. (50))
-- statement:
--   $G$ is a closed subgroup of the unitary group of $\mathbb C^a\otimes\mathbb C^b$ whose elements are products $U=U_1\otimes U_2$. With the Haar probability measure $dU$ of $G$, the **twirl** (Eq. (50)) is $P(A)=\int_G UAU^\dagger\,dU$.
--
--   **Formalization Note** The Haar measure is not built here. It is taken as a Borel probability measure $\mu$ on $G$ that is invariant under left multiplication; the theorem that uses it states these as instance hypotheses. $G$ is a closed subgroup of the compact metrizable unitary group, so such a measure is unique: it is the normalized Haar measure. The integral is taken entrywise. Every entry of $UAU^\dagger$ is continuous and bounded on $G$, so it is integrable.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, p. 9, Sec. VII, Eq. (50)

import Mathlib

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# Twirling over a closed group of product unitaries

Brandão, arXiv:quant-ph/0503152v10, p. 9, Sec. VII, Eq. (50).

`G` is a closed subgroup of the unitary group of `ℂ^a ⊗ ℂ^b` whose elements are products
`U = U₁ ⊗ U₂` (`IsProductUnitaryGroup`). The paper's "Haar measure of `G`" is a probability
measure `μ` on `G` (Borel) that is invariant under left multiplication; on the compact
metrizable group `G` such a measure is unique, namely the normalized Haar measure. The
projection (Eq. (50)) is `P(A) = ∫ U A U† dμ(U)`, computed entrywise.
-/

/-- `G` is a closed subgroup of the unitary group of `ℂ^a ⊗ ℂ^b` consisting of product unitaries
`U₁ ⊗ U₂`. -/
def IsProductUnitaryGroup {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (G : Subgroup (unitaryGroup (a × b) ℂ)) : Prop :=
  IsClosed (G : Set (unitaryGroup (a × b) ℂ)) ∧
    ∀ U ∈ G, ∃ (U₁ : Matrix a a ℂ) (U₂ : Matrix b b ℂ),
      ((U : unitaryGroup (a × b) ℂ) : Matrix (a × b) (a × b) ℂ) = U₁ ⊗ₖ U₂

/-- Eq. (50): the twirl `P(A) = ∫ U A U† dμ(U)` over the group `G` with the measure `μ`. -/
noncomputable def twirl {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (G : Subgroup (unitaryGroup (a × b) ℂ)) [MeasurableSpace G] (μ : Measure G)
    (A : Matrix (a × b) (a × b) ℂ) : Matrix (a × b) (a × b) ℂ :=
  fun i j => ∫ U : G,
    (((U : unitaryGroup (a × b) ℂ) : Matrix (a × b) (a × b) ℂ) * A *
      star ((U : unitaryGroup (a × b) ℂ) : Matrix (a × b) (a × b) ℂ)) i j ∂μ

end BrandaoWitnessEnt


