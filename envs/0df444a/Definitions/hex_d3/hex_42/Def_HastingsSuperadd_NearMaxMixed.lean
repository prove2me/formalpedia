-- Prove2me | Definitions.hex_d3.hex_42.Def_HastingsSuperadd_NearMaxMixed
-- name    : HastingsSuperadd_NearMaxMixed
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:53.388739+00:00
-- url     : https://prove2.me/theorems/d342306a-b943-5dbf-9111-ecbd6587050a
-- title:
--   Close to maximally mixed (Eq. (35)), $P_{E^C}$ and $Q$
-- statement:
--   Fix a constant $c_{MM}$ and $N>D$.
--
--   1. A $D\times D$ density matrix $\rho$ is **close to maximally mixed** if every eigenvalue $p_i$ of $\rho$ satisfies
--   $$\Big|p_i-\frac1D\Big|\le c_{MM}\sqrt{\frac{\ln N}{N-D}} .$$
--   2. For a fixed channel $E^C$, built from unitaries $U_i$ and amplitudes $l_i$, $P_{E^C}$ is the probability that $E^C(|\chi\rangle\langle\chi|)$ is close to maximally mixed. Here $\chi$ is a Haar-random unit vector of $\mathbb C^N$.
--   3. $Q=Q(c_{MM},D,N)$ is the probability that the random choice of $U_i$ (Haar) and $l_i$ (Eq. (15)) gives a channel with $P_{E^C}<1/2$. It is a probability of a probability.
--
--   **Formalization Note** The vector $\chi$ is the first column $Ue_0$ of a Haar-random unitary $U$, which is uniformly distributed on the unit sphere. Eigenvalues are those of the Hermitian matrix $E^C(|\chi\rangle\langle\chi|)$, which is a Gram matrix and hence Hermitian. A non-Hermitian matrix would count as not close. At $N=0$ the vector probability is set to $0$; it is used only for $N>D\ge1$.
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 7, Eq. (35) and the definitions before Lemma 3

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_81.hex_9d.Def_HastingsSuperadd_ConjChannel
import Definitions.hex_19.hex_6f.Def_HastingsSuperadd_RandomChannel

/-!
# "Close to maximally mixed", `P_{E^C}` and `Q`

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 7, Eq. (35) and the definitions below it (PDF p. 7).

* `CloseToMaxMixed c N ρ`: every eigenvalue `pᵢ` of the `D × D` density matrix `ρ` satisfies
  `|pᵢ − 1/D| ≤ c_MM √(ln N / (N − D))` (Eq. (35)).
* `haarVectorProb N S`: the probability that a Haar-random unit vector `χ ∈ ℂ^N` lies in `S`; `χ`
  is the first column `U e₀` of a Haar-random unitary `U` (published
  `QAdvFew.PoQOracle.Supplement.haarU`), which is uniformly distributed on the unit sphere.
* `probCloseToMaxMixed c l U = P_{E^C}`: the probability over `χ` that `E^C(|χ⟩⟨χ|)` is close to
  maximally mixed, for the fixed channel `E^C` built from `(U, l)`.
* `probBadChannel c N D = Q`: the probability over `(U, l)` (law of Eq. (15)) that `P_{E^C} < 1/2`.
-/

noncomputable section

open MeasureTheory

namespace HastingsSuperadd

/-- A `D × D` density matrix `ρ` is *close to maximally mixed* (Eq. (35), arXiv:0809.3972v4, p. 7)
if every eigenvalue `pᵢ` of `ρ` obeys `|pᵢ − 1/D| ≤ c_MM √(ln N / (N − D))`.

**Formalization Note** Eigenvalues are those of the Hermitian matrix `ρ`; every matrix it is
applied to (`E^C(|χ⟩⟨χ|)`, a Gram matrix) is Hermitian, and a non-Hermitian matrix is declared not
close. The quantity `N − D` is the real difference; the definition is used only for `N > D`. -/
def CloseToMaxMixed {D : ℕ} (cMM : ℝ) (N : ℕ) (ρ : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  ∃ h : ρ.IsHermitian, ∀ i, |h.eigenvalues i - 1 / (D : ℝ)| ≤
    cMM * Real.sqrt (Real.log N / ((N : ℝ) - D))

/-- The probability that a Haar-random unit vector `χ ∈ ℂ^N` lies in `S`: `χ = U e₀` is the first
column of a Haar-distributed unitary `U ∈ U(N)`, uniformly distributed on the unit sphere.

**Formalization Note** At `N = 0` there is no unit vector and the value is `0`; it is used only
for `N > D ≥ 1`. -/
def haarVectorProb (N : ℕ) (S : Set (Fin N → ℂ)) : ENNReal :=
  if h : 0 < N then
    QAdvFew.PoQOracle.Supplement.haarU (Fin N)
      {U | (fun a => (U : Matrix (Fin N) (Fin N) ℂ) a ⟨0, h⟩) ∈ S}
  else 0

/-- `P_{E^C}` (arXiv:0809.3972v4, p. 7): for the fixed channel `E^C` built from the unitaries `U`
and the amplitudes `l` (Eq. (19)), the probability over a Haar-random unit vector `χ ∈ ℂ^N` that
`E^C(|χ⟩⟨χ|)` is close to maximally mixed. -/
def probCloseToMaxMixed {N D : ℕ} (cMM : ℝ) (l : Fin D → ℝ)
    (U : Fin D → Matrix.unitaryGroup (Fin N) ℂ) : ENNReal :=
  haarVectorProb N {χ | CloseToMaxMixed cMM N (conjChannel l U (Matrix.vecMulVec χ (star χ)))}

/-- `Q = Q(c_MM, D, N)` (arXiv:0809.3972v4, p. 7): the probability that a random choice of the
`Uᵢ` (Haar) and of the `lᵢ` (Eq. (15)) produces a channel `E^C` with `P_{E^C} < 1/2` — "a
probability of a probability". -/
def probBadChannel (cMM : ℝ) (N D : ℕ) : ENNReal :=
  channelLaw N D {ω : Sample N D | probCloseToMaxMixed cMM ω.2 ω.1 < 1 / 2}

end HastingsSuperadd


