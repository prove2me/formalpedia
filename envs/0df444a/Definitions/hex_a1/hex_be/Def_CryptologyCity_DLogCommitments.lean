-- Prove2me | Definitions.hex_a1.hex_be.Def_CryptologyCity_DLogCommitments
-- name    : CryptologyCity_DLogCommitments
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-28T03:49:13.398568+00:00
-- url     : https://prove2.me/theorems/a1be51c2-146b-4890-a821-656403929a2e
-- title:
--   Cryptology City: Pedersen commitment, CvHP91 hash and KR00 chameleon hash
-- statement:
--   Schemes built from $(m, r) \mapsto g^m h^r$ over a fixed cyclic group of order $p$. Conventions follow `CryptologyCity_DLogGames`.
--
--   - `uniformNonOne G`: the uniform law on $G \setminus \{1\}$. `uniformNonZero p`: the uniform law on $\mathbb Z_p \setminus \{0\}$. Each falls back to a point mass when the set is empty, which cannot happen when $p \ge 2$.
--   - `pedersen g h m r` $= g^m h^r$: the Pedersen commitment, which is also the CvHP91 hash $H_{g,h}(m, r)$ and the KR00 chameleon hash $\mathrm{CH}(h, m; r)$.
--   - **Pedersen binding game.** $h \leftarrow G \setminus \{1\}$, then $(c, (m_0, r_0), (m_1, r_1)) \leftarrow \mathcal A(h)$. Win iff $c = g^{m_0} h^{r_0}$, $c = g^{m_1} h^{r_1}$ and $m_0 \neq m_1$.
--   - **CvHP91 collision game.** $h \leftarrow G \setminus \{1\}$, then $(x, x') \leftarrow \mathcal A(h)$ with $x, x' \in \mathbb Z_p^2$. Win iff $x \neq x'$ and $H_{g,h}(x) = H_{g,h}(x')$.
--   - `kr00TCol x m r m'` $= r + (m - m') x^{-1}$.
--   - **KR00 collision game.** $x \leftarrow \mathbb Z_p^*$, then $((m, r), (m', r')) \leftarrow \mathcal A(g^x)$. Win iff $m \ne m'$ and $g^m h^r = g^{m'} h^{r'}$ for $h = g^x$.
--
--   Each advantage is the probability that its game outputs `true`.
-- source:
--   Cryptology City, https://cryptology.city/Reductions/dlog-to-com-ped91, https://cryptology.city/Reductions/dlog-to-crhf-cvhp91, https://cryptology.city/Reductions/prime-order-dlog-to-chameleon-hash-function-kr00; games from https://cryptology.city/Primitives/commitment-scheme#binding and https://cryptology.city/Primitives/chameleon-hash-function.

import Definitions.hex_07.hex_cb.Def_CryptologyCity_DLogGames
import Mathlib.Algebra.Field.ZMod

/-!
# Cryptology City: Pedersen commitments, the CvHP91 hash and the KR00 chameleon hash

Schemes over one fixed finite cyclic group `G = ⟨g⟩` of order `p`, following
<https://cryptology.city/Reductions/dlog-to-com-ped91>,
<https://cryptology.city/Reductions/dlog-to-crhf-cvhp91> and
<https://cryptology.city/Reductions/prime-order-dlog-to-chameleon-hash-function-kr00>.
Conventions are those of `Definitions.Def_CryptologyCity_DLogGames`: exponents are in `ZMod p`,
`g^x` is `g ^ x.val`, adversaries are arbitrary `PMF`-valued functions, and games output `true`
when the adversary wins.
-/

open scoped ENNReal

namespace CryptologyCity

variable {G : Type*} [Group G]

/-! ## Key distributions -/

/-- The uniform distribution on `G ∖ {1}`. (If `G` is trivial, the point mass at `1`; this case
does not arise for a group of order `p ≥ 2`.) -/
noncomputable def uniformNonOne (G : Type*) [Group G] [Fintype G] [DecidableEq G] : PMF G :=
  if h : (Finset.univ.erase (1 : G)).Nonempty then PMF.uniformOfFinset _ h else PMF.pure 1

/-- The uniform distribution on `ℤ_p^* = ZMod p ∖ {0}`. (If `p = 1`, the point mass at `0`;
this case does not arise for `p ≥ 2`.) -/
noncomputable def uniformNonZero (p : ℕ) [NeZero p] : PMF (ZMod p) :=
  if h : (Finset.univ.erase (0 : ZMod p)).Nonempty then PMF.uniformOfFinset _ h else PMF.pure 0

/-! ## The Pedersen commitment and the CvHP91 hash -/

/-- The Pedersen commitment to `m ∈ ℤ_p` with randomness `r ∈ ℤ_p` under public parameters
`(g, h)`: `g^m h^r`. As a function of `(m, r)` this is also the CvHP91 hash
`H_{g,h}(x₁, x₂) = g^{x₁} h^{x₂}` and the KR00 chameleon hash `CH((g, h), m; r)`. -/
def pedersen (g h : G) {p : ℕ} (m r : ZMod p) : G := g ^ m.val * h ^ r.val

/-- A binding adversary for the Pedersen commitment receives `h` and outputs a commitment `c`
and two decommitments `(m₀, r₀)`, `(m₁, r₁)`. -/
abbrev PedersenBindingAdversary (G : Type*) (p : ℕ) :=
  G → PMF (G × (ZMod p × ZMod p) × (ZMod p × ZMod p))

/-- $\mathrm{Game}^{\mathrm{bind}}$ for the Pedersen commitment: sample `h ← G ∖ {1}`, run the
adversary on `h`, and output whether both decommitments open `c` (`c = g^{m_i} h^{r_i}`) to
distinct messages `m₀ ≠ m₁`. -/
noncomputable def pedersenBindingGame [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    (A : PedersenBindingAdversary G p) : PMF Bool :=
  (uniformNonOne G).bind fun h =>
    (A h).bind fun out =>
      PMF.pure (decide (out.1 = pedersen g h out.2.1.1 out.2.1.2 ∧
        out.1 = pedersen g h out.2.2.1 out.2.2.2 ∧ out.2.1.1 ≠ out.2.2.1))

/-- $\mathrm{Adv}^{\mathrm{bind}}_{\mathcal A} := \Pr[\mathrm{Game}^{\mathrm{bind}}_{\mathcal A} = 1]$. -/
noncomputable def pedersenBindingAdv [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    (A : PedersenBindingAdversary G p) : ℝ≥0∞ :=
  pedersenBindingGame g p A true

/-- A collision finder for the CvHP91 hash receives `h` and outputs two inputs in `ℤ_p²`. -/
abbrev CvHPAdversary (G : Type*) (p : ℕ) := G → PMF ((ZMod p × ZMod p) × (ZMod p × ZMod p))

/-- $\mathrm{Game}^{\mathrm{cr}}$ for `H_{g,h}(x₁, x₂) = g^{x₁} h^{x₂}`: sample `h` uniformly
from `G ∖ {1}` (the set of generators of `G` when `|G|` is prime), run the adversary on `h`, and output
whether it returned two distinct inputs with the same hash. -/
noncomputable def cvhpCollisionGame [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    (A : CvHPAdversary G p) : PMF Bool :=
  (uniformNonOne G).bind fun h =>
    (A h).bind fun out =>
      PMF.pure (decide (out.1 ≠ out.2 ∧
        pedersen g h out.1.1 out.1.2 = pedersen g h out.2.1 out.2.2))

/-- $\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} := \Pr[\mathrm{Game}^{\mathrm{cr}}_{\mathcal A} = 1]$. -/
noncomputable def cvhpCollisionAdv [Fintype G] [DecidableEq G] (g : G) (p : ℕ)
    (A : CvHPAdversary G p) : ℝ≥0∞ :=
  cvhpCollisionGame g p A true

/-! ## The KR00 chameleon hash -/

/-- `TCol(x, m, r, m') = r + (m - m')/x` in `ℤ_p`. -/
def kr00TCol {p : ℕ} (x m r m' : ZMod p) : ZMod p := r + (m - m') * x⁻¹

/-- A collision finder for the KR00 chameleon hash receives the hash key `h = g^x` and outputs
`(m, r, m', r')`. -/
abbrev KR00Adversary (G : Type*) (p : ℕ) := G → PMF ((ZMod p × ZMod p) × (ZMod p × ZMod p))

/-- $\mathrm{Game}^{\mathrm{cr}}$ for the KR00 chameleon hash: `KeyGen` samples `x ← ℤ_p^*` and
sets `hk = h = g^x`; the adversary receives `h` and wins if it outputs `(m, r), (m', r')` with
`m ≠ m'` and `CH(h, m; r) = CH(h, m'; r')`. -/
noncomputable def kr00CollisionGame [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (A : KR00Adversary G p) : PMF Bool :=
  (uniformNonZero p).bind fun x =>
    (A (g ^ x.val)).bind fun out =>
      PMF.pure (decide (out.1.1 ≠ out.2.1 ∧
        pedersen g (g ^ x.val) out.1.1 out.1.2 = pedersen g (g ^ x.val) out.2.1 out.2.2))

/-- $\mathrm{Adv}^{\mathrm{cr}}_{\mathcal A} := \Pr[\mathrm{Game}^{\mathrm{cr}}_{\mathcal A} = 1]$. -/
noncomputable def kr00CollisionAdv [DecidableEq G] (g : G) (p : ℕ) [NeZero p]
    (A : KR00Adversary G p) : ℝ≥0∞ :=
  kr00CollisionGame g p A true

end CryptologyCity


