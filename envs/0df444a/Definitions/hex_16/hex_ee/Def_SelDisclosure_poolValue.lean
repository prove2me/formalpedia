-- Prove2me | Definitions.hex_16.hex_ee.Def_SelDisclosure_poolValue
-- name    : SelDisclosure_poolValue
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:01.843939+00:00
-- url     : https://prove2.me/theorems/16ee02cb-56d0-5813-8420-5bf332a85f56
-- title:
--   Pooled value u_pool(T) = E_q[θ | t ∈ T]
-- statement:
--   The **pooled value** of a set of types $T$ is the receiver's expectation of the state given only that the type lies in $T$: $u_{pool}(T)=\mathbb E_q[\theta\mid t\in T]=\sum_j\theta_j\,q(T\cap\{\text{state }j\})/q(T)$. An **upper pool** of the frontier $\hat{\boldsymbol\mu}(v)$ is $U(\hat{\boldsymbol\mu}(v))\setminus U(M)$ and a **lower pool** is $U(M)\setminus U(\hat{\boldsymbol\mu}(v))$, for a collection of messages $M$.
--
--   **Formalization Note** The value is meaningful when $q(T)>0$; every statement using it assumes this.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 3.2, Definitions 3.1–3.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_9a.hex_d6.Def_SelDisclosure_typeLaw

open MeasureTheory

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The pooled value `u_pool(T) = E_q[θ | t ∈ T]` of a set of types (Gao, arXiv:2204.07191v3,
Section 3.2, p. 17 (PDF 18)): `∑_j θ_j q(T ∩ {state j}) / q(T)`. It is the receiver's
expectation of the state given only that the type is in `T`; it is meaningful when `q(T) > 0`,
which every statement using it assumes. -/
noncomputable def poolValue (G : Game J D) (T : Set (ℝ × Fin J)) : ℝ :=
  (∑ j, G.θ j * (typeLaw G (T ∩ {t | t.2 = j})).toReal) / (typeLaw G T).toReal

end SelDisclosure


