-- Prove2me | Definitions.hex_6b.hex_f6.Def_ConstructiveMOE_TA
-- name    : ConstructiveMOE_TA
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:45.791705+00:00
-- url     : https://prove2.me/theorems/6bf646ea-710a-5e93-8576-44d1d6a9bb40
-- title:
--   The finite-dimensional operator $T_A=\sum_{i\ne j}A_{ij}U_i^*U_j$ (3.7)
-- statement:
--   For a $k\times k$ matrix $A$,
--   $$T_A:=\sum_{i\ne j}A_{ij}U_i^*U_j=\sum_{i\ne j}A_{ij}\lambda_G(a_i^{-1}a_j)\qquad(3.7),$$
--   a $d\times d$ matrix on $\ell^2(G)$, $G=SL_2(\mathbb Z/M\mathbb Z)$; $^*$ is the conjugate transpose. The normalized trace $\tau_d(T)=\operatorname{Tr}(T)/d$ (3.6) is `ntr` of the module `Channel`.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 3.1, p. 6, (3.6)–(3.7)

import Mathlib
import Definitions.hex_1c.hex_88.Def_ConstructiveMOE_Sanov

open Matrix

/-!
# The finite-dimensional operators `T_A`

Shou–Gorshkov, arXiv:2609.23946v2, Section 3.1, p. 6, (3.6)–(3.7) (and (2.9), p. 5).

For a `k × k` matrix `A`, `T_A := Σ_{i ≠ j} A_ij U_i* U_j = Σ_{i ≠ j} A_ij λ_G(a_i^{−1} a_j)` (3.7),
a `d × d` matrix acting on `ℓ²(G)`, `G = SL₂(Z/MZ)`; `*` is the conjugate transpose. The normalized
trace `τ_d(T) = Tr(T)/d` (3.6) is `ConstructiveMOE.ntr` (module `Channel`).
-/

namespace ConstructiveMOE

noncomputable section

/-- `T_A := Σ_{i ≠ j} A_ij U_i* U_j` (3.7). -/
def TA (k m : ℕ) [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (SLmod k m) (SLmod k m) ℂ :=
  ∑ i, ∑ j, if i = j then 0 else A i j • ((Ugen k m i)ᴴ * Ugen k m j)

end

end ConstructiveMOE


