-- Prove2me | Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
-- name    : Ocampo_PureBraidGroup
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:43:16.285687+00:00
-- url     : https://prove2.me/theorems/2e2e8a18-4cdd-5cd8-bed2-fe42f791ad28
-- title:
--   Pure braid groups $P_n(M)$ and the face homomorphisms $d_j$, $\eta_k$
-- statement:
--   The pure braid group of a topological space as the fundamental group of its ordered configuration space (thesis, Example 1.3.2, pp. 26–27), with the strand-forgetting homomorphisms:
--
--   1. `PureBraidGroup n M p₀` is $P_n(M) = \pi_1(F_n(M), p_0)$, the fundamental group of the ordered configuration space at the base configuration $p_0$. The choice of $p_0$ is a parameter of every object of the formalization, mirroring the thesis, where the base configuration is fixed once and for all.
--   2. `forgetStrandHom j p₀` is the face homomorphism $d_j : P_n(M) \to P_{n-1}(M)$ induced by the continuous map forgetting the $j$-th strand (0-based), i.e. `FundamentalGroup.map (forgetPointMap j)` (thesis equation (1.10), p. 27, and p. 44, where the $d_j$ restricted to pure braids are the Fadell–Neuwirth homomorphisms).
--   3. `etaHom k m p₀` is $\eta_k : P_m(M) \to P_{m-k}(M)$, induced by deleting the first $k$ points of the base configuration; the thesis has $\eta_k = d_1 \circ \cdots \circ d_k$ (Proposition 2.2.2, Definition 2.2.4).
--
--   The group structure of $P_n(M)$ is transferred from Mathlib's `Group (FundamentalGroup X x)` instance, so each `PureBraidGroup` is a `Group` and the two maps are `MonoidHom`s.
--
--   **Formalization Note.** All three declarations are `noncomputable`, following `FundamentalGroup`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Example 1.3.2, pp. 26–27 ($P_{n+1}(M) = \pi_1(F_{n+1}M, (q_0,\dots,q_n))$); p. 44 (face homomorphisms $d_j$); Proposition 2.2.2 and Definition 2.2.4 ($\eta_k = d_1 \circ \cdots \circ d_k$).

import Mathlib
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration

/-!
# Ocampo — pure braid groups of a surface and the face homomorphisms

The pure braid group $P_n(M)$ of a topological space $M$ as the fundamental group
of the ordered configuration space (Ocampo's thesis, Example 1.3.2, p. 26–27:
$P_{n+1}(M) = \pi_1(F_{n+1}M, (q_0, q_1, \dots, q_n))$, where $(q_0,\dots,q_n)$
is the base configuration), together with:

* `forgetStrandHom j` — the face homomorphism
  $d_j : P_n(M) \to P_{n-1}(M)$ induced by the strand-forgetting map `forgetPointMap j`
  (thesis, p. 44: the $d_j$ restricted to the pure braid group $P_m(M)$ are exactly the
  usual homomorphisms induced by the Fadell–Neuwirth fibration);
* `etaHom k` — the homomorphism $\eta_k : P_m(M) \to P_{m-k}(M)$ forgetting the first
  $k$ strands (thesis, Proposition 2.2.2: $\eta_k = d_1 \circ \cdots \circ d_k$,
  induced by the generalized Fadell–Neuwirth fibration).

The choice of base configuration $p_0$ is a parameter: all groups are taken at the
base points obtained from $p_0$ by deleting strands, exactly as in the thesis, where
the base configuration $(q_1, \dots, q_n)$ is fixed once and for all.
-/

namespace Ocampo

/-- The pure braid group $P_n(M)$ with base configuration `p₀`:
the fundamental group of the ordered configuration space $F_n(M)$. -/
noncomputable def PureBraidGroup (n : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration n M) : Type :=
  FundamentalGroup (OrderedConfiguration n M) p₀

noncomputable instance instGroupPureBraidGroup (n : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration n M) : Group (PureBraidGroup n M p₀) :=
  inferInstanceAs (Group (FundamentalGroup (OrderedConfiguration n M) p₀))

/-- The face homomorphism $d_j : P_n(M) \to P_{n-1}(M)$ that forgets the `j`-th
strand (0-based), induced by the continuous map `forgetPointMap j`
(thesis, equation (1.10) and p. 44). -/
noncomputable def forgetStrandHom {n : ℕ} {M : Type} [TopologicalSpace M]
    (j : Fin n) (p₀ : OrderedConfiguration n M) :
    PureBraidGroup n M p₀ →* PureBraidGroup (n - 1) M (forgetPoint j p₀) :=
  FundamentalGroup.map (forgetPointMap j) p₀

/-- The homomorphism $\eta_k : P_m(M) \to P_{m-k}(M)$ forgetting the first `k`
strands (thesis, Proposition 2.2.2 and Definition 2.2.4), induced by the
continuous map `dropMap k m`. -/
noncomputable def etaHom (k m : ℕ) {M : Type} [TopologicalSpace M]
    (p₀ : OrderedConfiguration m M) :
    PureBraidGroup m M p₀ →* PureBraidGroup (m - k) M (dropBase k m p₀) :=
  FundamentalGroup.map (dropMap k m) p₀

end Ocampo


