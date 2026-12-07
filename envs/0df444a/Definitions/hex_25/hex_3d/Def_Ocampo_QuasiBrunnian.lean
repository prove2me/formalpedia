-- Prove2me | Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian
-- name    : Ocampo_QuasiBrunnian
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:44:08.215677+00:00
-- url     : https://prove2.me/theorems/253d0021-0e41-5d97-bcad-3fff006401e6
-- title:
--   Quasi-Brunnian $Q^k\mathrm{Brun}_m(M)$ and semi-Brunnian $S^k\mathrm{Brun}_m(M)$ groups
-- statement:
--   The quasi-Brunnian and semi-Brunnian braid groups of order $k$ (thesis, §2.2, Definitions 2.2.1 and 2.2.4).
--
--   1. `QuasiBrunnian k m M p₀` is the pure quasi-Brunnian group
--      $$Q^k\mathrm{Brun}_m(M) = \bigcap_{j=k}^{m-1} \mathrm{Ker}(d_j),$$
--      the intersection of the kernels of the face homomorphisms that forget every strand except the first $k$ (0-based indices $j \ge k$). The thesis defines $Q^k\mathrm{Brun}_m(M)$ as the pure part of the mixed quasi-Brunnian group $Q^k_{BB}\mathrm{Brun}_m(M) \subseteq B_{k,m-k}(M)$ of Definition 2.2.1; by equation (2.3) of Proposition 2.2.3 (p. 46), the pure part equals exactly this intersection of kernels, which is what is encoded here.
--   2. `SemiBrunnian k m M p₀` is the pure semi-Brunnian group
--      $$S^k\mathrm{Brun}_m(M) = \mathrm{Ker}(\eta_k) \cap Q^k\mathrm{Brun}_m(M)$$
--      (Definition 2.2.4), where $\eta_k$ forgets the first $k$ strands; Proposition 2.2.5 shows these braids are pure.
--
--   The case $k = 0$ of both recovers the Brunnian group $\mathrm{Brun}_m(M)$, matching the thesis convention $S^0\mathrm{Brun}_m(M) = \mathrm{Brun}_m(M)$ of Definition 2.2.4.
--
--   **Formalization Note.** Both are subgroups of `PureBraidGroup m M p₀`; both definitions are `noncomputable`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — Definition 2.2.1 (mixed and pure quasi-Brunnian groups); Proposition 2.2.3, equation (2.3), p. 46 (kernel description of the pure part); Definition 2.2.4 (semi-Brunnian groups $S^k\mathrm{Brun}_m(M) = \mathrm{Ker}(\eta_k) \cap Q^k\mathrm{Brun}_m(M)$).

import Mathlib
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian

/-!
# Ocampo — quasi-Brunnian and semi-Brunnian braid groups

The quasi-Brunnian braid groups of order $k$ and the semi-Brunnian braid groups of
order $k$ of Ocampo's thesis (§2.2, Definitions 2.2.1 and 2.2.4), in the pure-braid
encoding used throughout the thesis:

* the mixed quasi-Brunnian group is
  $Q^k_{BB}\mathrm{Brun}_m(M) = \{\beta \in B_{k,m-k}(M) \mid d_j(\beta) = 1,\ j = k+1,\dots,m\}$,
  and its pure part is $Q^k\mathrm{Brun}_m(M) = Q^k_{BB}\mathrm{Brun}_m(M) \cap P_m(M)$
  (Definition 2.2.1);
* by Proposition 2.2.3 (equation (2.3), p. 46), for all $0 \le k \le m$ the pure part
  is exactly the intersection of the kernels of the face homomorphisms that forget
  the last $m - k$ strands,
  $Q^k\mathrm{Brun}_m(M) = \mathrm{Ker}(d_{k+1}) \cap \cdots \cap \mathrm{Ker}(d_m)$,
  and this kernel description is the one encoded here (with 0-based strand indices,
  the kernels of $d_j$ for $j \ge k$);
* the semi-Brunnian group of order $k$ is
  $S^k\mathrm{Brun}_m(M) = \mathrm{Ker}(\eta_k) \cap Q^k\mathrm{Brun}_m(M)$
  (Definition 2.2.4), where $\eta_k : B_{k,m-k}(M) \to B_{m-k}(M)$ forgets the first
  $k$ strands; restricted to pure braids this is encoded by the kernel of the
  pure-braid homomorphism `etaHom k`.

The case $k = 0$ reproduces the Brunnian group: $Q^0\mathrm{Brun}_m(M) =
\mathrm{Brun}_m(M)$ and, by the convention of Definition 2.2.4,
$S^0\mathrm{Brun}_m(M) = \mathrm{Brun}_m(M)$.
-/

namespace Ocampo

/-- The pure quasi-Brunnian group of order `k` with `m` strands,
$Q^k\mathrm{Brun}_m(M)$: the intersection of the kernels of the face homomorphisms
$d_j$ that forget the strands $j = k, k+1, \dots, m-1$ (0-based), i.e. all strands
except the first `k` (thesis, Definition 2.2.1 and equation (2.3) of
Proposition 2.2.3). -/
noncomputable def QuasiBrunnian (k m : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration m M) : Subgroup (PureBraidGroup m M p₀) :=
  ⨅ j : {j : Fin m // k ≤ (j : ℕ)}, MonoidHom.ker (forgetStrandHom j.val p₀)

/-- The pure semi-Brunnian group of order `k` with `m` strands,
$S^k\mathrm{Brun}_m(M) = \mathrm{Ker}(\eta_k) \cap Q^k\mathrm{Brun}_m(M)$
(thesis, Definition 2.2.4; Proposition 2.2.5 shows these braids are pure).
The case `k = 0` gives $\mathrm{Brun}_m(M)$, matching the convention
$S^0\mathrm{Brun}_m(M) = \mathrm{Brun}_m(M)$. -/
noncomputable def SemiBrunnian (k m : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration m M) : Subgroup (PureBraidGroup m M p₀) :=
  MonoidHom.ker (etaHom k m p₀) ⊓ QuasiBrunnian k m M p₀

end Ocampo


