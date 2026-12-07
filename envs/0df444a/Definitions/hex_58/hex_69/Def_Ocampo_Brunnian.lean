-- Prove2me | Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
-- name    : Ocampo_Brunnian
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:43:42.348307+00:00
-- url     : https://prove2.me/theorems/58690d33-6291-5103-a8a5-6db6512bb862
-- title:
--   The Brunnian braid group $\mathrm{Brun}_n(M)$
-- statement:
--   The Brunnian braid group of a space with $n$ strands (thesis, §2.1, pp. 37–38):
--   $$\mathrm{Brun}_n(M) = \bigcap_{j=0}^{n-1} \mathrm{Ker}\bigl(d_j : P_n(M) \to P_{n-1}(M)\bigr),$$
--   the subgroup of the pure braid group $P_n(M)$, at the base configuration $p_0$, consisting of the braids that become the identity braid as soon as any single strand is forgotten. Here $d_j$ is the face homomorphism forgetting the $j$-th strand, with 0-based index $j$.
--
--   **Formalization Note.** Defined as `⨅ j : Fin n, MonoidHom.ker (forgetStrandHom j p₀)`, a `Subgroup` of `PureBraidGroup n M p₀`; the definition is `noncomputable`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — §2.1, pp. 37–38 (definition of the Brunnian braid group $\mathrm{Brun}_n(M) = \bigcap_{i=1}^{n} \mathrm{Ker}(\rho_i^*)$).

import Mathlib
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup

/-!
# Ocampo — the Brunnian braid group of a surface

The Brunnian braid group $\mathrm{Brun}_n(M)$ of a surface $M$ with $n$ strands
(Ocampo's thesis, Chapter 2, §2.1, p. 37–38): the subgroup of the pure braid group
$P_n(M)$ consisting of the braids that become the identity braid when any single
strand is forgotten,
$$\mathrm{Brun}_n(M) = \bigcap_{i=1}^{n} \mathrm{Ker}(\rho_i^*),$$
where $\rho_i^* : P_n(M) \to P_{n-1}(M)$ is the homomorphism induced by forgetting
the $i$-th strand. Here the strands are numbered 0-based, matching the face
homomorphisms `forgetStrandHom j`.
-/

namespace Ocampo

/-- The Brunnian braid group $\mathrm{Brun}_n(M)$ as a subgroup of the pure braid
group $P_n(M)$ at the base configuration `p₀`: the intersection of the kernels of
all $n$ strand-forgetting homomorphisms (thesis, §2.1, p. 37–38). -/
noncomputable def Brunnian (n : ℕ) (M : Type) [TopologicalSpace M] (p₀ : OrderedConfiguration n M) :
    Subgroup (PureBraidGroup n M p₀) :=
  ⨅ j : Fin n, MonoidHom.ker (forgetStrandHom j p₀)

end Ocampo


