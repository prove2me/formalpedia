-- Prove2me | Definitions.hex_75.hex_9e.Def_Ocampo_MoorePiPureBraid
-- name    : Ocampo_MoorePiPureBraid
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:45:12.058607+00:00
-- url     : https://prove2.me/theorems/759e6520-e47d-5c21-aeaa-3f2348529f5f
-- title:
--   The Moore homotopy groups $\pi_n(P(M))$ of the pure-braid $\Delta$-group
-- statement:
--   The $n$-th Moore homotopy group of the pure-braid $\Delta$-group $P(M)$ (thesis, §1.3.1, p. 28 and Example 3.1.1, p. 76).
--
--   The pure braid groups $P_{n+1}(M)$, with the face homomorphisms $d_j$ induced by forgetting strands, form a $\Delta$-group. Its Moore complex, Moore cycles and Moore boundaries are (Example 3.1.1, equations (3.1)–(3.4), p. 76)
--   $$N_nP(M) = Q^1\mathrm{Brun}_{n+1}(M), \qquad Z_nP(M) = \mathrm{Brun}_{n+1}(M), \qquad Bd_nP(M) = d_0\bigl(Q^1\mathrm{Brun}_{n+2}(M)\bigr),$$
--   so that the Moore homotopy group is
--   $$\pi_n(P(M)) = \mathrm{Brun}_{n+1}(M)\,\big/\,d_0\bigl(Q^1\mathrm{Brun}_{n+2}(M)\bigr).$$
--   The image $d_0(Q^1\mathrm{Brun}_{n+2}(M))$ is normal in $P_{n+1}(M)$, hence in $\mathrm{Brun}_{n+1}(M)$ (thesis, p. 78), so the coset quotient is a group.
--
--   `MoorePiPureBraid n M q₀` realizes this quotient for the base configurations obtained from $q_0 \in F_{n+2}(M)$ by deleting the first strand: the quotient of the Brunnian group $\mathrm{Brun}_{n+1}(M)$ — at the base configuration $d_0(q_0)$ — by the **normal closure** of the image of $Q^1\mathrm{Brun}_{n+2}(M)$ under the face homomorphism $d_0 : P_{n+2}(M) \to P_{n+1}(M)$. Since that image is normal by the thesis, this coincides with the Moore quotient of §1.3.1.
--
--   **Formalization Note.** The `Group` instance is transferred from the subgroup-quotient construction by `infer_instance`; the definition and the instance are `noncomputable`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — §1.3.1, p. 28 (Moore complex, cycles, boundaries and $\pi_n$ of a $\Delta$-group); Example 3.1.1, equations (3.1)–(3.4), p. 76 ($N_nP(M)$, $Z_nP(M)$, $Bd_nP(M)$ and $\pi_n(P(M))$); p. 78 (normality of the image).

import Mathlib
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian

/-!
# Ocampo — Moore homotopy groups of the pure-braid Δ-group

Let $M$ be a surface with a fixed nested family of base configurations. The family
$P(M) = \{P_{n+1}(M)\}_{n \ge 0}$ of pure braid groups, with face homomorphisms
$d_j : P_{n+1}(M) \to P_n(M)$ induced by forgetting the $(j+1)$-th strand
(0-based index $j = 0, \dots, n$; thesis, equation (1.10) and Example 1.3.2),
is a $\Delta$-group (thesis, §1.3.1).

The Moore complex of a $\Delta$-group $G$ is
$N_nG = \bigcap_{j=1}^{n} \mathrm{Ker}(d_j : G_n \to G_{n-1})$, the Moore cycles are
$Z_nG = \bigcap_{j=0}^{n} \mathrm{Ker}(d_j : G_n \to G_{n-1})$ and the Moore
boundaries are $Bd_nG = d_0(N_{n+1}G)$; the $n$-th Moore homotopy group is the set
of cosets $\pi_n(G) = Z_nG / Bd_nG$ (thesis, §1.3.1, p. 28).

For the $\Delta$-group $P(M)$ of pure braid groups these groups are computed in
Example 3.1.1 (equations (3.1)–(3.4), pp. 77–78):
$$N_nP(M) = Q^1\mathrm{Brun}_{n+1}(M), \qquad
  Z_nP(M) = \mathrm{Brun}_{n+1}(M), \qquad
  Bd_nP(M) = d_0\bigl(Q^1\mathrm{Brun}_{n+2}(M)\bigr),$$
so that
$$\pi_n(P(M)) = \mathrm{Brun}_{n+1}(M)\,/\,d_0\bigl(Q^1\mathrm{Brun}_{n+2}(M)\bigr).$$
The image $d_0(Q^1\mathrm{Brun}_{n+2}(M))$ is normal in $P_{n+1}(M)$, hence in
$\mathrm{Brun}_{n+1}(M)$ (thesis, p. 78), so the coset quotient is a group and
coincides with the quotient by the normal closure encoded here.
-/

namespace Ocampo

/-- The $n$-th Moore homotopy group of the pure-braid $\Delta$-group $P(M)$:
$$\pi_n(P(M)) = \mathrm{Brun}_{n+1}(M) / d_0(Q^1\mathrm{Brun}_{n+2}(M))$$
(thesis, Example 3.1.1, equation (3.4)), computed as the quotient of
$\mathrm{Brun}_{n+1}(M)$ at the base configuration $d_0(q_0)$ by the normal closure
of the image of $Q^1\mathrm{Brun}_{n+2}(M)$ under the face homomorphism
$d_0 : P_{n+2}(M) \to P_{n+1}(M)$. The image is normal by the thesis (p. 78), so
this is the Moore quotient of §1.3.1. -/
noncomputable def MoorePiPureBraid (n : ℕ) (M : Type) [TopologicalSpace M]
    (q₀ : OrderedConfiguration (n + 2) M) : Type :=
  ↥(Brunnian (n + 1) M (forgetPoint 0 q₀)) ⧸
    Subgroup.normalClosure
      (Subgroup.comap (Brunnian (n + 1) M (forgetPoint 0 q₀)).subtype
        (Subgroup.map (forgetStrandHom (0 : Fin (n + 2)) q₀)
          (QuasiBrunnian 1 (n + 2) M q₀)) : Set _)

noncomputable instance instGroupMoorePiPureBraid (n : ℕ) (M : Type) [TopologicalSpace M]
    (q₀ : OrderedConfiguration (n + 2) M) : Group (MoorePiPureBraid n M q₀) := by
  unfold MoorePiPureBraid
  infer_instance

end Ocampo


