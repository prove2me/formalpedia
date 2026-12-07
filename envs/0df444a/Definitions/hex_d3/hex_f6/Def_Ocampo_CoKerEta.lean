-- Prove2me | Definitions.hex_d3.hex_f6.Def_Ocampo_CoKerEta
-- name    : Ocampo_CoKerEta
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T09:44:44.258835+00:00
-- url     : https://prove2.me/theorems/d3f6e208-917e-5904-b1f1-e0b17db7fb15
-- title:
--   The cokernel of the restricted homomorphism $\eta_k$
-- statement:
--   The cokernel of the strand-forgetting homomorphism $\eta_k$ restricted to the quasi-Brunnian group — the group whose isomorphism type is computed in Teorema 2.2.13 of the thesis.
--
--   For $1 \le k \le m-1$, the thesis shows $\eta_k(Q^k\mathrm{Brun}_m(M)) \subseteq \mathrm{Brun}_{m-k}(M)$ and that the image $R_{m-k}(M) = \eta_k(Q^k\mathrm{Brun}_m(M))$ is a **normal** subgroup of $\mathrm{Brun}_{m-k}(M)$ (pp. 55–56). The cokernel is
--   $$\mathrm{coKer}(\eta_k) = \mathrm{Brun}_{m-k}(M)\,\big/\,\eta_k\bigl(Q^k\mathrm{Brun}_m(M)\bigr).$$
--
--   `CoKerEta k m M p₀` realizes this quotient: the quotient of the Brunnian group $\mathrm{Brun}_{m-k}(M)$ — at the base configuration obtained by deleting the first $k$ points of $p_0$ — by the **normal closure** of the image $\eta_k(Q^k\mathrm{Brun}_m(M))$. Since the image is normal by the thesis, the quotient by the normal closure coincides with the cokernel of Teorema 2.2.13.
--
--   **Formalization Note.** The `Group` instance on `CoKerEta` is transferred from the subgroup-quotient construction by `infer_instance`; the definition and the instance are `noncomputable`.
-- source:
--   Oscar Eduardo Ocampo Uribe, "Grupos de tranças Brunnianas e grupos de homotopia da esfera S²", PhD thesis, Universidade de São Paulo, 2013, https://scholar.archive.org/work/nil2gnhwfjgflnhznhmtfgjbsa/access/wayback/http://www.teses.usp.br/teses/disponiveis/45/45131/tde-27092013-115220/publico/Oscar_Ocampo_Tese_Doutorado.pdf — pp. 55–56 (the restriction $\eta_k : Q^k\mathrm{Brun}_m(M) \to \mathrm{Brun}_{m-k}(M)$, its image $R_{m-k}(M)$ and its normality); Teorema 2.2.13, p. 56 (the cokernel computed).

import Mathlib
import Definitions.hex_a5.hex_de.Def_Ocampo_OrderedConfiguration
import Definitions.hex_2e.hex_2e.Def_Ocampo_PureBraidGroup
import Definitions.hex_58.hex_69.Def_Ocampo_Brunnian
import Definitions.hex_25.hex_3d.Def_Ocampo_QuasiBrunnian

/-!
# Ocampo — the cokernel of the homomorphism η_k

The cokernel of the restriction of $\eta_k$ to the quasi-Brunnian group, the group
whose isomorphism type is computed in Teorema 2.2.13 (Teorema 6) of Ocampo's thesis:
for $1 \le k \le m-1$ the homomorphism $\eta_k : B_{k,m-k}(M) \to B_{m-k}(M)$
(forgetting the first $k$ strands) restricts to
$$\eta_k : Q^k\mathrm{Brun}_m(M) \to \mathrm{Brun}_{m-k}(M),$$
because $\eta_k(Q^k\mathrm{Brun}_m(M)) \subseteq \mathrm{Brun}_{m-k}(M)$
(thesis, p. 55–56). Its cokernel is
$$\mathrm{coKer}(\eta_k) = \mathrm{Brun}_{m-k}(M)\,/\,\eta_k\bigl(Q^k\mathrm{Brun}_m(M)\bigr),$$
and Teorema 2.2.13 proves $\eta_k(Q^k\mathrm{Brun}_m(M)) = R_{m-k}(M)$, which is a
normal subgroup of $\mathrm{Brun}_{m-k}(M)$ (normality is proved on pp. 55–56 of the
thesis). The group defined here is the quotient of $\mathrm{Brun}_{m-k}(M)$ by the
normal closure of the image of $\eta_k$; since the image is normal by the thesis,
this coincides with the cokernel of Teorema 2.2.13.
-/

namespace Ocampo

/-- The cokernel of the restricted homomorphism
$\eta_k : Q^k\mathrm{Brun}_m(M) \to \mathrm{Brun}_{m-k}(M)$: the quotient of the
Brunnian group $\mathrm{Brun}_{m-k}(M)$ at the base configuration obtained by
deleting the first `k` points of `p₀`, by the normal closure of the image of
$\eta_k$ restricted to the quasi-Brunnian group $Q^k\mathrm{Brun}_m(M)$. By the
thesis (pp. 55–56) the image $\eta_k(Q^k\mathrm{Brun}_m(M)) = R_{m-k}(M)$ is normal
in $\mathrm{Brun}_{m-k}(M)$, so this is the cokernel of Teorema 2.2.13. -/
noncomputable def CoKerEta (k m : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration m M) : Type :=
  ↥(Brunnian (m - k) M (dropBase k m p₀)) ⧸
    Subgroup.normalClosure
      (Subgroup.comap (Brunnian (m - k) M (dropBase k m p₀)).subtype
        (Subgroup.map (etaHom k m p₀) (QuasiBrunnian k m M p₀)) : Set _)

noncomputable instance instGroupCoKerEta (k m : ℕ) (M : Type) [TopologicalSpace M]
    (p₀ : OrderedConfiguration m M) : Group (CoKerEta k m M p₀) := by
  unfold CoKerEta
  infer_instance

end Ocampo


