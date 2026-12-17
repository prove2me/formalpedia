-- Prove2me | Definitions.hex_58.hex_3c.Def_RPLib_FX_MoB_021
-- name    : RPLib_FX_MoB_021
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:42:25.450483+00:00
-- url     : https://prove2.me/theorems/583c9ce9-1218-5f31-ba9f-21b81bcdb996
-- title:
--   Katz's fourth-moment reduction, library file 021
-- statement:
--   File 021 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Top4`: S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_72.hex_82.Def_RPLib_FX_MoB_008
import Definitions.hex_48.hex_99.Def_RPLib_FX_MoB_009

/-!
# Katz's fourth-moment bound, library file 021

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Top4`: S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Top4 =====
section

/-!
# S4-MomentB, top-corner Leray, part 4: compactly supported cohomology of `X0 ×_S Y`

D2 geometry of EtLeray RelSh: `f : X0 ×_S Y ⟶ Y` the base change of `f0` (computed by `c0.baseChange g`),
`g ∘ f` computed by `c0.prod d`. If `R^q f_! F = 0` for `q > Q` and `H^k(d.P, M) = 0` for every sheaf `M`
and every `k > m`, then **`hcTopEquiv`**: `H^(m+Q)_c(X0 ×_S Y, F) ≃+ H^m_c(Y, R^Q f_! F)`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (Q : ℕ)
  (hF : ∀ q : ℕ, Q < q → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

/-- **Top-corner Leray for `H_c` of `X0 ×_S Y`**: `R^q f_! F = 0` for `q > Q` and `H^(>m)(d.P, -) = 0` ⇒
`H^(m+Q)_c(X0 ×_S Y, F) ≃+ H^m_c(Y, R^Q f_! F)`. -/
def hcTopEquiv (m : ℕ) (hY : ∀ (M : EtSh Λ d.P) (k : ℕ), m < k → ∀ e : H Λ M k, e = 0) :
    (c0.prod d).Hc Λ Set.univ F (m + Q) ≃+ d.Hc Λ Set.univ (((c0.baseChange g).Rshriek Λ Q).obj F) m :=
  (hcUnivExtEquiv (c0.prod d) F (m + Q)).trans
    ((topPushEquiv (prodPr c0 d) m hY Q _ (isZero_rderPr_gt c0 d gZ hP F Q hF)).symm.trans
      ((extIsoR (unitSh Λ d.P) (keyIso c0 d gZ hP Q F) m).trans
        (hcUnivExtEquiv d _ m).symm))

end RamanujanPetersson.MomentB

end

end


