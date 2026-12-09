-- Prove2me | Definitions.hex_c4.hex_fc.Def_RPLib_FX_EtOrth_002
-- name    : RPLib_FX_EtOrth_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T03:56:43.157283+00:00
-- url     : https://prove2.me/theorems/c4fcc1c7-49fa-5457-bd4d-a974779dfe22
-- title:
--   Low-degree Leray isomorphism for étale cohomology with compact supports, library file 002
-- statement:
--   File 002 of the library for the low-degree Leray isomorphism in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_Low1E`: S4-EtOrth, part 3: the LOW1 isomorphism
--
--   **Formalization note.** One file of a library formalizing the low-degree Leray isomorphism for étale cohomology with compact supports: for $X_0$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $Y$ an $S$-scheme with a compactification over $S$, $f\colon X_0 \times_S Y \to Y$ the projection and $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$): if $R^0 f_! F = 0$, then $H^0_c(X_0 \times_S Y, F) = 0$ and $H^0_c(Y, R^1 f_! F) \cong H^1_c(X_0 \times_S Y, F)$. It also contains the abstract low-degree statement ($\operatorname{Ext}^0(A, R^1 N) \cong \operatorname{Ext}^1(LA, N)$ for an exact left adjoint $L$ when $R^0 N = 0$). It builds on the proper base change and one-row Leray libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`, `RPLib_FX_EtLerayHcL_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), §5.1, Lecture Notes in Math. 305, Springer (1973); A. Grothendieck, Sur quelques points d'algèbre homologique, Tôhoku Math. J. 9 (1957) (spectral sequence of a composite functor); C. A. Weibel, An Introduction to Homological Algebra, Cambridge University Press (1994), §5.8; J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_ac.hex_aa.Def_RPLib_FX_EtOrth_001

/-!
# One-row Leray isomorphism for étale cohomology with compact supports, library file 002

Declarations of the formalization of the one-row compactly supported Leray isomorphism
H^m_c(Y, R^i f_! F) ≅ H^(m+i)_c(X_0 ×_S Y, F) (when R^q f_! F = 0 for q ≠ i) for étale sheaves of
Λ-modules, together with the abstract one-row Grothendieck spectral sequence it uses, re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_Low1E`: S4-EtOrth, part 3: the LOW1 isomorphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_Low1E =====
section

/-!
# S4-EtOrth, part 3: the LOW1 isomorphism

Built from the generic `low1Gen` / `subsingleton_ext_zero_of_iso` (Low1G) in one application each, to keep the
kernel cost low. In the S4-EtLeray D2 setting (`c0 : Cpt f0`, `d : Cpt g`, `X = X0 ×_S Y ⟶ Y`, `H_c(X)` by `c0.prod d`,
  `R^q f_!` by `c0.baseChange g`), if `R^0 f_! F = 0`:
  **`hcLow1Equiv`**: `H^0_c(Y, R¹ f_! F) ≃+ H^1_c(X, F)`;
  `subsingleton_hc0_rshriek_one`: `H^1_c(X, F) = 0 ⟹ H^0_c(Y, R¹ f_! F) = 0`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **Low-degree Leray for compact supports (LOW1)**: `H^0_c(Y, R¹ f_! F) ≃+ H^1_c(X0 ×_S Y, F)` when
`R^0 f_! F = 0`. -/
def hcLow1Equiv {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (h0 : IsZero (((c0.baseChange g).Rshriek Λ 0).obj F)) :
    d.Hc Λ Set.univ (((c0.baseChange g).Rshriek Λ 1).obj F) 0 ≃+ (c0.prod d).Hc Λ Set.univ F 1 :=
  haveI : PreservesLimitsOfSize (push (prodPr c0 d) Λ) := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits (push (prodPr c0 d) Λ) := inferInstance
  low1Gen (pullAdj (prodPr c0 d) Λ) (unitSh Λ d.P) (injectiveResolution _) (isZero_push_ext c0 d gZ hP F h0)
    (EtMV.pullUnit Λ (prodPr c0 d)) ((d.ext Λ).mapIso (cutUnivIso _) ≪≫ (keyIso c0 d gZ hP 1 F).symm)
    (((c0.prod d).ext Λ).mapIso (cutUnivIso F).symm)

end RamanujanPetersson.EtOrth

end

end


