-- Prove2me | Definitions.hex_f8.hex_91.Def_RPLib_FX_EtLerayHcL_002
-- name    : RPLib_FX_EtLerayHcL_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-30T15:15:36.119683+00:00
-- url     : https://prove2.me/theorems/f8915156-4fee-5c53-8385-e6040c57c9af
-- title:
--   One-row Leray isomorphism for étale cohomology with compact supports, library file 002
-- statement:
--   File 002 of the library for the one-row Leray isomorphism in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
--
--   **Formalization note.** One file of a library formalizing the one-row Leray isomorphism for étale cohomology with compact supports: for $X_0$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $Y$ an $S$-scheme with a compactification over $S$, $f\colon X_0 \times_S Y \to Y$ the projection and $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$): if $R^q f_! F = 0$ for $q \ne i$, then $H^m_c(Y, R^i f_! F) \cong H^{m+i}_c(X_0 \times_S Y, F)$. It also contains the abstract one-row Grothendieck spectral sequence ($\operatorname{Ext}^m(A, R^i N) \cong \operatorname{Ext}^{m+i}(LA, N)$ for an exact left adjoint $L$ when $R^q N = 0$ for $q \ne i$). It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), §5.1, Lecture Notes in Math. 305, Springer (1973); A. Grothendieck, Sur quelques points d'algèbre homologique, Tôhoku Math. J. 9 (1957) (spectral sequence of a composite functor); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022
import Definitions.hex_e8.hex_cd.Def_RPLib_FX_EtLerayHcL_001

/-!
# One-row Leray isomorphism for étale cohomology with compact supports, library file 002

Declarations of the formalization of the one-row compactly supported Leray isomorphism
H^m_c(Y, R^i f_! F) ≅ H^(m+i)_c(X_0 ×_S Y, F) (when R^q f_! F = 0 for q ≠ i) for étale sheaves of
Λ-modules, together with the abstract one-row Grothendieck spectral sequence it uses, re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLeray_HcL`: S4-EtLeray, part 13: one-row Leray for compact supports (P5)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLeray_HcL =====
section

/-!
# S4-EtLeray, part 13: one-row Leray for compact supports (P5)

For `X := X0 ×_S Y ⟶ Y` with compactifications `c0 : Cpt f0`, `d : Cpt g`, `H_c` of `X` computed by
`c0.prod d` and `R^q f_!` computed by `c0.baseChange g`:
* `prodPr c0 d : P0 ×_S Pd ⟶ Pd`; `hcUnivExtEquiv c F n : H^n_c(X, F) ≃+ H^n(P, c.ext F)`;
* **`hcLerayEquiv`**: if `R^q f_! F = 0` for `q ≠ i`, then `H^m_c(Y, R^i f_! F) ≃+ H^(m+i)_c(X, F)`
  (`Zd` of finite type over a field, proper base change for `P0 ×_S Zd ⟶ Zd` at the closed points off `Y`).
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **One-row Leray for compact supports**: `H^m_c(Y, R^i f_! F) ≃+ H^(m+i)_c(X0 ×_S Y, F)` when
`R^q f_! F = 0` for `q ≠ i`. -/
def hcLerayEquiv {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (i : ℕ)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F)) (m : ℕ) :
    d.Hc Λ Set.univ (((c0.baseChange g).Rshriek Λ i).obj F) m ≃+ (c0.prod d).Hc Λ Set.univ F (m + i) :=
  (hcUnivExtEquiv d _ m).trans <|
    (Hiso Λ (keyIso c0 d gZ hP i F).symm m).trans <|
      (lerayPushEquiv (prodPr c0 d) (((c0.prod d).ext Λ).obj F) i
        (fun q hq => IsZero.of_iso (Functor.map_isZero _ (hF q hq)) (keyIso c0 d gZ hP q F)) m).trans
        (hcUnivExtEquiv (c0.prod d) F (m + i)).symm

end RamanujanPetersson.EtLeray

end

end


