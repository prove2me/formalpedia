-- Prove2me | Definitions.hex_42.hex_ba.Def_RPLib_FX_MoA_024
-- name    : RPLib_FX_MoA_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:42:44.570542+00:00
-- url     : https://prove2.me/theorems/42baf364-755c-5c3b-8f64-1acab6832d2c
-- title:
--   Katz's fourth-moment reduction, library file 024
-- statement:
--   File 024 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLin_LerH`: S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_da.hex_9b.Def_RPLib_FX_MoA_007
import Definitions.hex_d8.hex_ad.Def_RPLib_FX_MoA_022

/-!
# Katz's fourth-moment reduction, library file 024

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLin_LerH`: S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLin_LerH =====
section

/-!
# S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly

`keyIsoP`, `keyVanish`, `hcLerayMidL` (the middle of `hcLerayEquiv`, `Λ`-linearly).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLeray

universe u

section HcL

variable {Λ : Type u} [CommRing Λ] {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- The middle of `hcLerayEquiv` (`keyIso`, then one-row Leray for `prodPr`), `Λ`-linearly. -/
def hcLerayMidL {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (i : ℕ)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F)) (m : ℕ) :
    H Λ ((d.ext Λ).obj (((c0.baseChange g).Rshriek Λ i).obj F)) m ≃ₗ[Λ]
      H Λ (((c0.prod d).ext Λ).obj F) (m + i) :=
  (HisoL Λ (keyIsoP c0 d gZ hP i F).symm m).trans
    (lerayPushEquivL Λ (prodPr c0 d) (((c0.prod d).ext Λ).obj F) i (keyVanish c0 d gZ hP F i hF) m)

end HcL

end RamanujanPetersson.EtLin

end

end


