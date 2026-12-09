-- Prove2me | Definitions.hex_46.hex_2c.Def_RPLib_FX_EtH2C_060
-- name    : RPLib_FX_EtH2C_060
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:55:09.950392+00:00
-- url     : https://prove2.me/theorems/462c7434-9725-58a3-9483-76af03a23664
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 060
-- statement:
--   File 060 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_ParHom`: S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`
--   * `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_79.hex_06.Def_RPLib_FX_EtH2C_057
import Definitions.hex_27.hex_a1.Def_RPLib_FX_EtH2C_058

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 060

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_ParHom`: S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`
* `S4.Def_RP_EtCompact_ParExt`: S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_ParHom =====
section

/-!
# S4-EtCompact, (c) T8 part 1: the comparison map `H¹(P¹, j_* G) → H¹_par(π₁, G_η̄)`

* `h1ParHom j K hG` (`h1Equiv ∘ resPush`, corestricted to `H1par` by `ParNec.h1Equiv_resPush_mem`);
* `h1ParHom_bijective` (injective by `ParInj.resPush_injective`, surjective by (T5) `exists_resPush_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- `h1ParHom` is bijective: injective by `ParInj.resPush_injective`, surjective by (T5) `exists_resPush_eq`. -/
theorem h1ParHom_bijective : Function.Bijective (h1ParHom j K hG) :=
  ⟨fun x y h => ParInj.resPush_injective j G ((h1Equiv A K hG).injective (congrArg Subtype.val h)),
    fun x => (ParExt.exists_resPush_eq j K hG x.1 x.2).imp fun _ he => Subtype.ext he⟩

end RamanujanPetersson.EtCompact.ParExt

end

end

-- ===== S4.Def_RP_EtCompact_ParExt =====
section

/-!
# S4-EtCompact, (c) T8: `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`

* **`h1ParEquiv j K hG : H Λ (j_* G) 1 ≃+ H1par (fibRep G) ⊤ (s ↦ inertP1 K j s)`** (T8), with `h1ParEquiv_apply`
  (`= h1Equiv ∘ resPush`).

Chain (split 2026-11-20 for the per-file kernel budget): `ParPush` (`unitPush`, `push_shortExact`,
`resPush_unitPush`) -> `ParT5` (`exists_resPush_eq`) -> `ParHom` (`h1ParHom`, `h1ParHom_bijective`) -> `ParExt`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.ParExt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- **(T8) `H¹(P¹, j_* G) ≃ H¹_par(π₁, G_η̄)`** for `j : Spec A ⟶ P¹` open and `G` lisse. -/
def h1ParEquiv : H Λ ((push j Λ).obj G) 1 ≃+ CurveCoh.H1par (EssSurj.fibRep A K G hG) ⊤
    (fun s : {s : P1 k // s ∉ Set.range j} => Inert.inertP1 K j s.1) :=
  AddEquiv.ofBijective (h1ParHom j K hG) (h1ParHom_bijective j K hG)

end RamanujanPetersson.EtCompact.ParExt

end

end


