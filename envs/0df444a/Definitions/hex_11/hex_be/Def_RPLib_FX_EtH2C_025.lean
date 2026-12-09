-- Prove2me | Definitions.hex_11.hex_be.Def_RPLib_FX_EtH2C_025
-- name    : RPLib_FX_EtH2C_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:22:35.153513+00:00
-- url     : https://prove2.me/theorems/11be1661-e620-5629-92d4-29fc3a89ab22
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 025
-- statement:
--   File 025 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
--   * `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_05.hex_a3.Def_RPLib_FX_EtH2C_020
import Definitions.hex_71.hex_11.Def_RPLib_FX_EtH2C_022

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 025

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
* `S4.Def_RP_EtCompact_Bridge`: S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`
* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Kappa =====
section

/-!
# S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle

`A` noetherian integrally closed domain, `G` lisse on `Spec A` with fibre representation `ρ = fibRep G` of
`π₁ = Pi1 A K` on `M = G_η̄`, `c` a continuous (locally constant) 1-cocycle.
* `nonempty_realExt`: there is a short exact `0 → G → P → Λ_X → 0` with lisse `P` realizing `c` (`P = F_V` for the
  extension representation `V = M × Λ` of `extRep ρ c` over one Galois cover, `G ≅ F_M`, `Λ_X ≅ F_Λ`);
* `kappa`: its class; **`kappa_eq`**: every short exact sequence realizing `c` has class `κ(c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

variable {A K}
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

section SIso

end SIso

variable (A K)

/-- **The class `κ(c) ∈ H¹(Spec A, G)` of a continuous `π₁`-cocycle `c`.** -/
def kappa {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (c : Pi1 A K → stalk Λ G (genPt A))
    (hc : IsCocycle (EssSurj.fibRep A K G hG) c) (hcl : IsLocallyConstant c) : H Λ G 1 :=
  (Classical.choice (nonempty_realExt A K hG hc hcl)).se.extClass

/-- **Every short exact `0 → G → P → Λ_X → 0` realizing `c` has class `κ(c)`** (`P` arbitrary). -/
theorem kappa_eq {G P : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c) (hcl : IsLocallyConstant c)
    {f : G ⟶ P} {g : P ⟶ unitSh Λ (Spec (CommRingCat.of A))} {hfg : f ≫ g = 0}
    (hS : (ShortComplex.mk f g hfg).ShortExact) {w : stalk Λ P (genPt A)} (h : Realizes A K c f g w) :
    (hS.extClass : H Λ G 1) = kappa A K hG c hc hcl := by
  have := extClass_comp_eq A K hG (Classical.choice (nonempty_realExt A K hG hc hcl)).lis hS
    (Classical.choice (nonempty_realExt A K hG hc hcl)).se h (Classical.choice (nonempty_realExt A K hG hc hcl)).real
    (𝟙 G) (fun τ => gs_id_apply A _)
  rw [Abelian.Ext.comp_mk₀_id] at this
  exact this

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Bridge =====
section

/-!
# S4-EtCompact, O9b part 6: `κ` is additive, kills coboundaries and is injective on `H¹`

* `fibRep_natural`: stalk maps intertwine the fibre representations;
* `kappa_comp` (naturality), **`kappa_add`**, `kappa_zero`, **`kappa_coboundary`** (`κ(dm) = 0`);
* **`exists_coboundary_of_kappa_eq_zero`**: `κ(c) = 0` only for coboundaries.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Naturality of `κ`.** -/
theorem kappa_comp {G₁ G₂ : EtSh Λ (Spec (CommRingCat.of A))} (hG₁ : IsLisse Λ G₁) (hG₂ : IsLisse Λ G₂)
    {c₁ : Pi1 A K → stalk Λ G₁ (genPt A)} {c₂ : Pi1 A K → stalk Λ G₂ (genPt A)}
    (hc₁ : IsCocycle (EssSurj.fibRep A K G₁ hG₁) c₁) (hcl₁ : IsLocallyConstant c₁)
    (hc₂ : IsCocycle (EssSurj.fibRep A K G₂ hG₂) c₂) (hcl₂ : IsLocallyConstant c₂) (u : G₁ ⟶ G₂)
    (hu : ∀ τ, gs A u (c₁ τ) = c₂ τ) :
    (kappa A K hG₁ c₁ hc₁ hcl₁).comp (Abelian.Ext.mk₀ u) (add_zero 1) = kappa A K hG₂ c₂ hc₂ hcl₂ :=
  extClass_comp_eq A K hG₁ (Classical.choice (nonempty_realExt A K hG₂ hc₂ hcl₂)).lis
    (Classical.choice (nonempty_realExt A K hG₁ hc₁ hcl₁)).se (Classical.choice (nonempty_realExt A K hG₂ hc₂ hcl₂)).se
    (Classical.choice (nonempty_realExt A K hG₁ hc₁ hcl₁)).real
    (Classical.choice (nonempty_realExt A K hG₂ hc₂ hcl₂)).real u hu

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_H1 =====
section

/-!
# S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`

* `isRepExt_fibRep`: the generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of
  `π₁`-representations;
* **`exists_kappa_eq`**: `κ` is surjective (write `e` as the class of a short exact sequence, its middle term is lisse
  by `isLisse_of_ext`, its generic stalk gives the cocycle);
* `kappaZ : Z¹ →+ H¹`, with kernel the coboundaries;
* **`h1Equiv A K hG : H Λ G 1 ≃+ CurveCoh.H1 (fibRep G) ⊤`**, with `h1Equiv_symm_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **`κ` is surjective**: every class in `H¹(Spec A, G)` is `κ(c)` of a continuous `π₁`-cocycle. -/
theorem exists_kappa_eq {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G) (e : H Λ G 1) :
    ∃ (c : Pi1 A K → stalk Λ G (genPt A)) (hc : IsCocycle (EssSurj.fibRep A K G hG) c)
      (hcl : IsLocallyConstant c), kappa A K hG c hc hcl = e := by
  obtain ⟨s, hs⟩ := exists_extClass_eq e
  have hS := pbSES_shortExact s
  have hP : IsLisse Λ (pbSES s).X₂ :=
    isLisse_of_ext (f := (pbSES s).f) (g := (pbSES s).g) (hfg := (pbSES s).zero) hG hS
  have hep : Epi (((geomPtAt (genPt A)).stalkF Λ).map (pbSES s).g) :=
    (epi_iff_stalk Λ _).1 hS.epi_g (genPt A)
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).1 hep (oneStalk Λ (genPt A))
  have hR := isRepExt_fibRep A K hG hP (f := (pbSES s).f) (g := (pbSES s).g) (hfg := (pbSES s).zero) hS
  have hc := isCocycle_extCocycle hR w
  have hcl : IsLocallyConstant (extCocycle hR w) := by
    refine isLocallyConstant_of_rep A K _ (EssSurj.isOpen_ker_fibRep A K _ hP) _ fun τ τ' h => ?_
    apply hR.inj
    rw [i_extCocycle, i_extCocycle, h]
  refine ⟨extCocycle hR w, hc, hcl, ?_⟩
  rw [← hs]
  refine (kappa_eq A K hG hc hcl (f := (pbSES s).f) (g := (pbSES s).g) (hfg := (pbSES s).zero) hS
    (w := w) ⟨hw, fun σ => ?_⟩).symm
  rw [i_extCocycle, EssSurj.fibRep_genToPi1]

theorem kappa_congr {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    {c c' : Pi1 A K → stalk Λ G (genPt A)} (hc : IsCocycle (EssSurj.fibRep A K G hG) c) (hcl : IsLocallyConstant c)
    (hc' : IsCocycle (EssSurj.fibRep A K G hG) c') (hcl' : IsLocallyConstant c') (h : c = c') :
    kappa A K hG c hc hcl = kappa A K hG c' hc' hcl' := by
  subst h
  rfl

section Z1

end Z1

end RamanujanPetersson.EtCompact

end

end


