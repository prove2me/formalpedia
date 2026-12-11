-- Prove2me | Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001
-- name    : RPLib_FX_FourB_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-11T21:53:06.279682+00:00
-- url     : https://prove2.me/theorems/d8f2c926-9ac4-511d-bf6e-c97b9b32ea2d
-- title:
--   Fourier inversion on the affine line, library file 001
-- statement:
--   File 001 of the library for Fourier inversion (involutivity of the naive Fourier transform) on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_EtLpsi_IsoGen`: S4-EtLpsi, part 4: named isomorphisms of lisse sheaves from their generic stalks
--   * `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
--   * `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
--   * `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
--   * `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
--   * `S4.Def_RP_EtH2W_Lps`: S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`
--   * `S4.Def_RP_FourierA_P8Fib`: S4-FourierA, part 1: `L_psi(a + T·b)` on `A^1` and the stalks of `R^q pr_! L_psi(g + t·h)` off `V(h)`
--
--   **Formalization note.** One file of a library formalizing Fourier inversion for the naive Fourier transform of étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`) over an algebraically closed field $K$ algebraic over $\mathbb F_q$: for a sheaf $G$ on $\mathbb A^1_K$, $\mathrm{NFT}_q(G) = R^q \mathrm{pr}_{2!}(\mathrm{pr}_1^* G \otimes \mathcal L_\psi(xy))$ (`NFT`) and $\overline{\mathrm{NFT}}_q$ (`NFTbar`, kernel $\mathcal L_\psi(-xy)$); the result is $\overline{\mathrm{NFT}}_1(\mathrm{NFT}_1(G)) \cong G$ (`nftInvIsoGeom`, Laumon 1.2.2.1) when $G$ is lisse with free stalks and all breaks at $\infty$ greater than $1$, proved by computing the total integral over $\mathbb A^1 \times \mathbb A^1 \times \mathbb A^1$ in both orders: the orthogonality isomorphism $R^2 \mathrm{pr}_! \mathcal L_\psi(t(x - y)) \cong \Delta_* \Lambda$ (`p8IsoOne`) on one side, base change and the projection formula on the other. It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, auxiliary sheaf and naive Fourier transform libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   G. Laumon, Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil, Publ. Math. IHES 65 (1987); N. M. Katz, Travaux de Laumon, Sém. Bourbaki 691 (1988); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); SGA 4 1/2, Sommes trig.; SGA 4, Exposé XVII

import Mathlib
import Definitions.hex_3a.hex_c5.Def_RPLib_FX_AuxSheaf_016

/-!
# Fourier inversion on the affine line, library file 001

Declarations of the formalization of the involutivity of the naive Fourier transform
NFT_q(G) = R^q pr_2! (pr_1^* G tensor L_psi(x y)) on the affine line over the algebraic closure of a
finite field: NFTbar_1(NFT_1(G)) is isomorphic to G for lisse G with free stalks whose breaks at infinity
are all > 1 (nftInvIsoGeom, Laumon 1.2.2.1), with the orthogonality isomorphism R^2 pr_! L_psi(t h) =
i_* Lambda behind it (P8) and the two orders of the total integral over A^1 x A^1 x A^1,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier sheaf and auxiliary sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtLpsi_*, RPLib_FX_EtFinite_*, RPLib_FX_EtOrth_*,
RPLib_FX_Lisse2D_* and RPLib_FX_AuxSheaf_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_EtLpsi_IsoGen`: S4-EtLpsi, part 4: named isomorphisms of lisse sheaves from their generic stalks
* `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
* `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
* `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
* `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
* `S4.Def_RP_EtH2W_Lps`: S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`
* `S4.Def_RP_FourierA_P8Fib`: S4-FourierA, part 1: `L_psi(a + T·b)` on `A^1` and the stalks of `R^q pr_! L_psi(g + t·h)` off `V(h)`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLpsi_Lift =====
section

/-!
# S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover

For a field `Ω`, a point `t : Spec Ω ⟶ A^1_{F_q} = Spec (F_q[y]^{F_q})` (ring map **`ptHom t`**, with value `a` at
`y^q - y`) and a root `y ∈ Ω` of `y^q - y = a`, **`liftAt t y : Spec Ω ⟶ Spec F_q[y]`** (`y ↦ y`) lies over `t`
(**`liftAt_pr`**). The coordinate of any lift `l` is **`yOf l`** (a root, `yOf_root`). For an automorphism `τ` of
`Spec Ω` over `t` (ring map `σ`), the deck transformation of `liftAt t y` is `c` iff `σ y = y + c`
(**`actOfL_liftAt_iff`**); hence the deck transformations of lifts at `y₀`, `y₁`, `y₀ + y₁` add
(**`actOfL_liftAt_add`**).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] {Ω : Type} [Field Ω]

/-- The coordinate `y` of a point of the cover. -/
def yOf (l : Spec (CommRingCat.of Ω) ⟶ SY (asCover Fq)) : Ω :=
  (Spec.preimage l).hom (X : Fq[X])

theorem yOf_root {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} (l : Spec (CommRingCat.of Ω) ⟶ SY (asCover Fq))
    (hl : l ≫ pr (asCover Fq) = t) : yOf Fq l ^ Fintype.card Fq - yOf Fq l = ptHom Fq t (asPA Fq) := by
  have h : (Spec.preimage l).hom.comp (algebraMap (asBase Fq) (asCover Fq).B) = ptHom Fq t := by
    have h1 : Spec.map (CommRingCat.ofHom ((Spec.preimage l).hom.comp (algebraMap (asBase Fq) (asCover Fq).B))) =
        Spec.map (CommRingCat.ofHom (ptHom Fq t)) := by
      rw [spec_ptHom, ← hl, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, Spec.map_preimage]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  rw [← h, RingHom.comp_apply]
  show _ = (Spec.preimage l).hom (asP Fq)
  have e : ∀ φ : Fq[X] →+* Ω, φ (asP Fq) = φ X ^ Fintype.card Fq - φ X := fun φ => by
    rw [asP, map_sub, map_pow]
  exact (e (Spec.preimage l).hom).symm

/-- `y ↦ y^q - y` is additive. -/
theorem root_add (ι : Fq →+* Ω) (y₀ y₁ : Ω) :
    (y₀ + y₁) ^ Fintype.card Fq - (y₀ + y₁) =
      (y₀ ^ Fintype.card Fq - y₀) + (y₁ ^ Fintype.card Fq - y₁) := by
  let _ : Algebra Fq Ω := ι.toAlgebra
  rw [ArtinSchreier.add_pow_card Fq y₀ y₁]
  ring

/-- **Deck transformations of lifts add**: for points `s ≫ g₀`, `s ≫ g₁`, `s ≫ g₀₁` with the same `F_q`-structure,
the deck transformation at `y₀ + y₁` is the product of those at `y₀` and `y₁`. -/
theorem actOfL_liftAt_add {Z : Scheme.{0}} (s : GeomPt Z) (g₀ g₁ g₀₁ : Z ⟶ SX (asBase Fq))
    (hι₀ : ptι Fq (s.pt ≫ g₀) = ptι Fq (s.pt ≫ g₀₁)) (hι₁ : ptι Fq (s.pt ≫ g₁) = ptι Fq (s.pt ≫ g₀₁))
    {y₀ y₁ : s.Ω} (h₀ : y₀ ^ Fintype.card Fq - y₀ = ptHom Fq (s.pt ≫ g₀) (asPA Fq))
    (h₁ : y₁ ^ Fintype.card Fq - y₁ = ptHom Fq (s.pt ≫ g₁) (asPA Fq))
    (h₀₁ : (y₀ + y₁) ^ Fintype.card Fq - (y₀ + y₁) = ptHom Fq (s.pt ≫ g₀₁) (asPA Fq))
    (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω))
    (hτ₀ : τ ≫ (s.map g₀).pt = (s.map g₀).pt) (hτ₁ : τ ≫ (s.map g₁).pt = (s.map g₁).pt)
    (hτ₀₁ : τ ≫ (s.map g₀₁).pt = (s.map g₀₁).pt) :
    actOfL (s.map g₀₁) (liftAt Fq (s.pt ≫ g₀₁) (y₀ + y₁)) (liftAt_pr Fq h₀₁) τ hτ₀₁ =
      actOfL (s.map g₀) (liftAt Fq (s.pt ≫ g₀) y₀) (liftAt_pr Fq h₀) τ hτ₀ *
        actOfL (s.map g₁) (liftAt Fq (s.pt ≫ g₁) y₁) (liftAt_pr Fq h₁) τ hτ₁ := by
  have e₀ : autHom τ y₀ = y₀ + ptι Fq (s.pt ≫ g₀₁)
      (deckVal Fq (actOfL (s.map g₀) (liftAt Fq (s.pt ≫ g₀) y₀) (liftAt_pr Fq h₀) τ hτ₀)) := by
    rw [← hι₀]
    exact (actOfL_liftAt_iff Fq (s.map g₀) h₀ τ hτ₀ _).1 rfl
  have e₁ : autHom τ y₁ = y₁ + ptι Fq (s.pt ≫ g₀₁)
      (deckVal Fq (actOfL (s.map g₁) (liftAt Fq (s.pt ≫ g₁) y₁) (liftAt_pr Fq h₁) τ hτ₁)) := by
    rw [← hι₁]
    exact (actOfL_liftAt_iff Fq (s.map g₁) h₁ τ hτ₁ _).1 rfl
  refine (actOfL_liftAt_iff Fq (s.map g₀₁) h₀₁ τ hτ₀₁ _).2 ?_
  change autHom τ (y₀ + y₁) = y₀ + y₁ + ptι Fq (s.pt ≫ g₀₁) _
  rw [map_add, e₀, e₁, deckVal_mul, map_add]
  ring

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_IsoGen =====
section

/-!
# S4-EtLpsi, part 4: named isomorphisms of lisse sheaves from their generic stalks

`A` is a noetherian integrally closed domain, `η` the generic point of `Spec A`. For lisse `F`, `G` on `Spec A` and a
Galois-equivariant isomorphism `e : F_η̄ ≅ G_η̄` of generic stalks, **`isoOfGen hF hG e he : F ≅ G`** is the named
isomorphism (both directions from S4-EtSheaves' `FullAbs.phi`, inverse by `stalk_faithful`) with generic stalk `e`
(**`isoOfGen_stalk`**). This is the named form of `EssSurj.nonempty_iso_of_stalk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- The inverse of an equivariant isomorphism of generic stalks is equivariant. -/
theorem genEquiv_inv {F G : EtSh Λ (Spec (CommRingCat.of A))} (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v))
    (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)) :
    e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
  have h := he σ (e.inv.hom w)
  rw [iso_inv_hom_apply] at h
  rw [← h, iso_hom_inv_apply]

/-- **The named isomorphism of lisse sheaves on `Spec A` with a given equivariant generic stalk isomorphism.** -/
def isoOfGen {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) : F ≅ G where
  hom := FullAbs.phi (genPt A) e.hom.hom ⟨EssSurj.genPt_mem A, hG.isLocConst, ChartSch.hChart A G hG, he⟩
  inv := FullAbs.phi (genPt A) e.inv.hom
    ⟨EssSurj.genPt_mem A, hF.isLocConst, ChartSch.hChart A F hF, genEquiv_inv A e he⟩
  hom_inv_id := stalk_faithful hF hF.isLocConst (geomPtAt (genPt A)) (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, FullAbs.stalk_phi, FullAbs.stalk_phi]
    exact iso_hom_inv_apply Λ e v)
  inv_hom_id := stalk_faithful hG hG.isLocConst (geomPtAt (genPt A)) (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, FullAbs.stalk_phi, FullAbs.stalk_phi]
    exact iso_inv_hom_apply Λ e w)

omit [IsIntegrallyClosed A] [IsNoetherianRing A] in
/-- Equivariance in `stalkAut` form, from equivariance for all `τ` over the generic point. -/
theorem genEquiv_of_stalkAut {F G : EtSh Λ (Spec (CommRingCat.of A))}
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (τ : Spec (CommRingCat.of (geomPtAt (genPt A)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (genPt A)).Ω))
      (hτ : τ ≫ (geomPtAt (genPt A)).pt = (geomPtAt (genPt A)).pt),
      ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app F ≫ e.hom = e.hom ≫ ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app G)
    (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)) :
    e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v) := by
  rw [galRep_apply, galRep_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (he _ (galSpec_comp _ σ))) v

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_AddU =====
section

/-!
# S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`

On `A^2 = Spec F_q[T₀, T₁]` (**`X2`**, coordinates **`T2 i`**): **`addIsoU : L_ψ(T₀ + T₁) ≅ L_ψ(T₀) ⊗ L_ψ(T₁)`**,
i.e. `add^* L_ψ ≅ pr₁^* L_ψ ⊗ pr₂^* L_ψ`. It is `isoOfGen` of the generic stalk isomorphism **`addGen`**
`Λ ≅ Λ ⊗ Λ`, `a ↦ 1 ⊗ a`, read through the lifts at `y₀`, `y₁` and `y₀ + y₁` (`stalkL`, `tensStalk`); it is
equivariant because the deck transformations add (`actOfL_liftAt_add`) and `ψ` is a character.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- The coordinate ring of `A^2_{F_q}`. -/
abbrev R2 : Type := MvPolynomial (Fin 2) Fq

/-- `A^2_{F_q}`. -/
abbrev X2 : Scheme.{0} := Spec (CommRingCat.of (R2 Fq))

/-- `R2 → Γ(A^2)`. -/
def γ2 : R2 Fq →+* Γ(X2 Fq, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (R2 Fq))).inv.hom

/-- The `F_q`-structure of `A^2`. -/
def ι2 : Fq →+* Γ(X2 Fq, ⊤) := (γ2 Fq).comp MvPolynomial.C

/-- The coordinates of `A^2`. -/
def T2 (i : Fin 2) : Γ(X2 Fq, ⊤) := γ2 Fq (MvPolynomial.X i)

/-- The generic geometric point of `A^2`. -/
abbrev eta2 : GeomPt (X2 Fq) := geomPtAt (genPt (R2 Fq))

/-- The chosen roots `y₀`, `y₁` over the generic point. -/
def y2 (i : Fin 2) : (eta2 Fq).Ω :=
  yOf Fq (liftOf Fq ((eta2 Fq).map (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq i))))

theorem y2_root (i : Fin 2) :
    y2 Fq i ^ Fintype.card Fq - y2 Fq i = ptHom Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq i)) (asPA Fq) :=
  yOf_root Fq _ (liftOf_spec Fq _)

theorem y2_root_add :
    (y2 Fq 0 + y2 Fq 1) ^ Fintype.card Fq - (y2 Fq 0 + y2 Fq 1) =
      ptHom Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) (asPA Fq) := by
  rw [root_add Fq (ptι Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0))), y2_root, y2_root,
    ptHom_cls_asPA, ptHom_cls_asPA, ptHom_cls_asPA, map_add]

/-- `Λ ≅ Λ ⊗ Λ`, `a ↦ 1 ⊗ a`. -/
def epsIso : ModuleCat.of Λ Λ ≅ ModuleCat.of Λ Λ ⊗ ModuleCat.of Λ Λ :=
  (TensorProduct.lid Λ Λ).symm.toModuleIso

omit [CommRing Λ] in
@[reassoc]
theorem smul_eps {Λ : Type} [CommRing Λ] (r₀ r₁ : Λ) :
    smulHom Λ (r₀ * r₁) ≫ (epsIso Λ).hom = (epsIso Λ).hom ≫ (smulHom Λ r₀ ⊗ₘ smulHom Λ r₁) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change (TensorProduct.lid Λ Λ).symm ((r₀ * r₁) • x) =
    TensorProduct.map (r₀ • LinearMap.id) (r₁ • LinearMap.id) ((TensorProduct.lid Λ Λ).symm x)
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul, smul_smul]

omit [CommRing Λ] in
@[reassoc]
theorem smul_eps' {Λ : Type} [CommRing Λ] {r r₀ r₁ : Λ} (h : r = r₀ * r₁) :
    smulHom Λ r ≫ (epsIso Λ).hom = (epsIso Λ).hom ≫ (smulHom Λ r₀ ⊗ₘ smulHom Λ r₁) := by
  rw [h, smul_eps]

theorem inv_comm {C : Type*} [Category C] {A B : C} (e : A ≅ B) {a : A ⟶ A} {b : B ⟶ B}
    (h : a ≫ e.hom = e.hom ≫ b) : b ≫ e.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

section Gen

variable {Z : Scheme.{0}} (s : GeomPt Z)

/-- **The stalk isomorphism** `L(g₀₁)_s ≅ Λ ≅ Λ ⊗ Λ ≅ (L(g₀) ⊗ L(g₁))_s` read through the lifts at `y₀ + y₁`, `y₀`,
`y₁`. -/
def addGen (g₀ g₁ g₀₁ : Z ⟶ SX (asBase Fq)) {y₀ y₁ : s.Ω}
    (h₀ : y₀ ^ Fintype.card Fq - y₀ = ptHom Fq (s.pt ≫ g₀) (asPA Fq))
    (h₁ : y₁ ^ Fintype.card Fq - y₁ = ptHom Fq (s.pt ≫ g₁) (asPA Fq))
    (h₀₁ : (y₀ + y₁) ^ Fintype.card Fq - (y₀ + y₁) = ptHom Fq (s.pt ≫ g₀₁) (asPA Fq)) :
    (s.stalkF Λ).obj ((pull g₀₁ Λ).obj (Lu Fq Λ ψ)) ≅
      (s.stalkF Λ).obj ((pull g₀ Λ).obj (Lu Fq Λ ψ) ⊗ (pull g₁ Λ).obj (Lu Fq Λ ψ)) :=
  stalkL Fq Λ ψ g₀₁ s (liftAt Fq (s.pt ≫ g₀₁) (y₀ + y₁)) (liftAt_map Fq s g₀₁ h₀₁) ≪≫ epsIso Λ ≪≫
    (tensorIso (stalkL Fq Λ ψ g₀ s (liftAt Fq (s.pt ≫ g₀) y₀) (liftAt_map Fq s g₀ h₀))
      (stalkL Fq Λ ψ g₁ s (liftAt Fq (s.pt ≫ g₁) y₁) (liftAt_map Fq s g₁ h₁))).symm ≪≫ (tensStalk s _ _).symm

/-- **`addGen` commutes with the automorphisms of `s`** (the deck transformations add, `ψ` is a character). -/
theorem addGen_equiv (g₀ g₁ g₀₁ : Z ⟶ SX (asBase Fq))
    (hι₀ : ptι Fq (s.pt ≫ g₀) = ptι Fq (s.pt ≫ g₀₁)) (hι₁ : ptι Fq (s.pt ≫ g₁) = ptι Fq (s.pt ≫ g₀₁))
    {y₀ y₁ : s.Ω} (h₀ : y₀ ^ Fintype.card Fq - y₀ = ptHom Fq (s.pt ≫ g₀) (asPA Fq))
    (h₁ : y₁ ^ Fintype.card Fq - y₁ = ptHom Fq (s.pt ≫ g₁) (asPA Fq))
    (h₀₁ : (y₀ + y₁) ^ Fintype.card Fq - (y₀ + y₁) = ptHom Fq (s.pt ≫ g₀₁) (asPA Fq))
    (τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hτ : τ ≫ s.pt = s.pt) :
    (s.stalkAut Λ τ hτ).app ((pull g₀₁ Λ).obj (Lu Fq Λ ψ)) ≫ (addGen Fq Λ ψ s g₀ g₁ g₀₁ h₀ h₁ h₀₁).hom =
      (addGen Fq Λ ψ s g₀ g₁ g₀₁ h₀ h₁ h₀₁).hom ≫
        (s.stalkAut Λ τ hτ).app ((pull g₀ Λ).obj (Lu Fq Λ ψ) ⊗ (pull g₁ Λ).obj (Lu Fq Λ ψ)) := by
  have hadd := actOfL_liftAt_add Fq s g₀ g₁ g₀₁ hι₀ hι₁ h₀ h₁ h₀₁ τ (map_aut g₀ s hτ) (map_aut g₁ s hτ)
    (map_aut g₀₁ s hτ)
  have hT := inv_comm (tensStalk s ((pull g₀ Λ).obj (Lu Fq Λ ψ)) ((pull g₁ Λ).obj (Lu Fq Λ ψ)))
    (stalkAut_tensStalk s hτ _ _)
  have hs := stalkL_stalkAut_hom Fq Λ ψ s g₀₁ (liftAt Fq (s.pt ≫ g₀₁) (y₀ + y₁)) (liftAt_map Fq s g₀₁ h₀₁) hτ
  have h0 := inv_comm _ (stalkL_stalkAut_hom Fq Λ ψ s g₀ (liftAt Fq (s.pt ≫ g₀) y₀) (liftAt_map Fq s g₀ h₀) hτ)
  have h1 := inv_comm _ (stalkL_stalkAut_hom Fq Λ ψ s g₁ (liftAt Fq (s.pt ≫ g₁) y₁) (liftAt_map Fq s g₁ h₁) hτ)
  have hr : ψ (-deckVal Fq (actOfL (s.map g₀₁) (liftAt Fq (s.pt ≫ g₀₁) (y₀ + y₁)) (liftAt_map Fq s g₀₁ h₀₁) τ
        (map_aut g₀₁ s hτ))) =
      ψ (-deckVal Fq (actOfL (s.map g₀) (liftAt Fq (s.pt ≫ g₀) y₀) (liftAt_map Fq s g₀ h₀) τ (map_aut g₀ s hτ))) *
      ψ (-deckVal Fq (actOfL (s.map g₁) (liftAt Fq (s.pt ≫ g₁) y₁) (liftAt_map Fq s g₁ h₁) τ (map_aut g₁ s hτ))) := by
    rw [hadd, deckVal_mul, neg_add, AddChar.map_add_eq_mul]
  simp only [addGen, Iso.trans_hom, Iso.symm_hom, tensorIso_inv, Category.assoc]
  rw [← hT, tensorHom_comp_tensorHom_assoc, ← h0, ← h1, ← tensorHom_comp_tensorHom_assoc, reassoc_of% hs]
  exact whisker_eq _ (smul_eps'_assoc hr _)

end Gen

/-- `isoOfGen` with the equivariance stated through `stalkAut` (generic in `e`, so that the kernel never has to
unfold a concrete `e` when matching `genEquiv_of_stalkAut` against `isoOfGen`). -/
def isoOfGenAut (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (τ : Spec (CommRingCat.of (geomPtAt (genPt A)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (genPt A)).Ω))
      (hτ : τ ≫ (geomPtAt (genPt A)).pt = (geomPtAt (genPt A)).pt),
      ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app F ≫ e.hom = e.hom ≫ ((geomPtAt (genPt A)).stalkAut Λ τ hτ).app G) :
    F ≅ G :=
  isoOfGen A hF hG e (genEquiv_of_stalkAut A e he)

theorem hι2 (i : Fin 2) : ptι Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq i)) =
    ptι Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) := by
  rw [ptι_cls, ptι_cls]

/-- **The universal sum isomorphism** `add^* L_ψ ≅ pr₁^* L_ψ ⊗ pr₂^* L_ψ` on `A^2_{F_q}`: `isoOfGen` of `addGen`
at the generic point. -/
def addIsoU :
    Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1) ≅
      Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 0) ⊗ Lpsi Fq Λ ψ (X2 Fq) (ι2 Fq) (T2 Fq 1) :=
  isoOfGenAut Λ (R2 Fq) (F := (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) Λ).obj (Lu Fq Λ ψ))
    (G := (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0)) Λ).obj (Lu Fq Λ ψ) ⊗
      (pull (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 1)) Λ).obj (Lu Fq Λ ψ))
    (isLisse_Lpsi Fq Λ ψ _ _ _) ((isLisse_Lpsi Fq Λ ψ _ _ _).tens (isLisse_Lpsi Fq Λ ψ _ _ _))
    (addGen Fq Λ ψ (eta2 Fq) _ _ _ (y2_root Fq 0) (y2_root Fq 1) (y2_root_add Fq))
    (addGen_equiv Fq Λ ψ (eta2 Fq) _ _ _ (hι2 Fq 0) (hι2 Fq 1) (y2_root Fq 0) (y2_root Fq 1) (y2_root_add Fq))

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Sum =====
section

/-!
# S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`

For a scheme `X` with `ι : F_q → Γ(X)` and `f, g ∈ Γ(X)`, **`pairMap ι f g : X ⟶ A^2`** classifies `(f, g)`;
**`sumIso : L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)`** is the pullback of the universal `addIsoU` along it (`pullLpsiIso`,
`pullTensIsoGen`). **`lpsiCongr`** transports along equalities of `ι` and `f`. **`zeroIso : L_ψ(0) ≅ Λ_X`**:
`cls ι 0` factors through the Artin-Schreier cover (`y ↦ 0`, **`cls_zero`**), on which `L_ψ` is constant (`pullIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- The map `X ⟶ A^2_{F_q}` classifying `(f, g)`. -/
def pairMap (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) : X ⟶ X2 Fq :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom ι ![f, g]))

omit [Fintype Fq] in
theorem pairMap_appTop (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    (pairMap Fq X ι f g).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (R2 Fq))).hom ≫ CommRingCat.ofHom (MvPolynomial.eval₂Hom ι ![f, g]) := by
  rw [pairMap, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality]

omit [Fintype Fq] in
theorem pairMap_γ2 (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    (pairMap Fq X ι f g).appTop.hom.comp (γ2 Fq) = MvPolynomial.eval₂Hom ι ![f, g] := by
  rw [pairMap_appTop, γ2, ← CommRingCat.hom_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
    CommRingCat.hom_ofHom]

omit [Fintype Fq] in
theorem pairMap_T (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) (i : Fin 2) :
    (pairMap Fq X ι f g).appTop.hom (T2 Fq i) = ![f, g] i := by
  rw [T2, ← RingHom.comp_apply, pairMap_γ2, MvPolynomial.eval₂Hom_X']

omit [Fintype Fq] in
theorem pairMap_T0 (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    (pairMap Fq X ι f g).appTop.hom (T2 Fq 0) = f := by
  rw [pairMap_T]; rfl

omit [Fintype Fq] in
theorem pairMap_T1 (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    (pairMap Fq X ι f g).appTop.hom (T2 Fq 1) = g := by
  rw [pairMap_T]; rfl

omit [Fintype Fq] in
theorem pairMap_ι (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    (pairMap Fq X ι f g).appTop.hom.comp (ι2 Fq) = ι := by
  rw [ι2, ← RingHom.comp_assoc, pairMap_γ2, MvPolynomial.eval₂Hom_comp_C]

/-- **`L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)`.** -/
def sumIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    Lpsi Fq Λ ψ X ι (f + g) ≅ Lpsi Fq Λ ψ X ι f ⊗ Lpsi Fq Λ ψ X ι g :=
  lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g).symm
      (by rw [map_add, pairMap_T0, pairMap_T1]) ≪≫
    (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)).symm ≪≫
    (pull (pairMap Fq X ι f g) Λ).mapIso (addIsoU Fq Λ ψ) ≪≫
    pullTensIsoGen Λ (pairMap Fq X ι f g) _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 0) ≪≫
        lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g) (pairMap_T0 Fq X ι f g))
      (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 1) ≪≫
        lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g) (pairMap_T1 Fq X ι f g))

/-- The ring map `F_q[Y] → Γ(X)`, `Y ↦ 0`. -/
def zeroHom (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) : (asCover Fq).B →+* Γ(X, ⊤) :=
  eval₂RingHom ι 0

/-- The point `y = 0` of the Artin-Schreier cover over `X` (when `f = 0`). -/
def zeroLift (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) : X ⟶ SY (asCover Fq) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (zeroHom Fq X ι))

theorem zeroHom_comp (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) :
    (zeroHom Fq X ι).comp (algebraMap (asBase Fq) (asCover Fq).B) = clsHom Fq ι 0 := by
  refine clsHom_ext Fq (fun a => ?_) ?_
  · show eval₂ ι 0 (C a) = clsHom Fq ι 0 (algebraMap Fq (asBase Fq) a)
    rw [eval₂_C, clsHom_algebraMap]
  · show eval₂ ι 0 (asP Fq) = clsHom Fq ι 0 (asPA Fq)
    rw [clsHom_asPA, asP, eval₂_sub, eval₂_pow, eval₂_X, zero_pow Fintype.card_ne_zero, sub_zero]

theorem cls_zero (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) : cls Fq X ι 0 = zeroLift Fq X ι ≫ pr (asCover Fq) := by
  rw [cls, zeroLift, Category.assoc, pr, ← Spec.map_comp, ← CommRingCat.ofHom_comp, zeroHom_comp]

/-- **`L_ψ(0) ≅ Λ_X`.** -/
def zeroIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) : Lpsi Fq Λ ψ X ι 0 ≅ unitSh Λ X :=
  (pullCongr Λ (cls_zero Fq X ι)).app (Lu Fq Λ ψ) ≪≫
    (pullCompIso Λ (zeroLift Fq X ι) (pr (asCover Fq))).app (Lu Fq Λ ψ) ≪≫
    (pull (zeroLift Fq X ι) Λ).mapIso (pullIso Λ (asRep Fq Λ ψ)) ≪≫
    (pullConstIso Λ (zeroLift Fq X ι)).app (ModuleCat.of Λ Λ)

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtH2W_ASR =====
section

/-!
# S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia

For `y ∈ Ω` with `y^q - y = g ∈ K` and `v_P(g) = -N` (`1 ≤ N`, `gcd(N, q) = 1`):

* `asFld`: `K⟮y⟯` is a finite Galois subextension of `Ω` (every `σ` moves `y` by a constant of `F_q`);
* `as_card_inertia`: above `P` it is totally ramified of degree `q` (`K`-model copy of `Swan.as_inertia_val`);
* **`exists_pw0_shift`** / **`exists_pw_shift`**: for every `c ∈ F_q` some `σ` in the absolute wild inertia
  (`AbsWild.Pw0` / `AbsWild.Pw`) maps `y` to `y + c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section Shift

end Shift

section Gen

end Gen

section Count

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

variable [IsGalois K Ω]

include hk in
/-- **AS shifts lie in the absolute wild inertia**: for every `c ∈ F_q`, some `σ ∈ Pw0` maps `y` to `y + c`. -/
theorem exists_pw0_shift {p : ℕ} [Fact p.Prime] [CharP K p] {y : Ω} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) (P : HeightOneSpectrum A)
    (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (c : Fq) :
    ∃ σ ∈ AbsWild.Pw0 K k h0 hk, σ y = y + algebraMap K Ω (ιq c) := by
  set L := asFld Fq ιq hy with hL
  set yL : L := ⟨y, mem_asFld Fq ιq hy⟩ with hyL_def
  have hyL : yL ^ Fintype.card Fq - yL = algebraMap K L g := by
    apply (algebraMap L Ω).injective
    rw [map_sub, map_pow, ← IsScalarTower.algebraMap_apply K L Ω]
    exact hy
  have hgen : ∀ σ : L ≃ₐ[K] L, σ yL = yL → σ = 1 := fun σ hσ => asFld_gen Fq ιq hy σ hσ
  have hPu : (AbsWild.QLh h0 L).under A = P := by
    refine HeightOneSpectrum.ext ?_
    rw [HeightOneSpectrum.under_asIdeal, hP]
    exact AbsWild.QL_under Q L
  obtain ⟨he, hG⟩ := as_card_inertia k h0 hk Fq ιq L hyL (hPu ▸ hg) hN hcop hgen
  have htop : (AbsWild.QL Q L).inertia (L ≃ₐ[K] L) = ⊤ := Subgroup.eq_top_of_card_eq _ (he.trans hG.symm)
  choose d hd using as_exists_shift Fq ιq hyL
  have hinj := as_shift_injective Fq ιq hgen d hd
  obtain ⟨τ, hτ⟩ := (hinj.bijective_of_nat_card_le (by rw [hG, Nat.card_eq_fintype_card])).2 c
  have hτy : τ yL = yL + algebraMap K L (ιq c) := hτ ▸ hd τ
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hpow : ∀ n : ℕ, (τ ^ n) yL = yL + (n : L) * algebraMap K L (ιq c) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hτy, map_add, ih, AlgEquiv.commutes]
      push_cast; ring
  have hτp : τ ^ (p ^ 1) = 1 := by
    apply hgen
    rw [pow_one, hpow p, CharP.cast_eq_zero, zero_mul, add_zero]
  have hτW : τ ∈ AbsWild.W k h0 hk L :=
    AbsWild.mem_W_of_pow k h0 hk L (htop ▸ Subgroup.mem_top τ) hτp
  obtain ⟨σ, hσ, hστ⟩ := AbsWild.exists_pw0_rst k h0 hk (p := p) L hτW
  refine ⟨σ, hσ, ?_⟩
  have h1 := AbsWild.rst_coe L σ yL
  rw [hστ, hτy] at h1
  rw [← h1]
  rfl

end Count

section Cnj

open EtCompact.GenFrac

variable (A : Type) [CommRing A] [IsDomain A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k]
  [Algebra k A] {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* κ0 A)

include hk in
/-- **AS shifts in `Pw ⊆ Gal(genPt A)`**: for every `c ∈ F_q` some `σ ∈ Pw` has `conjK σ y = y + c`. -/
theorem exists_pw_shift {p : ℕ} [Fact p.Prime] [CharP (κ0 A) p] {y : (EtCompact.GenPt.genS A).Ω} {g : κ0 A}
    {N : ℕ} (hy : y ^ Fintype.card Fq - y = algebraMap (κ0 A) (EtCompact.GenPt.genS A).Ω g)
    (P : HeightOneSpectrum A) (hP : P.asIdeal = Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))
    (hg : Swan.adicAdd P g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (c : Fq) :
    ∃ σ ∈ AbsWild.Pw A k h0 hk, AbsWild.conjK A σ y = y + algebraMap (κ0 A) (EtCompact.GenPt.genS A).Ω (ιq c) := by
  obtain ⟨σ0, hσ0, h⟩ := exists_pw0_shift k h0 hk Fq ιq (p := p) hy P hP hg hN hcop c
  refine ⟨(AbsWild.conjK A).symm σ0, ?_, ?_⟩
  · rw [AbsWild.mem_Pw, MulEquiv.apply_symm_apply]
    exact hσ0
  · rw [MulEquiv.apply_symm_apply]
    exact h

end Cnj

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ASV =====
section

/-!
# S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart

`A = k[X]` is both the `A¹` ring (`T`) and the `∞`-chart ring (`X = 1/T`); `Φ∞ = phiP1 (chartA1 k) ∞`.

* `yInf f := Φ∞⁻¹ (yGen f)`; **`conj_yInf`**: `conj π` moves it by `-asVal (θ∞ π) f ∈ F_q`;
* `gInf f := rev f / X^N` and **`yInf_root`**: `y^q - y = g∞` (`g∞` is `f(1/X)`);
* `PInf k` (`t∞` as a height-one prime, `= (X)`) and **`adicAdd_gInf`**: `v_∞(g∞) = -deg f`;
* **`exists_pwT_asVal`**: for every `c ∈ F_q` some `π` in the absolute wild inertia `PwT Q` has
  `asVal (θ∞ π) f = c` (`p ∤ deg f`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Chart

end Chart

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- **AS shifts in the absolute wild inertia at `∞`**: for `p ∤ deg f` and every `c ∈ F_q`, some
`π ∈ PwT Q` has `asVal (θ∞ π) f = c`. -/
theorem exists_pwT_asVal (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime) (hQt : OverInf k Q) (c : Fq) :
    ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
      asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) (thInf k π)) = c := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  have := AbsWild.charP_κ0 k[X] k (ringChar Fq)
  have := hQ
  have hf : f ≠ 0 := fun h => by simp [h] at hN
  obtain ⟨π, hπ, h⟩ := exists_pw_shift k[X] k (AbsWild.h0_of_over (isClosed_tInf k) hQt)
    (AbsWild.hk_of_over k (isClosed_tInf k) hQt) Fq (ιInf Fq k) (p := ringChar Fq) (yInf_root Fq k f)
    (PInf k) hQt.symm (adicAdd_gInf k f hf) hN (coprime_card Fq _ hpN) (-c)
  refine ⟨π, hπ, (ιInf Fq k).injective ((algebraMap (κ0 k[X]) (GenPt.genS k[X]).Ω).injective ?_)⟩
  have h4 : AbsWild.conjK k[X] π (yInf Fq k f) = GenPt.conj k[X] π (yInf Fq k f) := rfl
  rw [h4, conj_yInf, map_neg, map_neg] at h
  linear_combination -h

end AS

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Lps =====
section

/-!
# S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`

* `galRep_of_aut`: element form of a stalk-automorphism equivariance `a ≫ e = e ≫ (r •)` (generic);
* `NoFix G x S`: no nonzero vector of `G_x̄` is fixed by all of `S ⊆ Gal(x)`;
* `noFix_Lpsi_gen`: `NoFix L_ψ(f) η̄ S` if `lpsiChar f (genToPi1 σ) - 1` is a unit for some `σ ∈ S`;
* **`wInf_Lpsi`**: `WInf k (L_ψ(f))` for `1 ≤ deg f`, `p ∤ deg f` and `ψ(a) - 1` a unit for some `a`;
* **`hc2_eq_zero_Lpsi`**: `H²_c(A¹_k, L_ψ(f)) = 0` under the same hypotheses.

Kernel note: the steps are arranged so that `etaA A` vs `geomPtAt (genPt A)`, `Lpsi` vs `pull ..`, and `A1 k` vs
`Spec k[X]` are only compared at regular heads (`NoFix`, `Lpsi`) or once (`bridgeStalk`'s type); comparing them under
`Functor.obj` / `NatTrans.app` makes the kernel time out.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi

/-- A vector `v` of a rank-one module `M ≅ Λ` with `e v = r · e v` and `r - 1` a unit is `0`. -/
theorem eq_zero_of_smul_eq {Λ : Type} [CommRing Λ] {M : ModuleCat.{0} Λ} (e : M ≅ ModuleCat.of Λ Λ) (v : M)
    {r : Λ} (hr : IsUnit (r - 1)) (h : e.hom.hom v = r * e.hom.hom v) : v = 0 := by
  have h3 : (r - 1) * e.hom.hom v = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact e.toLinearEquiv.map_eq_zero_iff.1 (hr.mul_right_eq_zero.1 h3)

/-- Element form of `σ`-equivariance of a stalk isomorphism `e : F_x̄ ≅ Λ` (generic in `F`, `x`, `e`). -/
theorem galRep_of_aut {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (F : EtSh Λ X) (x : X)
    (e : ((geomPtAt x).stalkF Λ).obj F ≅ ModuleCat.of Λ Λ) (σ : Gal x) (r : Λ)
    (h : ((geomPtAt x).stalkAut Λ (galSpec x σ) (galSpec_comp x σ)).app F ≫ e.hom = e.hom ≫ smulHom Λ r)
    (v : stalk Λ F x) : e.hom.hom (galRep Λ F x σ v) = r * e.hom.hom v := by
  rw [galRep_apply]
  exact apply_of_aut e h v

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)

section Gen

variable (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

/-- `NoFix L_ψ(f) η̄ S` as soon as `lpsiChar f (genToPi1 σ) - 1` is a unit for some `σ ∈ S`. -/
theorem noFix_Lpsi_gen (f : A) (S : Set (Gal (GenBr.genPt A)))
    (hS : ∃ σ ∈ S, IsUnit (lpsiChar Fq A K ψ f (GenBr.genToPi1 A K σ) - 1)) :
    NoFix (Lpsi Fq Λ ψ (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) (GenBr.genPt A) S := by
  rw [lpsi_eq_pull_gen]
  intro v hv
  obtain ⟨σ, hσ, hu⟩ := hS
  have h2 := galRep_of_aut ((pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ))
    (GenBr.genPt A) (bridgeStalk Fq A K Λ ψ f) σ _ (bridgeStalk_aut Fq A K Λ ψ f σ) v
  rw [hv σ hσ] at h2
  exact eq_zero_of_smul_eq (M := ((geomPtAt (GenBr.genPt A)).stalkF Λ).obj
    ((pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ)))
    (bridgeStalk Fq A K Λ ψ f) v hu h2

end Gen

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]
  (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ in
/-- **(f1) `L_ψ(f)` is totally wild at `∞`**: `WInf` for `1 ≤ deg f`, `p ∤ deg f`, `ψ(a) - 1` a unit. -/
theorem wInf_Lpsi (f : k[X]) (hN : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (hψ : ∃ a, IsUnit (ψ a - 1)) : WInf k (Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) := by
  have : CharP k (ringChar Fq) := charP_of_injective_algebraMap (algebraMap Fq k).injective _
  have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq _⟩
  refine wInf_of_wGen k (p := ringChar Fq) hl hΛ _ fun Q hQ hQt v hv => ?_
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨π, hπ, hπa⟩ := exists_pwT_asVal Fq k f hN hpN Q hQ hQt a
  have hNF : NoFix (Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) (GenBr.genPt k[X])
      {σ | ∃ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt, thInf k π = σ} :=
    noFix_Lpsi_gen Fq ψ k[X] (FractionRing k[X]) f _
      ⟨thInf k π, ⟨π, hπ, rfl⟩, by rw [lpsiChar_apply, hπa]; exact ha⟩
  exact hNF v fun σ ⟨π', hπ', hσ⟩ => hσ ▸ hv π' hπ'

include hl hΛ in
/-- **`H²_c(A¹_k, L_ψ(f)) = 0`** for `1 ≤ deg f`, `p ∤ deg f`, `ψ(a) - 1` a unit for some `a`. -/
theorem hc2_eq_zero_Lpsi [Algebra.IsAlgebraic Fq k] (f : k[X]) (hN : 1 ≤ f.natDegree)
    (hpN : ¬ ringChar Fq ∣ f.natDegree) (hψ : ∃ a, IsUnit (ψ a - 1))
    (e : (A1.cpt k).Hc Λ Set.univ (Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f)) 2) : e = 0 :=
  hc2_eq_zero_of_wInf k Fq l hl m hΛ _ (isLisse_Lpsi Fq Λ ψ _ _ _) (wInf_Lpsi Fq ψ k l hl m hΛ f hN hpN hψ) e

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_FourierA_P8Fib =====
section

/-!
# S4-FourierA, part 1: `L_psi(a + T·b)` on `A^1` and the stalks of `R^q pr_! L_psi(g + t·h)` off `V(h)`

* **`subsingleton_hc_lpsi_lin`** (P8 absolute, `n = 1`): `H^q_c(A^1_K, L_psi(a + T·b)) = 0` for `b ≠ 0` and every
  `q` (`q ≤ 1`: S4-EtOrth `lpsiLin`; `q = 2`: S4-EtH2-W `hc2_eq_zero_Lpsi`; `q ≥ 3`: dimension);
* `isZero_stalk_rshriek_A1_of_fib`: the stalk version of S4-EtOrth `isZero_rshriek_A1_of_fib`;
* `fibSec_liftP_ne_zero`: at a `K`-rational geometric point over `S.basicOpen h`, the fibre value of `h` is nonzero;
* **`isZero_stalk_lpsiLin_off`**: `(R^q pr_! L_psi(g + t·h))_x = 0` for every `q` and every closed `x` with
  `h(x) ≠ 0` (`x ∈ S.basicOpen h`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C2

theorem natDegree_lin {K : Type} [Field K] (a b : K) (hb : b ≠ 0) : (C a + X * C b).natDegree = 1 := by
  rw [show C a + X * C b = C b * X + C a by ring]
  exact natDegree_linear hb

section Abs

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include hl hΛ in
/-- **P8 absolute, `n = 1`**: `H^q_c(A^1_K, L_psi(a + T·b)) = 0` for `b ≠ 0` and every `q`. -/
theorem subsingleton_hc_lpsi_lin (hψ : ∃ a, IsUnit (ψ a - 1)) (a b : K) (hb : b ≠ 0) (q : ℕ) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (C a + X * C b))) q) := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := (nsmul_one (l ^ m)).symm.trans (hΛ 1)
  rcases Nat.lt_or_ge q 2 with hq | hq
  · exact lpsiLin Fq K Λ ψ l hl m hΛ a b hb q (by omega)
  rcases Nat.eq_or_lt_of_le hq with rfl | hq
  · have hN := natDegree_lin a b hb
    have hp : ¬ ringChar Fq ∣ (C a + X * C b).natDegree := by
      rw [hN, Nat.dvd_one]
      exact CharP.ringChar_ne_one
    exact ⟨fun e e' => (EtH2W.hc2_eq_zero_Lpsi Fq ψ K l hl m hΛ' _ hN.ge hp hψ e).trans
      (EtH2W.hc2_eq_zero_Lpsi Fq ψ K l hl m hΛ' _ hN.ge hp hψ e').symm⟩
  · obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
    exact ⟨fun e e' => (CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n e).trans
      (CurveHn.A1.hc_add_three_eq_zero_all K l hl m hΛ' Set.univ _ n e').symm⟩

end Abs

/-- A global section that is invertible at the centre of a geometric point stays nonzero at the point. -/
theorem pt_appTop_ne_zero {S : Scheme.{0}} (s : GeomPt S) (h : Γ(S, ⊤)) (hs : s.center ∈ S.basicOpen h) :
    s.pt.appTop.hom h ≠ 0 := by
  intro h0
  have hmem : (default : Spec (CommRingCat.of s.Ω)) ∈ s.pt ⁻¹ᵁ S.basicOpen h := hs
  rw [Scheme.preimage_basicOpen_top, h0, Scheme.mem_basicOpen_top, map_zero] at hmem
  exact not_isUnit_zero hmem

section Stalk

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- Stalk form of `isZero_rshriek_A1_of_fib`. -/
theorem isZero_stalk_rshriek_A1_of_fib (s : GeomPt S) [IsIso (s.pt ≫ gS)]
    (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ)
    (h : Subsingleton ((A1.cpt K).Hc Λ Set.univ ((pull (fibSec K gS s) Λ).obj F) q)) :
    IsZero ((s.stalkF Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj F)) := by
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS s F q
  have h1 := subsingleton_fib_of_sec K Λ gS s F q h
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective (Subsingleton.elim _ _)⟩

omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
/-- At a `K`-rational geometric point over `S.basicOpen h`, the fibre value of `h` is nonzero. -/
theorem fibSec_liftP_ne_zero (s : GeomPt S) [IsIso (s.pt ≫ gS)] (h : Γ(S, ⊤))
    (hs : s.center ∈ S.basicOpen h) (b : K)
    (hb : (fibSec K gS s).appTop.hom (liftP K gS h) = γA K[X] (C b)) : b ≠ 0 := by
  rintro rfl
  set r := s.pt.appTop.hom h
  have hr : r ≠ 0 := pt_appTop_ne_zero s h hs
  let e := Scheme.ΓSpecIso (CommRingCat.of s.Ω)
  have hu : IsUnit r := by
    have h1 : e.hom.hom r ≠ 0 := fun h2 => hr (by
      rw [← e.hom_inv_id_apply r, h2, map_zero])
    have h2 : IsUnit (e.inv.hom (e.hom.hom r)) := (IsUnit.mk0 _ h1).map e.inv.hom
    rwa [e.hom_inv_id_apply] at h2
  have hv : (fibSec K gS s).appTop.hom (liftP K gS h) =
      ((fibA1Iso K gS s).eX.inv ≫ cptfs (A1.cptOver K gS) s).appTop.hom r := by
    rw [liftP, ← appTop_comp_apply, fibSec_snd, appTop_comp_apply]
  rw [hb, map_zero, map_zero] at hv
  have hu' := hu.map ((fibA1Iso K gS s).eX.inv ≫ cptfs (A1.cptOver K gS) s).appTop.hom
  rw [← hv, isUnit_zero_iff] at hu'
  have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of K[X])).hom.hom hu'
  rw [map_zero, map_one] at h3
  exact zero_ne_one h3

variable (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (ψ : AddChar Fq Λ)

include p l hl m hΛ in
/-- **Off `V(h)`**: `(R^q pr_! L_psi(g + t·h))_x = 0` for every `q` at a closed `x ∈ S.basicOpen h`. -/
theorem isZero_stalk_lpsiLin_off (hψ : ∃ a, IsUnit (ψ a - 1)) (g h : Γ(S, ⊤)) (x : S)
    (hx : IsClosed ({x} : Set S)) (hxh : x ∈ S.basicOpen h) (q : ℕ) :
    IsZero (((geomPtAt x).stalkF Λ).obj
      (((A1.cptOver K gS).Rshriek Λ q).obj (Lpsi Fq Λ ψ _ (ιP Fq K gS) (linP K gS g h)))) := by
  have := isIso_geomPtAt gS x hx
  refine isZero_stalk_rshriek_A1_of_fib K Λ p l hl m hΛ gS (geomPtAt x) _ q ?_
  obtain ⟨a, ha⟩ := exists_fibSec_liftP K gS (geomPtAt x) g
  obtain ⟨b, hb⟩ := exists_fibSec_liftP K gS (geomPtAt x) h
  have hb0 : b ≠ 0 := fibSec_liftP_ne_zero K gS (geomPtAt x) h (by rwa [center_geomPtAt]) b hb
  have := subsingleton_hc_lpsi_lin Fq K Λ ψ l hl m hΛ hψ a b hb0 q
  exact (hcIso Λ (A1.cpt K) (fibLpsiIso Fq K gS (geomPtAt x) Λ ψ g h a b ha hb) q).injective.subsingleton

end Stalk

end RamanujanPetersson.FourierA

end

end


