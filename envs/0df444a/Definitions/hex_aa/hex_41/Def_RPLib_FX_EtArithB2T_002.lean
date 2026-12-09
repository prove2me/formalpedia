-- Prove2me | Definitions.hex_aa.hex_41.Def_RPLib_FX_EtArithB2T_002
-- name    : RPLib_FX_EtArithB2T_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:37:59.909887+00:00
-- url     : https://prove2.me/theorems/aa41cf94-2b42-5c76-ab47-9ae6c152f758
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 002
-- statement:
--   File 002 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
--   * `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--   * `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_LuAut`: S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`
--   * `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
--   * `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
--   * `S4.Def_RP_EtLpsi_IsoGen`: S4-EtLpsi, part 4: named isomorphisms of lisse sheaves from their generic stalks
--   * `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
--   * `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
--   * `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
--   * `S4.Def_RP_EtArith_B2T_LpsiS`: S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map
--   * `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_44.hex_e7.Def_RPLib_FX_EtLpsi_002
import Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 002

Declarations of the formalization of the Weil (Frobenius) structure LpsiW on the Artin-Schreier sheaf
L_psi(f) = (cls f)^* L_psi of a function f fixed by an automorphism sigma (fixW: pull-back of a sheaf along
a sigma-invariant map), the Weil compatibility of its canonical isomorphisms (pull-back, L_psi(f + g) =
L_psi(f) (x) L_psi(g), L_psi(0) = Lambda, the duality L_psi(f)^v = L_psi(-f) with its evaluation map) and
the Frobenius action on its stalks at points over F_(q^r) (frobPt_LpsiW, trace_frobPtL_LpsiW: trace psi(a)
with a the trace of f(s)), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtLpsi_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLpsi_Def`: S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)
* `S4.Def_RP_EtLpsi_Lift`: S4-EtLpsi, part 5: explicit lifts to the Artin-Schreier cover
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
* `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_LuAut`: S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`
* `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
* `S4.Def_RP_EtLpsi_TensAut`: S4-EtLpsi, part 3: stalks of a tensor product are equivariant
* `S4.Def_RP_EtLpsi_IsoGen`: S4-EtLpsi, part 4: named isomorphisms of lisse sheaves from their generic stalks
* `S4.Def_RP_EtLpsi_AddU`: S4-EtLpsi, part 7: the universal sum isomorphism on `A^2_{F_q}`
* `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
* `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
* `S4.Def_RP_EtArith_B2T_LpsiS`: S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map
* `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLpsi_Def =====
section

/-!
# S4-EtLpsi, part 1: the etale Artin-Schreier sheaves `L_ψ(f)` (definition, pullback)

The universal sheaf lives over `F_q`: `Lu = F_V` (S4-EtSheaves' FV construction) for the Artin-Schreier cover
`K0.asCover Fq` (`y ↦ y^q - y`, deck group `F_q` acting by translations) and the character `c ↦ ψ(-c)`
(**`asRep`**; the sign makes the generic monodromy equal to `ArtinSchreier.lpsi`). For a scheme `X`, a ring map
`ι : F_q → Γ(X)` and `f ∈ Γ(X)`, **`cls ι f : X ⟶ Spec(F_q[y]^{F_q})`** classifies `y^q - y ↦ f`, and
**`Lpsi X ι f := (cls ι f)^* Lu`** (so `f` may have coefficients in any `F_q`-algebra, e.g. `K` algebraically
closed). `isLisse_Lpsi`; **`pullLpsiIso`**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`; **`stalkIso`**: every stalk is `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- The ring map `F_q[y]^{F_q} → R` sending `y^q - y` to `f`. -/
def clsHom {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) : asBase Fq →+* R :=
  (Polynomial.eval₂RingHom ι f).comp (asBaseEquiv Fq).symm.toAlgHom.toRingHom

theorem clsHom_asPA {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) : clsHom Fq ι f (asPA Fq) = f := by
  simp [clsHom, ← asBaseEquiv_X' Fq]

theorem clsHom_algebraMap {R : Type} [CommRing R] (ι : Fq →+* R) (f : R) (a : Fq) :
    clsHom Fq ι f (algebraMap Fq (asBase Fq) a) = ι a := by
  simp [clsHom]

theorem comp_clsHom {R S : Type} [CommRing R] [CommRing S] (ι : Fq →+* R) (f : R) (g : R →+* S) :
    g.comp (clsHom Fq ι f) = clsHom Fq (g.comp ι) (g f) := by
  refine clsHom_ext Fq (fun a => ?_) ?_
  · simp [clsHom_algebraMap]
  · simp [clsHom_asPA]

/-- **The classifying map** `X ⟶ A^1_{F_q}` of `f ∈ Γ(X)` (`y^q - y ↦ f`). -/
def cls (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : X ⟶ SX (asBase Fq) :=
  X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (clsHom Fq ι f))

theorem cls_comp {X Y : Scheme.{0}} (φ : Y ⟶ X) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    φ ≫ cls Fq X ι f = cls Fq Y (φ.appTop.hom.comp ι) (φ.appTop.hom f) := by
  rw [cls, cls, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  congr 2
  ext x
  exact congrArg (fun g : asBase Fq →+* Γ(Y, ⊤) => g x) (comp_clsHom Fq ι f φ.appTop.hom)

/-- **The Artin-Schreier sheaf `L_ψ(f) = (cls f)^* L_ψ`** on `X`. -/
def Lpsi (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : EtSh Λ X :=
  (pull (cls Fq X ι f) Λ).obj (Lu Fq Λ ψ)

/-- **Pullback**: `φ^* L_ψ(f) ≅ L_ψ(f ∘ φ)`. -/
def pullLpsiIso {X Y : Scheme.{0}} (φ : Y ⟶ X) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    (pull φ Λ).obj (Lpsi Fq Λ ψ X ι f) ≅ Lpsi Fq Λ ψ Y (φ.appTop.hom.comp ι) (φ.appTop.hom f) :=
  ((pullCompIso Λ φ (cls Fq X ι f)).app (Lu Fq Λ ψ)).symm ≪≫
    (pullCongr Λ (cls_comp Fq φ ι f)).app (Lu Fq Λ ψ)

/-- A chosen lift of a geometric point of `A^1_{F_q}` to the Artin-Schreier cover. -/
def liftOf (s : GeomPt (SX (asBase Fq))) : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq) :=
  (exists_lift (C := asCover Fq) s).choose

theorem liftOf_spec (s : GeomPt (SX (asBase Fq))) : liftOf Fq s ≫ pr (asCover Fq) = s.pt :=
  (exists_lift (C := asCover Fq) s).choose_spec

/-- **Stalks are free of rank one**: `L_ψ(f)_s ≅ Λ` at every geometric point `s`. -/
def stalkIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) (s : GeomPt X) :
    (s.stalkF Λ).obj (Lpsi Fq Λ ψ X ι f) ≅ ModuleCat.of Λ Λ :=
  (pullStalkIso (cls Fq X ι f) Λ s).app (Lu Fq Λ ψ) ≪≫
    stalkFVAt Λ (asRep Fq Λ ψ) (s.map (cls Fq X ι f)) (liftOf Fq _) (liftOf_spec Fq _)

theorem free_stalk (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) (s : GeomPt X) :
    Module.Free Λ ((s.stalkF Λ).obj (Lpsi Fq Λ ψ X ι f)) :=
  Module.Free.of_equiv (stalkIso Fq Λ ψ X ι f s).toLinearEquiv.symm

end RamanujanPetersson.EtLpsi

end

end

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

/-- The ring map `Γ(Z) → Ω` of a point `Spec Ω ⟶ Z`. -/
def topHom {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) : Γ(Z, ⊤) →+* Ω :=
  (g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom

theorem spec_topHom {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) :
    Spec.map (CommRingCat.ofHom (topHom g)) = g ≫ Z.toSpecΓ := by
  rw [Scheme.toSpecΓ_naturality, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, topHom, CommRingCat.ofHom_hom]

theorem ptHom_eq {t : Spec (CommRingCat.of Ω) ⟶ SX (asBase Fq)} {φ : asBase Fq →+* Ω}
    (h : Spec.map (CommRingCat.ofHom φ) = t) : ptHom Fq t = φ := by
  subst h
  rw [ptHom, Spec.preimage_map]
  rfl

/-- **The ring map of `g ≫ cls ι f`** is `clsHom ι f` followed by `g`. -/
theorem ptHom_cls {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptHom Fq (g ≫ cls Fq Z ι f) = (topHom g).comp (clsHom Fq ι f) := by
  refine ptHom_eq Fq ?_
  rw [CommRingCat.ofHom_comp, Spec.map_comp, spec_topHom, cls, Category.assoc]

theorem ptHom_cls_asPA {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptHom Fq (g ≫ cls Fq Z ι f) (asPA Fq) = topHom g f := by
  rw [ptHom_cls, RingHom.comp_apply, clsHom_asPA]

theorem ptι_cls {Z : Scheme.{0}} (g : Spec (CommRingCat.of Ω) ⟶ Z) (ι : Fq →+* Γ(Z, ⊤)) (f : Γ(Z, ⊤)) :
    ptι Fq (g ≫ cls Fq Z ι f) = (topHom g).comp ι := by
  refine RingHom.ext fun a => ?_
  rw [ptι, ptHom_cls, RingHom.comp_apply, RingHom.comp_apply, clsHom_algebraMap, RingHom.comp_apply]

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtArith_B2T_Unit =====
section

/-!
# S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf

* `constUnit_res`: the constant sections `constUnit` restrict to constant sections;
* `pullConst_constUnit`: `pullConst g M` sends the pulled-back constant section `m` to the constant section `m`;
* **`pullConst_unit`**: `(pullConst g Λ).hom = (pullUnit g).inv` (so `pullUnit_comp_inv` gives its coherence);
* **`fixWUnit`**: `pullConst c Λ` is a Weil map `fixW c Λ_B ⟶ unitW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ]

/-- A sheaf map commutes with restriction (elementwise). -/
theorem sec_natural {X : Scheme.{u}} {F G : EtSh Λ X} (φ : F ⟶ G) {W Z : X.Etale} (b : Z ⟶ W)
    (y : F.obj.obj (op W)) :
    (φ.hom.app (op Z)).hom ((F.obj.map b.op).hom y) = (G.obj.map b.op).hom ((φ.hom.app (op W)).hom y) :=
  congrArg (fun q => q.hom y) (φ.hom.naturality b.op)

/-- `pullConst` on the pulled-back constant section over the terminal object. -/
theorem pullConst_constUnit_top {X Y : Scheme.{u}} (g : X ⟶ Y) (M : ModuleCat.{u} Λ) (m : M) :
    ((pullConst Λ g M).hom.hom.app (op ((etPull g).obj (⊤_ Y.Etale)))).hom
      (pbSec g ((constUnit M (⊤_ Y.Etale)).hom m)) = (constUnit M ((etPull g).obj (⊤_ Y.Etale))).hom m := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ)
      (terminalIsTerminal (C := Y.Etale))).comp (pullAdj g Λ))
    ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ)
      ((terminalIsTerminal (C := Y.Etale)).isTerminalObj (etPull g))).ofNatIsoRight (Iso.refl _)) M
  rw [Adjunction.comp_unit_app, Category.assoc] at h1
  have h2 := congrArg (fun q => q.hom m) h1
  first
    | exact h2
    | (refine Eq.trans ?_ (h2.trans ?_) <;> rfl)

/-- `pullUnit` along equal maps. -/
theorem pullUnit_congr_inv {X Y : Scheme.{u}} {f f' : X ⟶ Y} (h : f = f') :
    (pullCongr Λ h).hom.app (unitSh Λ Y) ≫ (pullUnit Λ f').inv = (pullUnit Λ f).inv := by
  subst h
  simp [pullCongr]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Hom =====
section

/-!
# S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`

For `σ : Y ≅ Y` and `c : Y ⟶ B` with `σ ≫ c = c`:
* **`fixWMap`**: a sheaf map `u : Q ⟶ Q'` gives the Weil map `c^* u : fixW c Q ⟶ fixW c Q'`;
* **`fixWCongr`**: for `c = c'`, `pullCongr` is a Weil map `fixW c Q ⟶ fixW c' Q`;
* **`fixWTens`**: `pullTensMap` is a Weil map `fixW c (Q ⊗ Q') ⟶ fixW c Q ⊗ fixW c Q'` (`tensW`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

/-- Naturality of `α : F ⋙ G ⟶ H` with `(F ⋙ G).map` unfolded, for ABSTRACT functors (the kernel check of
`Functor.comp_map` is slow for concrete `pull` functors; instantiate this instead). -/
theorem nat_comp_gen {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D) (G : D ⥤ E)
    (H : C ⥤ E) (α : F ⋙ G ⟶ H) {X X' : C} (u : X ⟶ X') :
    G.map (F.map u) ≫ α.app X' = α.app X ≫ H.map u :=
  α.naturality u

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_LuAut =====
section

/-!
# S4-EtArith-B2T, part 3a (row A1T, T3 core): the Galois action on a stalk of `L_ψ` over `A^1`

* **`stalkAut_FV_scalar`**: if `ρ` acts on `Λ` by the scalar `c` at the deck transformation `actOfL .. τ'`, then
  `τ'` acts on the stalk of `FV C ρ` by `c`.
* **`stalkAut_Lu_gen`**: at a geometric point `t` of `A^1_(F_q)`, an automorphism `τ'` of `Spec t.Ω` over `t` acts on
  the stalk of `L_ψ` by `ψ(-a)` when it moves a root `y` of `y^q - y = t` by the deck transformation `a`.

The passage from `FV (asCover Fq) Λ (asRep Fq Λ ψ)` to `Lu Fq Λ ψ` goes through a transport along the equation
`FV_eq_Lu` (one top-level unfolding of `Lu`): unifying `.app (FV ..)` with `.app (Lu ..)` inside the stalk terms
makes the elaborator unfold the stalk colimits instead (over 11 GB, s2 probes).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtLpsi

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

theorem iso_inv_mul_hom {M : ModuleCat Λ} (e' : M ≅ ModuleCat.of Λ Λ) (v : M) (r : Λ) :
    e'.inv.hom (r * e'.hom.hom v) = r • v := by
  rw [show r * e'.hom.hom v = r • e'.hom.hom v from rfl, map_smul, iso_hom_inv_apply]

theorem FV_eq_Lu : FV (asCover Fq) Λ (asRep Fq Λ ψ) = Lu Fq Λ ψ := rfl

/-- A Galois-cover sheaf `FV C ρ` with `ρ` acting on `Λ` by a scalar `c` at `τ'`: `τ'` acts on the stalk by `c`. -/
theorem stalkAut_FV_scalar {A : Type} [CommRing A] [IsDomain A] {C : GalCover A}
    (ρ : Representation Λ C.G Λ) (t : GeomPt (SX A)) (l : Spec (CommRingCat.of t.Ω) ⟶ SY C)
    (hl : l ≫ pr C = t.pt) (τ' : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hτ' : τ' ≫ t.pt = t.pt)
    (c : Λ) (hc : ∀ v : Λ, ρ (actOfL t l hl τ' hτ') v = c * v)
    (x : (t.stalkF Λ).obj (FV C Λ ρ)) :
    ((t.stalkAut Λ τ' hτ').app (FV C Λ ρ)).hom x = c • x := by
  have h2 := stalkAut_stalkFVAt Λ ρ t l hl τ' hτ' ((stalkFVAt Λ ρ t l hl).hom.hom x)
  rw [iso_hom_inv_apply, hc] at h2
  exact h2.trans (iso_inv_mul_hom Λ _ x c)

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Tr =====
section

/-!
# S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces

For `Y` with `σ : Y ≅ Y` (covering `σ_K = Spec τ`), `ι : F_q → Γ(Y)` and `f ∈ Γ(Y)` fixed by `σ` (**`cls_fix`**),
**`LpsiW σ ι f hσ`** is `L_ψ(f) = (cls ι f)^* L_ψ` with the Frobenius structure of `fixW`. If `τ` is the `q`-power
map of `K` and `s` is a `K`-point over `F_(q^r)` (`IsPtOver r s`), then for every `a ∈ F_q` with
`a = Σ_(i<r) τ^i (f(s))` (the trace of `f(s)` from `F_(q^r)` to `F_q`):
* **`arithPt_LpsiW`**: the arithmetic Frobenius acts on `L_ψ(f)_s` by `ψ(-a)`;
* **`frobPt_LpsiW`**: the geometric Frobenius acts by `ψ(a)`;
* **`trace_frobPtL_LpsiW`**: `Tr(Frob_s | L_ψ(f)_s) = ψ(a)` (rank one free stalk).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Pow

variable {K : Type} [Field K] (τ : K ≃+* K)

/-- Telescoping: `τ^r y = y + Σ_(i<r) τ^i (τ y - y)`. -/
theorem pow_apply_telescope (r : ℕ) (y : K) :
    ((τ : K →+* K) ^ r) y = y + ∑ i ∈ Finset.range r, ((τ : K →+* K) ^ i) ((τ : K →+* K) y - y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, map_sub, pow_succ, RingHom.coe_mul, Function.comp_apply]
    ring

end Pow

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {K : Type} [Field K] [IsSepClosed K] (τ : K ≃+* K) {Y : Scheme.{0}} (σ : Y ≅ Y)

/-- `σ` fixes the classifying map when it fixes `ι` and `f`. -/
theorem cls_fix (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤)) (hι : σ.hom.appTop.hom.comp ι = ι)
    (hf : σ.hom.appTop.hom f = f) : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f := by
  rw [cls_comp, hι, hf]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_TensAut =====
section

/-!
# S4-EtLpsi, part 3: stalks of a tensor product are equivariant

For points `Φ₁ ⟶ Φ₂` of a site, the induced map of presheaf fibres is compatible with the comultiplication `δ` of the
oplax monoidal fibre functors (**`presheafFiber_δ_natural`**, by germs: `toPresheafFiber_δ`). For etale sheaves
`P`, `Q` and a geometric point `s`, **`tensStalk s P Q : (P ⊗ Q)_s ≅ P_s ⊗ Q_s`** (inverse of the fibre of
`tensPre`, then `δ`) intertwines the action of an automorphism `τ` of `Spec Ω` over `X` with `τ ⊗ τ`
(**`stalkAut_tensStalk`**, `stalkAut_tensStalk_apply`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology Functor

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section General

universe w v v' u₁ u'

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {A : Type u'} [Category.{v'} A] [MonoidalCategory A] [HasColimitsOfSize.{w, w} A]

omit [MonoidalCategory A] in
theorem toPresheafFiber_hom_presheafFiber {Φ₁ Φ₂ : Point.{w} J} (h : Φ₁ ⟶ Φ₂) (U : C) (x : Φ₂.fiber.obj U)
    (P : Cᵒᵖ ⥤ A) :
    Φ₂.toPresheafFiber U x P ≫ h.presheafFiber.app P = Φ₁.toPresheafFiber U (h.hom.app U x) P := by
  rw [Point.Hom.presheafFiber_app, Point.toPresheafFiber_presheafFiberDesc (hφ := _)]

/-- **Morphisms of points are compatible with `δ`.** -/
theorem presheafFiber_δ_natural {Φ₁ Φ₂ : Point.{w} J} (h : Φ₁ ⟶ Φ₂) (P Q : Cᵒᵖ ⥤ A) :
    h.presheafFiber.app (P ⊗ Q) ≫ OplaxMonoidal.δ Φ₁.presheafFiber P Q =
      OplaxMonoidal.δ Φ₂.presheafFiber P Q ≫ (h.presheafFiber.app P ⊗ₘ h.presheafFiber.app Q) := by
  refine Φ₂.presheafFiber_hom_ext (fun U x => ?_)
  rw [← Category.assoc, toPresheafFiber_hom_presheafFiber, Point.toPresheafFiber_δ, ← Category.assoc,
    Point.toPresheafFiber_δ, tensorHom_comp_tensorHom, toPresheafFiber_hom_presheafFiber, toPresheafFiber_hom_presheafFiber]

end General

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Stalks of a tensor product**, `(P ⊗ Q)_s ≅ P_s ⊗ Q_s`, through the presheaf tensor product. -/
def tensStalk (s : GeomPt X) (P Q : EtSh Λ X) :
    (s.stalkF Λ).obj (P ⊗ Q) ≅ (s.stalkF Λ).obj P ⊗ (s.stalkF Λ).obj Q :=
  (asIso (s.point.presheafFiber.map (tensPre Λ P Q))).symm ≪≫
    asIso (OplaxMonoidal.δ s.point.presheafFiber P.obj Q.obj)

/-- **`tensStalk` is equivariant**: `τ` acts on `(P ⊗ Q)_s` as `τ ⊗ τ`. -/
theorem stalkAut_tensStalk (s : GeomPt X) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) (P Q : EtSh Λ X) :
    (s.stalkAut Λ τ hτ).app (P ⊗ Q) ≫ (tensStalk s P Q).hom =
      (tensStalk s P Q).hom ≫ ((s.stalkAut Λ τ hτ).app P ⊗ₘ (s.stalkAut Λ τ hτ).app Q) := by
  have hnat := (s.autHom τ hτ).presheafFiber.naturality (tensPre Λ P Q)
  have h2 : (s.autHom τ hτ).presheafFiber.app (P ⊗ Q).obj ≫
        inv (s.point.presheafFiber.map (tensPre Λ P Q)) =
      inv (s.point.presheafFiber.map (tensPre Λ P Q)) ≫
        (s.autHom τ hτ).presheafFiber.app (P.obj ⊗ Q.obj) := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  simp only [tensStalk, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, GeomPt.stalkAut,
    Functor.whiskerLeft_app]
  erw [← Category.assoc, h2, Category.assoc, presheafFiber_δ_natural, Category.assoc]
  rfl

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

/-- Multiplication by `r` on `Λ`. -/
def smulHom (r : Λ) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (r • LinearMap.id)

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

/-- `stalkL_stalkAut` in morphism form (stated with `pull`, never with `Lpsi`: the kernel compares
`NatTrans.app` arguments syntactically only). -/
theorem stalkL_stalkAut_hom (g : Z ⟶ SX (asBase Fq)) (l : Spec (CommRingCat.of s.Ω) ⟶ SY (asCover Fq))
    (hl : l ≫ pr (asCover Fq) = (s.map g).pt) {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)}
    (hτ : τ ≫ s.pt = s.pt) :
    (s.stalkAut Λ τ hτ).app ((pull g Λ).obj (Lu Fq Λ ψ)) ≫ (stalkL Fq Λ ψ g s l hl).hom =
      (stalkL Fq Λ ψ g s l hl).hom ≫ smulHom Λ (ψ (-deckVal Fq (actOfL (s.map g) l hl τ (map_aut g s hτ)))) :=
  ModuleCat.hom_ext (LinearMap.ext fun x => stalkL_stalkAut Fq Λ ψ g s l hl hτ x)

theorem liftAt_map (g : Z ⟶ SX (asBase Fq)) {y : s.Ω}
    (hy : y ^ Fintype.card Fq - y = ptHom Fq (s.pt ≫ g) (asPA Fq)) :
    liftAt Fq (s.pt ≫ g) y ≫ pr (asCover Fq) = (s.map g).pt :=
  liftAt_pr Fq hy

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

theorem hι2 (i : Fin 2) : ptι Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq i)) =
    ptι Fq ((eta2 Fq).pt ≫ cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) := by
  rw [ptι_cls, ptι_cls]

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

/-- **Transport** along `ι = ι'`, `f = f'`. -/
def lpsiCongr {X : Scheme.{0}} {ι ι' : Fq →+* Γ(X, ⊤)} {f f' : Γ(X, ⊤)} (hι : ι = ι') (hf : f = f') :
    Lpsi Fq Λ ψ X ι f ≅ Lpsi Fq Λ ψ X ι' f' :=
  (pullCongr Λ (by rw [hι, hf])).app (Lu Fq Λ ψ)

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

-- ===== S4.Def_RP_EtArith_B2T_LpsiA =====
section

/-!
# S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps

On `(Y, σ)`, with the Weil sheaves `LpsiW` (`L_ψ(f)` with `σ` fixing the classifying map):
* **`lpsiCongrW`**: `lpsiCongr` is a Weil map;
* **`pullLpsiIsoW`**: for an equivariant `p : Y' ⟶ Y`, `pullLpsiIso p` is a Weil map
  `p^* L_ψ(f) ⟶ L_ψ(p^* f)` (`pullW` of `EtArithA`);
* **`zeroIsoW`**: `zeroIso : L_ψ(0) ≅ Λ` is a Weil map to `unitW` (when `σ` fixes `ι`).

Each is an instance of a generic map of `PullFix`/`GenW` whose sheaf map has the shape of the `EtLpsi` iso,
so the `_a` lemmas (`.a = iso.hom`) hold by the instance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y)

variable {Y' : Scheme.{0}} (σ' : Y' ≅ Y')

/-- `σ` fixes the zero section when it fixes `ι`. -/
theorem zeroLift_fix (ι : Fq →+* Γ(Y, ⊤)) (hι : σ.hom.appTop.hom.comp ι = ι) :
    σ.hom ≫ zeroLift Fq Y ι = zeroLift Fq Y ι := by
  rw [zeroLift, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  congr 2
  ext1
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, EtLpsi.zeroHom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact congrArg (fun φ : Fq →+* Γ(Y, ⊤) => φ a) hι
  · simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, EtLpsi.zeroHom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_zero]

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_LpsiS =====
section

/-!
# S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map

* `pairMap_fix`: `σ` fixes the pair map `(f, g) : Y ⟶ A^2` when it fixes `ι`, `f`, `g`;
* **`sumIsoW`**: `sumIso : L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` is a Weil map `LpsiW (f + g) ⟶ tensW (LpsiW f) (LpsiW g)`,
  an instance of the generic `sumWG` (so `sumIsoW_a : .a = (sumIso ..).hom` holds by the instance).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y)

/-- `σ` fixes the pair map when it fixes `ι`, `f` and `g`. -/
theorem pairMap_fix (ι : Fq →+* Γ(Y, ⊤)) (f g : Γ(Y, ⊤)) (hι : σ.hom.appTop.hom.comp ι = ι)
    (hf : σ.hom.appTop.hom f = f) (hg : σ.hom.appTop.hom g = g) :
    σ.hom ≫ pairMap Fq Y ι f g = pairMap Fq Y ι f g := by
  rw [pairMap, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp]
  congr 2
  ext1
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C]
    exact congrArg (fun φ : Fq →+* Γ(Y, ⊤) => φ a) hι
  · simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_X]
    fin_cases i
    · simpa using hf
    · simpa using hg

theorem cls_congr {ι ι' : Fq →+* Γ(Y, ⊤)} {f f' : Γ(Y, ⊤)} (hι : ι = ι') (hf : f = f') :
    cls Fq Y ι f = cls Fq Y ι' f' := by
  rw [hι, hf]

section Sum

end Sum

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_DualBij =====
section

/-!
# S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism

**`bijective_of_pair`** (algebra): for `A ≅ C ≅ D ≅ Λ` (free of rank one), `c : A → C` and `ev : C ⊗ B → D`, if
`ev ∘ (c ⊗ 1)` is surjective then `c` is bijective. **`isIso_of_pair`** is its `ModuleCat` form, and
**`isIso_curry`**: for an isomorphism `μ : P ⊗ F ≅ G` of etale sheaves whose stalks `P_s`, `Hom(F, G)_s`, `G_s` are
free of rank one, `curry μ : P ⟶ Hom(F, G)` is an isomorphism (stalks: `ev_s ∘ (curry_s ⊗ 1)` is the stalk of
`tensPre ≫ μ`, read through `δ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section Alg

variable {R : Type*} [CommRing R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- **A rank-one pairing detects bijectivity.** -/
theorem bijective_of_pair (eA : A ≃ₗ[R] R) (eC : C ≃ₗ[R] R) (eD : D ≃ₗ[R] R) (c : A →ₗ[R] C)
    (ev : C ⊗[R] B →ₗ[R] D) (h : Function.Surjective (ev ∘ₗ c.rTensor B)) : Function.Bijective c := by
  have hc : ∀ a, eC (c a) = eA a * eC (c (eA.symm 1)) := fun a => by
    have ha : eA a • eA.symm 1 = a := by
      rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [← ha]
    rw [_root_.map_smul, _root_.map_smul, smul_eq_mul]
  have himg : ∀ t, ∃ r, eD ((ev ∘ₗ c.rTensor B) t) = eC (c (eA.symm 1)) * r := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero, mul_zero]⟩
    | tmul a b =>
      refine ⟨eA a * eD (ev (eC.symm 1 ⊗ₜ b)), ?_⟩
      have hca : c a = (eA a * eC (c (eA.symm 1))) • eC.symm 1 := by
        apply eC.injective
        rw [_root_.map_smul, hc, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, hca, ← TensorProduct.smul_tmul', _root_.map_smul,
        _root_.map_smul, smul_eq_mul]
      ring
    | add t t' ht ht' =>
      obtain ⟨r, hr⟩ := ht
      obtain ⟨r', hr'⟩ := ht'
      exact ⟨r + r', by rw [map_add, map_add, hr, hr', mul_add]⟩
  obtain ⟨t, ht⟩ := h (eD.symm 1)
  obtain ⟨r, hr⟩ := himg t
  rw [ht, LinearEquiv.apply_symm_apply] at hr
  have hu : IsUnit (eC (c (eA.symm 1))) := IsUnit.of_mul_eq_one r hr.symm
  refine ⟨fun a a' haa => ?_, fun y => ?_⟩
  · have h2 := congrArg eC haa
    rw [hc, hc a'] at h2
    exact eA.injective (hu.mul_right_cancel h2)
  · refine ⟨eA.symm (eC y * ↑hu.unit⁻¹), eC.injective ?_⟩
    rw [hc, LinearEquiv.apply_symm_apply, mul_assoc, IsUnit.val_inv_mul, mul_one]

end Alg

universe u

end RamanujanPetersson.EtLpsi

end

end


