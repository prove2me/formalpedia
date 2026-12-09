-- Prove2me | Definitions.hex_27.hex_1f.Def_RPLib_FX_EtOrthCnt_001
-- name    : RPLib_FX_EtOrthCnt_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:36:17.784129+00:00
-- url     : https://prove2.me/theorems/271f92b0-af4c-5ec4-8bd6-02f6a7c96d19
-- title:
--   Artin-Schreier count on the affine line with constant free coefficients, library file 001
-- statement:
--   File 001 of the library for the Artin-Schreier count on the affine line: declarations from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtOrth_CntMa`: S4-EtOrth, part 31a: `Ext` into a finite biproduct, and `L ⊗ M_X` for a constant free `M`
--   * `S4.Def_RP_EtOrth_CntM`: S4-EtOrth, part 31b: COUNT for a constant free coefficient module `M`
--
--   **Formalization note.** One file of a library formalizing the Artin-Schreier count on the affine line: for $K$ an algebraically closed field algebraic over $\mathbb{F}_q$, $f \in K[T]$ of degree $N \ge 1$ with $p \nmid N$, $\Lambda$ a finite local ring with principal maximal ideal killed by a power of a prime $\ell \ne p$, an additive character $\psi$ of $\mathbb{F}_q$ with $\psi(a) - 1$ a unit for some $a$, and $M$ a free $\Lambda$-module of rank $r$, $H^0_c(\mathbb{A}^1_K, \mathcal{L}_\psi(f) \otimes M) = 0$ and $H^1_c(\mathbb{A}^1_K, \mathcal{L}_\psi(f) \otimes M)$ is free of rank $r(N-1)$ (`lpsiCountM`). The case $M = \Lambda$ (`lpsiCount`) is in `RPLib_FX_Lisse2D_179`; this file adds the decomposition $\mathcal{L} \otimes M_X \cong \bigoplus_{r} \mathcal{L}$ (`tensConstIso`) and the transport of bases and vanishing of $\operatorname{Ext}$ along it (`nonempty_basis_ext_of_iso`, `subsingleton_ext_of_iso`). The declarations of each library module are copied verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module; they are definitions together with proved lemmas (no `sorry`), so that solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques, §3 (cohomology of the Artin-Schreier sheaves L_ψ(f) on the affine line); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups (Ann. of Math. Studies 116), Ch. 2 (Grothendieck-Ogg-Shafarevich formula and Swan conductors of L_ψ(f)); C. A. Weibel, An Introduction to Homological Algebra, Cambridge University Press (1994), §3.4 (Ext and finite direct sums)

import Mathlib
import Definitions.hex_51.hex_fb.Def_RPLib_FX_Lisse2D_179

/-!
# The Artin-Schreier count on the affine line with constant free coefficients, library file 001

Declarations of the formalization of the Artin-Schreier count on A^1: for `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`
and `M` a free module of rank `r` over a finite local ring `Λ` with principal maximal ideal, `H⁰_c(A¹_K, L_ψ(f) ⊗ M) = 0`
and `H¹_c(A¹_K, L_ψ(f) ⊗ M)` is free of rank `r·(N - 1)` (`lpsiCountM`), from the case `M = Λ` (`lpsiCount`, library
file RPLib_FX_Lisse2D_179) and the decomposition `L ⊗ M_X ≅ ⨁_{Fin r} L`. Each module below is copied verbatim with
its own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtOrth_CntMa`: S4-EtOrth, part 31a: `Ext` into a finite biproduct, and `L ⊗ M_X` for a constant free `M`
* `S4.Def_RP_EtOrth_CntM`: S4-EtOrth, part 31b: COUNT for a constant free coefficient module `M`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtOrth_CntMa =====
section

/-!
# S4-EtOrth, part 31a: `Ext` into a finite biproduct, and `L ⊗ M_X` for a constant free `M`

* `extLinBiproduct`: the `R`-linear form of `Ext X (⨁ Y) n ≃ Π j, Ext X (Y j) n` (`HasExt` implicit);
* `nonempty_basis_ext_of_iso`, `subsingleton_ext_of_iso`: if `Y ≅ ⨁_{Fin r} Y1` and `Y1 ≅ Y0`, a basis of
  `Ext X Y0 n` indexed by `ι` gives one of `Ext X Y n` indexed by `Fin r × ι`, and `Ext X Y0 n = 0` gives
  `Ext X Y n = 0` (generic in the abelian `R`-linear category, so the etale instance is checked only where used);
* `tensConstIso`: `L ⊗ M_X ≅ ⨁_{Fin r} L` for `M` free of rank `r` (basis `b`).
-/

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Abelian

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

section Gen

universe w v u t

variable {R : Type t} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C] {hC : HasExt.{w} C}

/-- `Ext X (⨁ Y) n ≃ₗ[R] Π j, Ext X (Y j) n`. -/
def extLinBiproduct (X : C) {J : Type} [Fintype J] (Y : J → C) [HasBiproduct Y] (n : ℕ) :
    Ext X (⨁ Y) n ≃ₗ[R] (∀ j, Ext X (Y j) n) :=
  { Ext.addEquivBiproduct X (biproduct.isBilimit Y) n with
    map_smul' := fun r x => funext fun _ => Ext.smul_comp x _ (add_zero n) r }

variable (R) in
/-- `Ext X Y n ≃ₗ[R] (Fin r → Ext X Y0 n)` from `Y ≅ ⨁_{Fin r} Y1` and `Y1 ≅ Y0`. -/
def extPowEquiv (X : C) {Y Y1 Y0 : C} {r : ℕ} [HasBiproduct (fun _ : Fin r => Y1)]
    (e : Y ≅ ⨁ (fun _ : Fin r => Y1)) (e1 : Y1 ≅ Y0) (n : ℕ) :
    Ext X Y n ≃ₗ[R] (Fin r → Ext X Y0 n) :=
  (extIsoRightL R X e n).trans ((extLinBiproduct X _ n).trans
    (LinearEquiv.piCongrRight fun _ => extIsoRightL R X e1 n))

/-- A basis of `Ext X Y0 n` indexed by `ι` gives one of `Ext X Y n` indexed by `Fin r × ι` when
`Y ≅ ⨁_{Fin r} Y1` and `Y1 ≅ Y0`. -/
theorem nonempty_basis_ext_of_iso (X : C) {Y Y1 Y0 : C} {r : ℕ} [HasBiproduct (fun _ : Fin r => Y1)]
    (e : Y ≅ ⨁ (fun _ : Fin r => Y1)) (e1 : Y1 ≅ Y0) (n : ℕ) {ι : Type*}
    (B : Module.Basis ι R (Ext X Y0 n)) : Nonempty (Module.Basis (Fin r × ι) R (Ext X Y n)) :=
  ⟨((Pi.basis fun _ : Fin r => B).reindex (Equiv.sigmaEquivProd _ _)).map (extPowEquiv R X e e1 n).symm⟩

variable (R) in
include R in
/-- `Ext X Y0 n = 0` gives `Ext X Y n = 0` when `Y ≅ ⨁_{Fin r} Y1` and `Y1 ≅ Y0`. -/
theorem subsingleton_ext_of_iso (X : C) {Y Y1 Y0 : C} {r : ℕ} [HasBiproduct (fun _ : Fin r => Y1)]
    (e : Y ≅ ⨁ (fun _ : Fin r => Y1)) (e1 : Y1 ≅ Y0) (n : ℕ) (h : Subsingleton (Ext X Y0 n)) :
    Subsingleton (Ext X Y n) :=
  (extPowEquiv R X e e1 n).toEquiv.subsingleton

end Gen

attribute [local instance] Abelian.hasFiniteBiproducts in
/-- `L ⊗ M_X ≅ ⨁_{Fin r} L` for `M` free with basis `b`. -/
def tensConstIso (Λ : Type) [CommRing Λ] {X : Scheme.{0}} (L : EtSh Λ X) {M : Type} [AddCommGroup M]
    [Module Λ M] {r : ℕ} (b : Module.Basis (Fin r) Λ M) :
    L ⊗ constSh Λ X (ModuleCat.of Λ M) ≅ ⨁ (fun _ : Fin r => L) :=
  whiskerLeftIso L ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).mapIso
      (b.equivFun.toModuleIso ≪≫ (ModuleCat.biproductIsoPi (fun _ : Fin r => ModuleCat.of Λ Λ)).symm) ≪≫
      (constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).mapBiproduct (fun _ : Fin r => ModuleCat.of Λ Λ)) ≪≫
    (tensorLeft L).mapBiproduct (fun _ : Fin r => unitSh Λ X) ≪≫ biproduct.mapIso (fun _ => ρ_ L)

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_CntM =====
section

/-!
# S4-EtOrth, part 31b: COUNT for a constant free coefficient module `M`

**`lpsiCountM`** (COUNT): for `f ∈ K[T]` of degree `N ≥ 1`, `p ∤ N`, and `M` free of rank `r` over a finite local
`Λ` with principal maximal ideal, `H⁰_c(A¹_K, L_ψ(f) ⊗ M) = 0` and `H¹_c(A¹_K, L_ψ(f) ⊗ M)` is free of rank
`r·(N - 1)` (a basis indexed by `Fin r × Fin (N - 1)`), from `lpsiCount` (`M = Λ`), `tensConstIso` and the generic
`subsingleton_ext_of_iso` / `nonempty_basis_ext_of_iso`.
-/

set_option autoImplicit false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Abelian Polynomial

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtLin

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **COUNT** (constant free `M` of rank `r`): for `f ∈ K[T]` of degree `N ≥ 1` with `p ∤ N`,
`H⁰_c(A¹_K, L_ψ(f) ⊗ M) = 0` and `H¹_c(A¹_K, L_ψ(f) ⊗ M)` is free of rank `r·(N - 1)` over a finite local `Λ`
with principal maximal ideal. -/
theorem lpsiCountM [IsLocalRing Λ] (f : K[X]) (h1 : 1 ≤ f.natDegree) (hpN : ¬ ringChar Fq ∣ f.natDegree)
    (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0)
    (hψ : ∃ a, IsUnit (ψ a - 1)) (lam : Λ) (hlam : IsLocalRing.maximalIdeal Λ = Ideal.span {lam})
    {M : Type} [AddCommGroup M] [Module Λ M] {r : ℕ} (b : Module.Basis (Fin r) Λ M) :
    Subsingleton ((A1.cpt K).Hc Λ Set.univ
      (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 0) ∧
      Nonempty (Module.Basis (Fin r × Fin (f.natDegree - 1)) Λ ((A1.cpt K).Hc Λ Set.univ
        (Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] f) ⊗ constSh Λ (A1 K) (ModuleCat.of Λ M)) 1)) := by
  obtain ⟨h0, ⟨B⟩⟩ := lpsiCount Fq K Λ ψ f h1 hpN l hl n hΛ hψ lam hlam
  exact ⟨subsingleton_ext_of_iso Λ _
      (((A1.cpt K).ext Λ).mapIso (cutUnivIso _ ≪≫ tensConstIso Λ _ b) ≪≫ ((A1.cpt K).ext Λ).mapBiproduct _)
      (((A1.cpt K).ext Λ).mapIso (cutUnivIso _).symm) 0 h0,
    nonempty_basis_ext_of_iso _
      (((A1.cpt K).ext Λ).mapIso (cutUnivIso _ ≪≫ tensConstIso Λ _ b) ≪≫ ((A1.cpt K).ext Λ).mapBiproduct _)
      (((A1.cpt K).ext Λ).mapIso (cutUnivIso _).symm) 1 B⟩

end RamanujanPetersson.EtOrth

end

end


