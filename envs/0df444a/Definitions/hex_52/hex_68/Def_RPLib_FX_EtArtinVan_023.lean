-- Prove2me | Definitions.hex_52.hex_68.Def_RPLib_FX_EtArtinVan_023
-- name    : RPLib_FX_EtArtinVan_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T06:49:33.450574+00:00
-- url     : https://prove2.me/theorems/52682252-b8e9-55f3-8c11-0040b2073419
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 023
-- statement:
--   File 023 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
--   * `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
--   * `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
--   * `S4.Def_RP_EtArtinVan_StepL`: S4-EtArtinVan, DED-GLS part 3: the step at a closed point with a local uniformiser
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_c3.hex_f5.Def_RPLib_FX_EtArtinVan_022

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 023

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtCd`: S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)
* `S4.Def_RP_EtCompact_R2Gen`: S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)
* `S4.Def_RP_EtCompact_R1Gen`: S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve
* `S4.Def_RP_EtArtinVan_StepL`: S4-EtArtinVan, DED-GLS part 3: the step at a closed point with a local uniformiser
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_PtCd =====
section

/-!
# S4-EtCompact, part 38: `H^(n+2)` of a point vanishes when `cd ≤ 1` (CC2c)

`X ≅ Spec κ(x0)` (`IsIso (X.fromSpecResidueField x0)`), `G = Gal x0`.

* `PtH2 x0 F`: every locally constant 2-cocycle of `G` in `F_x̄` is the coboundary of a locally constant cochain;
* `coboundary_of_coker`: if `PtH2 x0 F`, every locally constant 1-cocycle in `(I/F)_x̄` (`F ↪ I` injective) is a
  coboundary (lift it to `I_x̄`, correct the lift by a cochain in `F_x̄`, use `coboundary_of_injective`);
* `h1_coker_eq_zero`: then `H¹(X, I/F) = 0` (an extension of `Λ_X` by `I/F` splits on stalks, hence as sheaves);
* **`pt_H_eq_zero`**: if `PtH2 x0 F` for all `F`, then `H^(n+2)(X, F) = 0` (dimension shifting);
* **`pt_H_eq_zero_of_hypL`**: the same when `Gal x0` satisfies `HypL ℓ` and `ℓ^k = 0` in `Λ` (`h2_lcCob`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne

universe u

variable {X : Scheme.{u}} (x0 : X) [IsIso (X.fromSpecResidueField x0)] {Λ : Type u} [CommRing Λ]

/-- **`H^(n+2)(Spec κ, F) = 0`** when `Gal(κ^sep/κ)` satisfies `HypL ℓ` and `ℓ^k = 0` in `Λ`. -/
theorem pt_H_eq_zero_of_hypL (l : ℕ) [Fact l.Prime] (hL : HypL l (Gal x0)) (k : ℕ) (hΛ : ((l ^ k : ℕ) : Λ) = 0)
    (n : ℕ) (F : EtSh Λ X) (e : H Λ F (n + 2)) : e = 0 :=
  pt_H_eq_zero x0 (ptH2_of_hypL x0 l hL k hΛ) n F e

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_R2Gen =====
section

/-!
# S4-EtCompact, A4: `R²g_* = 0` out of a `C₁` field point (hypothesis `hR` of `R1Gen.H_push_gen_eq_zero`)

`Y ≅ Spec κ(y0)`, `g : Y ⟶ Z` any morphism, `HypL ℓ (Gal y0)`, `ℓ^k = 0` in `Λ`.

* `exists_open_stab`, `stab`, `stab_isOpen`: stabilisers of fibre points are open subgroups of `Gal y0`;
* **`app_surjective`**: `I(W) → (I/Qt M)(W)` is surjective for every étale `W → Y` (lift the germs with
  `PtSub.lift_fixed_sub` + `PtSub.coboundary_of_coker_sub` for `H = stab a`, glue with
  `GalLift.exists_lift_of_fixed`), i.e. `H¹(W, Qt M) = 0`;
* **`isZero_R1_qt`**: `R¹g_*(Qt M) = 0` (`≅ R²g_* M`): `g_*` of `I → I/Qt M` is surjective on sections;
* **`isZero_R1_qt_of_C1`**: the same at `Spec κ(y)` for a `C₁` residue field with a primitive `ℓ`-th root of 1.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtCompact.R2Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

universe u

section Stab

end Stab

section Field

variable {Y : Scheme.{u}} (y0 : Y) [IsIso (Y.fromSpecResidueField y0)] {Λ : Type u} [CommRing Λ]

/-- **`R²g_* = 0`**: `R¹g_*(Qt M) = 0` for every `g : Y ⟶ Z` out of a field point with `HypL ℓ`. -/
theorem isZero_R1_qt {Z : Scheme.{u}} (g : Y ⟶ Z) (l : ℕ) [Fact l.Prime] (hL : HypL l (Gal y0)) (k : ℕ)
    (hΛ : ((l ^ k : ℕ) : Λ) = 0) (M : EtSh Λ Y) : IsZero (R1 g Λ (Qt Λ M)) := by
  have : Sheaf.IsLocallySurjective ((push g Λ).map (cokernel.π (Injective.ι (Qt Λ M)))) :=
    Presheaf.isLocallySurjective_of_surjective _ _ fun V =>
      app_surjective y0 l hL k hΛ M ((etPull g).obj V.unop)
  have : Epi ((push g Λ).map (cokernel.π (Injective.ι (Qt Λ M)))) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).1 this
  exact isZero_cokernel_of_epi _

end Field

end RamanujanPetersson.EtCompact.R2Gen

end

end

-- ===== S4.Def_RP_EtCompact_R1Gen =====
section

/-!
# S4-EtCompact, B1: `R¹g_* N` has vanishing generic stalk, hence no higher cohomology on a curve

`A` a noetherian integrally closed domain of dimension `≤ 1`, `g = gen A : Spec κ(η) ⟶ Spec A`.

* **`isZero_R1_gen`**: the stalk of `R¹g_* N` at `η` vanishes (`GenStalk.epi_push` + `GPtIso.isZero_stalk_cokernel`);
* `eq_genPt`: the only non-closed point of `Spec A` is `η`; `hF_R1`;
* **`H_R1_eq_zero`**: `H^(n+1)(Spec A, R¹g_* N) = 0` when the closed points have trivial Galois groups
  (`Cech.H_eq_zero_of_closed`);
* **`H_push_gen_eq_zero`**: `H^(n+3)(Spec A, g_* N) = 0` given `H²(η, -) = 0` and `R²g_* = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.R1Gen

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

variable {A : Type} [CommRing A] [IsDomain A] {Λ : Type} [CommRing Λ]

theorem hF_R1 [IsIntegrallyClosed A] [Ring.KrullDimLE 1 A]
    (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (y : Spec (CommRingCat.of A))
    (hy : ¬ IsClosed ({y} : Set (Spec (CommRingCat.of A)))) : IsZero (Cech.Mx (R1 (gen A) Λ N) y) := by
  obtain rfl := eq_genPt y hy
  exact isZero_R1_gen N

/-- **`H^(n+1)(Spec A, R¹g_* N) = 0`** (closed points with trivial Galois groups). -/
theorem H_R1_eq_zero [IsNoetherianRing A] [IsIntegrallyClosed A] [Ring.KrullDimLE 1 A]
    (hG : ∀ y : Spec (CommRingCat.of A), IsClosed ({y} : Set (Spec (CommRingCat.of A))) → Subsingleton (Gal y))
    (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (n : ℕ)
    (e : H Λ (R1 (gen A) Λ N) (n + 1)) : e = 0 :=
  Cech.H_eq_zero_of_closed (R1 (gen A) Λ N) (hF_R1 N) hG n e

end RamanujanPetersson.EtCompact.R1Gen

end

end

-- ===== S4.Def_RP_EtArtinVan_StepL =====
section

/-!
# S4-EtArtinVan, DED-GLS part 3: the step at a closed point with a local uniformiser

**`exists_step'`**: `Step.exists_step` for `x` with `LocGen x π` (in place of `x = (π)`): a global
`a : Λ ⟶ g_* Q` with `x ∈ Good (b - a ≫ c)` and `y ∈ Good (a ≫ c)` wherever `LocPow d y π`
(`exists_lf'` for the local factorisation, `exists_globQ'` for the global Kummer section).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Step
  RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} {ι : Ns ⟶ I} {p : I ⟶ Q}

/-- **The step at `x` with `LocGen x π`**: `x` becomes good, no point with `LocPow d y π` turns bad. -/
theorem exists_step' (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] [Epi p] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C) [Epi c]
    (hc : (push (gen A) Λ).map p ≫ c = 0) (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C)
    (x : Spec (CommRingCat.of A)) (π : A) (hπ : π ≠ 0) (hx : LocGen x.asIdeal π) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q,
      x ∈ Supp.Good A (b - a ≫ c) ∧ ∀ y : Spec (CommRingCat.of A), LocPow d y.asIdeal π → y ∈ Supp.Good A (a ≫ c) := by
  have hι : Function.Injective (((geomPtAt (x0 A)).stalkF Λ).map ι).hom :=
    (ModuleCat.mono_iff_injective _).1 ((mono_iff_stalk Λ ι).1 inferInstance (x0 A))
  have hN' : ∀ (σ : Gal (x0 A)) (n : stalk Λ Ns (x0 A)), galRep Λ I (x0 A) σ
      ((((geomPtAt (x0 A)).stalkF Λ).map ι).hom n) = (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n := by
    intro σ n
    have h1 := LinearMap.congr_fun (galRep_natural Λ ι (x0 A) σ) n
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hN]
  -- the chart and the lift `m`
  obtain ⟨B, _, _, _, P₀, hP₀, hsub, ⟨a₀⟩, hker, s, hs⟩ := Chart.exists_chart_sc A c b x
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B))),
      (c.hom.app (op (specEt A B))).hom s₀ = Supp.sc b (specEt A B) := ⟨s, hs⟩
  have hep : Epi (((geomPtAt (x0 A)).stalkF Λ).map p) := (epi_iff_stalk Λ p).1 inferInstance (x0 A)
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective _).1 hep
    (((geomPtAt (x0 A)).point.toPresheafFiber _ a₀ Q.obj).hom s₀)
  obtain ⟨k, γ, c', e, hγ0, hγd, hobs⟩ := KDecAt.exists_dec hex hι hN' hdA hζ hζG hd s₀ a₀ m hm
  -- local factorisation at `P₀`
  have hP₀π : P₀.asIdeal.comap (algebraMap A B) = x.asIdeal := congrArg PrimeSpectrum.asIdeal hP₀
  have halg : algebraMap A (SeparableClosure (κ0 A)) π ≠ 0 :=
    fun h => hπ (Chart.alg_injective (h.trans (map_zero _).symm))
  have hφc : ∀ i, phiB A a₀ (c' i) ≠ 0 :=
    fun i h => hγ0 i ((pow_eq_zero_iff (NeZero.ne d)).1 ((hγd i).trans h))
  have hlf : ∀ i, ∃ (n : ℕ) (v s' : B), v ∉ P₀.asIdeal ∧ s' ∉ P₀.asIdeal ∧
      phiB A a₀ s' * phiB A a₀ (c' i) = phiB A a₀ v * algebraMap A (SeparableClosure (κ0 A)) π ^ n :=
    fun i => exists_lf' (phiB A a₀) P₀.asIdeal (hker a₀) x.asIdeal π hP₀π hx halg (hφc i)
  choose n v s' hv hs' hrel using hlf
  -- the global Kummer section
  obtain ⟨ϖ, mx, ax, hϖ, hmx, hgerm, hgood⟩ :=
    exists_globQ' ι p hex hN hιp hdA hζ hζG hd π hπ (∑ i, n i • e i)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Q.obj.obj (op ((etPull (gen A)).obj (specEt A B))),
      t₀ = Supp.sc ax (specEt A B) := ⟨_, rfl⟩
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hϖ
    exact halg hϖ.symm
  have hs'0 : ∀ i, phiB A a₀ (s' i) ≠ 0 := fun i h => hs' i (hker a₀ (RingHom.mem_ker.2 h))
  have hσt : ∀ σ : Gal (x0 A), (galAct (x0 A) σ).app _ a₀ = a₀ → ∀ z : B, σ (phiB A a₀ z) = phiB A a₀ z :=
    fun σ hσ z => (FibPt.phi_galAct_apply (x0 A) (gen A) (specEt A B) (𝟙 _) σ a₀ z).symm.trans
      (congrArg (fun a => phiB A a z) hσ)
  have hβ : ∀ i, (γ i * phiB A a₀ (s' i) / ϖ ^ n i) ^ d = phiB A a₀ (v i * s' i ^ (d - 1)) := fun i => by
    rw [map_mul, map_pow]
    exact KumForm.root_twist_pow (n i) halg (hγd i) hϖ (hrel i)
  -- the Kummer condition for `s₀ - t₀` at `a₀`
  have h₀ : KCe.KCAt A ι p hζ (s₀ - t₀) (fun i => v i * s' i ^ (d - 1)) e a₀ := by
    refine ⟨m - mx, ?_, fun i => γ i * phiB A a₀ (s' i) / ϖ ^ n i, hβ, fun σ hσ => ?_⟩
    · rw [map_sub, map_sub, hm, ht₀, hgerm]
      rfl
    · have hadm := adm hex s₀ a₀ m hm σ hσ
      have hadmx : ∃ n', (((geomPtAt (x0 A)).stalkF Λ).map ι).hom n' = galRep Λ I (x0 A) σ mx - mx :=
        ⟨_, (hmx σ).symm⟩
      have hϖd : σ (ϖ ^ d) = ϖ ^ d := by
        rw [hϖ, IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
      have htw : ∀ i, dlog hζ (σ (γ i * phiB A a₀ (s' i) / ϖ ^ n i) / (γ i * phiB A a₀ (s' i) / ϖ ^ n i)) =
          dlog hζ (σ (γ i) / γ i) - (n i : ZMod d) * dlog hζ (σ ϖ / ϖ) := fun i =>
        KumForm.dlog_twist hζ σ (n i) (hγ0 i) (hs'0 i) hϖ0 (hσt σ hσ _)
          (by rw [hβ i, hσt σ hσ]) hϖd
      rw [KCe.obs_sub hι hadm hadmx, hobs σ hσ, Obs.obs_eq_of hι (hmx σ).symm]
      simp only [htw]
      exact (KumForm.sum_twist hd (fun i => dlog hζ (σ (γ i) / γ i)) n _ e).symm
  have hu : ∀ i, v i * s' i ^ (d - 1) ∉ P₀.asIdeal := fun i =>
    P₀.asIdeal.primeCompl.mul_mem (hv i) (P₀.asIdeal.primeCompl.pow_mem (hs' i) _)
  obtain ⟨V', G, w, hw, f, hf⟩ := exists_kill hex hι hN' hdA hζ hζG P₀ (s₀ - t₀) _ e hu a₀ h₀
  refine ⟨ax, ⟨V', w, (congrArg (fun φ => φ w) (MorphismProperty.Over.w G)).symm.trans
    ((congrArg (fun z => (specEt A B).hom z) hw).trans hP₀), ?_⟩, fun y hy => hgood c hc y hy⟩
  have h1 : Supp.sc (b - ax ≫ c) (specEt A B) = (c.hom.app (op (specEt A B))).hom (s₀ - t₀) := by
    rw [Supp.sc_sub, Supp.sc_comp, ← hs₀, ← ht₀]
    exact (LinearMap.map_sub (c.hom.app (op (specEt A B))).hom s₀ t₀).symm
  rw [← Supp.sc_map (b - ax ≫ c) G, h1]
  have h2 := congrArg (fun ψ => ψ.hom (s₀ - t₀)) (c.hom.naturality G.op)
  simp only [ModuleCat.hom_comp] at h2
  refine h2.symm.trans ?_
  show (c.hom.app (op V')).hom ((Q.obj.map ((etPull (gen A)).map G).op).hom (s₀ - t₀)) = 0
  rw [← hf]
  refine (congrArg (fun ψ => (ψ.hom.app (op V')).hom f) hc).trans ?_
  simp
  rfl

end RamanujanPetersson.EtArtinVan.Ded

end

end


