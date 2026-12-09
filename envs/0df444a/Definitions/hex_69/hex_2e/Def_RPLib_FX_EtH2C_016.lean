-- Prove2me | Definitions.hex_69.hex_2e.Def_RPLib_FX_EtH2C_016
-- name    : RPLib_FX_EtH2C_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:14:27.804856+00:00
-- url     : https://prove2.me/theorems/692e1827-251b-51db-8057-443f4bffb6b2
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 016
-- statement:
--   File 016 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
--   * `S4.Def_RP_EtCompact_StepX`: S4-EtCompact, part 60: the step at a closed point `(π)` (F7e4 of plan v5)
--   * `S4.Def_RP_EtCompact_Hs`: S4-EtCompact, part 61: global sections of `R¹g_*` lift over a PID (F7f of plan v5)
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_06.hex_a5.Def_RPLib_FX_EtH2C_011

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 016

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_FVExact`: S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact
* `S4.Def_RP_EtCompact_StepX`: S4-EtCompact, part 60: the step at a closed point `(π)` (F7e4 of plan v5)
* `S4.Def_RP_EtCompact_Hs`: S4-EtCompact, part 61: global sections of `R¹g_*` lift over a PID (F7f of plan v5)
* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_FVExact =====
section

/-!
# S4-EtCompact, O9b part 3: `F_V` over one Galois cover is exact

For a finite Galois cover `C` of `Spec A` and equivariant maps `V₁ →ᶠ V₂ →ᵍ V₃` of `C.G`-representations:
* `FVMap_comp_eq_zero`: `g ∘ f = 0` gives `F(f) ≫ F(g) = 0`;
* **`FV_shortExact`**: if `0 → V₁ → V₂ → V₃ → 0` is exact, then `0 → F_{V₁} → F_{V₂} → F_{V₃} → 0` is a short
  exact sequence of etale sheaves (checked on every stalk: each geometric point lifts to the cover, and there the
  stalk sequence is the `V`-sequence).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module Λ V₁] [AddCommGroup V₂] [Module Λ V₂]
  [AddCommGroup V₃] [Module Λ V₃]
  (ρ₁ : Representation Λ C.G V₁) (ρ₂ : Representation Λ C.G V₂) (ρ₃ : Representation Λ C.G V₃)
  (f : V₁ →ₗ[Λ] V₂) (g : V₂ →ₗ[Λ] V₃) (hf : ∀ σ : C.G, f ∘ₗ ρ₁ σ = ρ₂ σ ∘ₗ f)
  (hg : ∀ σ : C.G, g ∘ₗ ρ₂ σ = ρ₃ σ ∘ₗ g)

variable (hinj : Function.Injective f) (hsurj : Function.Surjective g)
  (hex : LinearMap.range f = LinearMap.ker g)

include hinj hsurj in
/-- **`V ↦ F_V` sends short exact sequences of `C.G`-representations to short exact sequences of sheaves.** -/
theorem FV_shortExact :
    (ShortComplex.mk (FVMap Λ ρ₁ ρ₂ f hf) (FVMap Λ ρ₂ ρ₃ g hg)
      (FVMap_comp_eq_zero Λ ρ₁ ρ₂ ρ₃ f g hf hg (comp_eq_zero_of_range_eq_ker Λ f g hex))).ShortExact := by
  refine ShortComplex.ShortExact.mk' ((exact_iff_stalk Λ _).2 fun x => ?_)
    ((mono_iff_stalk Λ _).2 fun x => ?_) ((epi_iff_stalk Λ _).2 fun x => ?_)
  · obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt x)
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range]
    show LinearMap.ker (((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₂ ρ₃ g hg)).hom ≤
      LinearMap.range (((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₁ ρ₂ f hf)).hom
    intro y hy
    have hy' : ((((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₂ ρ₃ g hg)).hom y) = 0 := hy
    have hgv : g ((stalkFVAt Λ ρ₂ (geomPtAt x) l hl).hom.hom y) = 0 := by
      rw [← stalkFVAt_FVMap_hom Λ ρ₂ ρ₃ g hg (geomPtAt x) l hl y, hy', map_zero]
    have hmem : (stalkFVAt Λ ρ₂ (geomPtAt x) l hl).hom.hom y ∈ LinearMap.range f := by
      rw [hex]
      exact hgv
    obtain ⟨u, hu⟩ := hmem
    refine ⟨(stalkFVAt Λ ρ₁ (geomPtAt x) l hl).inv.hom u, ?_⟩
    show (((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₁ ρ₂ f hf)).hom ((stalkFVAt Λ ρ₁ (geomPtAt x) l hl).inv.hom u) = y
    rw [stalkFVAt_FVMap, hu, iso_hom_inv_apply]
  · obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt x)
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro y hy
    have hy' : ((((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₁ ρ₂ f hf)).hom y) = 0 := hy
    have h1 : f ((stalkFVAt Λ ρ₁ (geomPtAt x) l hl).hom.hom y) = 0 := by
      rw [← stalkFVAt_FVMap_hom Λ ρ₁ ρ₂ f hf (geomPtAt x) l hl y, hy', map_zero]
    have h2 : (stalkFVAt Λ ρ₁ (geomPtAt x) l hl).hom.hom y = 0 := hinj (h1.trans (map_zero f).symm)
    rw [← iso_hom_inv_apply Λ (stalkFVAt Λ ρ₁ (geomPtAt x) l hl) y, h2, map_zero]
  · obtain ⟨l, hl⟩ := exists_lift (C := C) (geomPtAt x)
    rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨u, hu⟩ := hsurj ((stalkFVAt Λ ρ₃ (geomPtAt x) l hl).hom.hom z)
    refine ⟨(stalkFVAt Λ ρ₂ (geomPtAt x) l hl).inv.hom u, ?_⟩
    show (((geomPtAt x).stalkF Λ).map (FVMap Λ ρ₂ ρ₃ g hg)).hom ((stalkFVAt Λ ρ₂ (geomPtAt x) l hl).inv.hom u) = z
    rw [stalkFVAt_FVMap, hu, iso_hom_inv_apply]

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_StepX =====
section

/-!
# S4-EtCompact, part 60: the step at a closed point `(π)` (F7e4 of plan v5)

**`exists_step`**: for `c : g_* Q ⟶ C` epi killing `g_* p`, `b : Λ ⟶ C` and `x = (π)`, a global
`a : Λ ⟶ g_* Q` with `x ∈ Good (b - a ≫ c)` and `D(π) ⊆ Good (a ≫ c)`. Chart at `x` (`Chart.exists_chart_sc`),
Kummer decomposition at a fibre point (`KDecAt.exists_dec`), local factorisation (`LFq.exists_lf`), the global
Kummer section (`GlobQ.exists_globQ`) with `r = ∑ n i • e i`, and `Step.exists_kill` for `s - a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Step

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]
  {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))} {ι : Ns ⟶ I} {p : I ⟶ Q}

/-- **The step at `x = (π)`.** -/
theorem exists_step (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] [Epi p] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C) [Epi c]
    (hc : (push (gen A) Λ).map p ≫ c = 0) (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C)
    (x : Spec (CommRingCat.of A)) (π : A) (hπ : π ≠ 0) (hx : x.asIdeal = Ideal.span {π}) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q,
      x ∈ Supp.Good A (b - a ≫ c) ∧ ∀ y : Spec (CommRingCat.of A), π ∉ y.asIdeal → y ∈ Supp.Good A (a ≫ c) := by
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
  have hP₀π : P₀.asIdeal.comap (algebraMap A B) = Ideal.span {π} := (congrArg PrimeSpectrum.asIdeal hP₀).trans hx
  have halg : algebraMap A (SeparableClosure (κ0 A)) π ≠ 0 :=
    fun h => hπ (Chart.alg_injective (h.trans (map_zero _).symm))
  have hφc : ∀ i, phiB A a₀ (c' i) ≠ 0 :=
    fun i h => hγ0 i ((pow_eq_zero_iff (NeZero.ne d)).1 ((hγd i).trans h))
  have hlf : ∀ i, ∃ (n : ℕ) (v s' : B), v ∉ P₀.asIdeal ∧ s' ∉ P₀.asIdeal ∧
      phiB A a₀ s' * phiB A a₀ (c' i) = phiB A a₀ v * algebraMap A (SeparableClosure (κ0 A)) π ^ n :=
    fun i => LFq.exists_lf (phiB A a₀) P₀.asIdeal (hker a₀) π hP₀π halg (hφc i)
  choose n v s' hv hs' hrel using hlf
  -- the global Kummer section
  obtain ⟨ϖ, mx, ax, hϖ, hmx, hgerm, hgood⟩ :=
    GlobQ.exists_globQ ι p hex hN hιp hdA hζ hζG hd π hπ (∑ i, n i • e i)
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

end RamanujanPetersson.EtCompact.Step

end

end

-- ===== S4.Def_RP_EtCompact_Hs =====
section

/-!
# S4-EtCompact, part 61: global sections of `R¹g_*` lift over a PID (F7f of plan v5)

`A` a principal ideal domain, `g = gen A : Spec κ(η) ⟶ Spec A`.

* **`lift_all`**: for `c : g_* Q ⟶ C` epi killing `g_* p`, every `b : Λ ⟶ C` is `a ≫ c` (noetherian induction on the
  closed set `(Good b)ᶜ`: the generic point is good (`Step.gen_good`), a bad closed point `(π)` is removed by
  `Step.exists_step` without creating new bad points);
* **`hs_gen`**: the hypothesis `hs` of `H_push_two_eq_zero'` for `N` with Galois-trivial `d`-torsion stalk.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Hs

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.Kummer
  RamanujanPetersson.EtCompact.LT

variable {A : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Every `b : Λ ⟶ C` lifts** through `c`. -/
theorem lift_all {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}
    {ι : Ns ⟶ I} {p : I ⟶ Q}
    (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] [Epi p] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ Ns (x0 A), d • v = 0)
    {C : EtSh Λ (Spec (CommRingCat.of A))} (c : (push (gen A) Λ).obj Q ⟶ C) [Epi c]
    (hc : (push (gen A) Λ).map p ≫ c = 0) (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b := by
  have key : ∀ Z : TopologicalSpace.Closeds (Spec (CommRingCat.of A)),
      ∀ b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C, (Supp.Good A b)ᶜ ⊆ (Z : Set (Spec (CommRingCat.of A))) →
        ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b := by
    intro Z
    refine WellFoundedLT.induction (motive := fun Z : TopologicalSpace.Closeds (Spec (CommRingCat.of A)) =>
      ∀ b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ C, (Supp.Good A b)ᶜ ⊆ (Z : Set (Spec (CommRingCat.of A))) →
        ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj Q, a ≫ c = b) Z ?_
    intro Z ih b hb
    by_cases hZ : ∀ y, y ∈ Supp.Good A b
    · exact ⟨0, by rw [zero_comp]; exact (Supp.eq_zero_of b hZ).symm⟩
    simp only [not_forall] at hZ
    obtain ⟨x, hxb⟩ := hZ
    have hx0 : x.asIdeal ≠ ⊥ := fun h => hxb (Step.gen_good hex hN hdA hζ hζG hd c hc b x h)
    obtain ⟨π, hπx⟩ : ∃ π : A, x.asIdeal = Ideal.span {π} :=
      ⟨Submodule.IsPrincipal.generator x.asIdeal, (Submodule.IsPrincipal.span_singleton_generator x.asIdeal).symm⟩
    have hπ : π ≠ 0 := fun h => hx0 (hπx.trans (Ideal.span_singleton_eq_bot.2 h))
    obtain ⟨a, hxa, hga⟩ := Step.exists_step hex hN hιp hdA hζ hζG hd c hc b x π hπ hπx
    have hmax : x.asIdeal.IsMaximal := IsPrime.to_maximal_ideal (hpi := x.isPrime) hx0
    have hsub : (Supp.Good A (b - a ≫ c))ᶜ ⊆ (Supp.Good A b)ᶜ \ {x} := by
      intro y hy
      refine ⟨fun hyb => hy ?_, fun hyx => hy ?_⟩
      · by_cases hπy : π ∈ y.asIdeal
        · have hle : x.asIdeal ≤ y.asIdeal := by
            rw [hπx, Ideal.span_le, Set.singleton_subset_iff]
            exact hπy
          have hxy : x = y := PrimeSpectrum.ext (hmax.eq_of_le y.isPrime.ne_top hle)
          rw [← hxy]
          exact hxa
        · exact KCe.good_sub b (a ≫ c) hyb (hga y hπy)
      · rw [Set.mem_singleton_iff.1 hyx]
        exact hxa
    have hlt : (⟨(Supp.Good A (b - a ≫ c))ᶜ, (Supp.isOpen_good A _).isClosed_compl⟩ :
        TopologicalSpace.Closeds (Spec (CommRingCat.of A))) < Z :=
      SetLike.lt_iff_le_and_exists.2 ⟨fun y hy => hb (hsub hy).1, x, hb hxb, fun h => h hxa⟩
    obtain ⟨a', ha'⟩ := ih _ hlt (b - a ≫ c) fun y hy => hy
    exact ⟨a' + a, by rw [Preadditive.add_comp, ha', sub_add_cancel]⟩
  exact key ⊤ b (by simp)

/-- **The hypothesis `hs` of `H_push_two_eq_zero'`** over a PID. -/
theorem hs_gen (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ N (x0 A)), galRep Λ N (x0 A) σ v = v)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ N (x0 A), d • v = 0)
    (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ R1 (gen A) Λ N) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj (Qt Λ N),
      a ≫ cokernel.π (LerayG.pushπ (push (gen A) Λ) N) = b := by
  have hS := (ShortComplex.exact_cokernel (Injective.ι N)).map ((geomPtAt (x0 A)).stalkF Λ)
  rw [ShortComplex.moduleCat_exact_iff] at hS
  exact lift_all (ι := Injective.ι N) (p := cokernel.π (Injective.ι N)) (fun y hy => hS y hy) hN
    (cokernel.condition _) hdA hζ hζG hd (cokernel.π (LerayG.pushπ (push (gen A) Λ) N)) (cokernel.condition _) b

end RamanujanPetersson.EtCompact.Hs

end

end

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- `hcMapU` as a `Λ`-linear map. -/
def hcMapUL {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →ₗ[Λ] c.Hc Λ Set.univ G n where
  toFun := hcMapU Λ c a n
  map_add' := map_add _
  map_smul' r x := by
    rw [hcMapU_apply, hcMapU_apply]
    exact Ext.smul_comp x _ (add_zero n) r

theorem hcMapUL_apply {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapUL c a n x = hcMapU Λ c a n x := rfl

end Smul

end RamanujanPetersson.EtH2C

end

end


