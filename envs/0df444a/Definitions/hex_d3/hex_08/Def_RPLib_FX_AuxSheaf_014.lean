-- Prove2me | Definitions.hex_d3.hex_08.Def_RPLib_FX_AuxSheaf_014
-- name    : RPLib_FX_AuxSheaf_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:59:02.694698+00:00
-- url     : https://prove2.me/theorems/d308eba8-c32c-5560-a1dd-2c31394e05f7
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 014
-- statement:
--   File 014 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_StepL`: S4-EtArtinVan, DED-GLS part 3: the step at a closed point with a local uniformiser
--   * `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
--   * `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
--   * `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
--   * `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
--   * `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
--   * `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b1.hex_9e.Def_RPLib_FX_AuxSheaf_012

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 014

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_StepL`: S4-EtArtinVan, DED-GLS part 3: the step at a closed point with a local uniformiser
* `S4.Def_RP_EtArtinVan_H2Ded`: S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`
* `S4.Def_RP_EtH2W_IStab`: S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs
* `S4.Def_RP_EtH2W_IThm`: S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart
* `S4.Def_RP_AuxSheaf_Cmp`: S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`
* `S4.Def_RP_AuxSheaf_Sw`: S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers
* `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
-/

set_option autoImplicit false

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

-- ===== S4.Def_RP_EtArtinVan_H2Ded =====
section

/-!
# S4-EtArtinVan, DED-GLS part 4: `H²(Spec A, Λ) = 0` under `KumUnif A d`

`A` a noetherian integrally closed domain, `g = gen A`.

* **`lift_all'`**, **`hs_gen'`**: `Hs.lift_all` / `Hs.hs_gen` with `KumUnif A d` in place of a PID (noetherian
  induction on the bad set; the step at `x` (`exists_step'`) creates no new bad point);
* **`H_two_eq_zero_of_kumUnif`**: `H²(Spec κ(η), -) = 0`, `d` a unit with a primitive `d`-th root of unity in `A`,
  `d • Λ = 0`, `KumUnif A d`: `H²(Spec A, Λ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.Kummer RamanujanPetersson.EtCompact.LT

section Lift

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A]
  {Λ : Type} [CommRing Λ]

/-- **Every `b : Λ ⟶ C` lifts** through `c` (`KumUnif A d` in place of a PID). -/
theorem lift_all' {Ns I Q : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))}
    {ι : Ns ⟶ I} {p : I ⟶ Q}
    (hex : ∀ y, (((geomPtAt (x0 A)).stalkF Λ).map p).hom y = 0 →
      ∃ x, (((geomPtAt (x0 A)).stalkF Λ).map ι).hom x = y)
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ Ns (x0 A)), galRep Λ Ns (x0 A) σ v = v)
    [Injective I] [Mono ι] [Epi p] (hιp : ι ≫ p = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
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
    obtain ⟨π, hπx, hπy⟩ := hK x hx0
    have hπ : π ≠ 0 := by
      rintro rfl
      obtain ⟨-, s, hs, hsx⟩ := hπx
      have hs0 : s ≠ 0 := fun h => hs (h ▸ x.asIdeal.zero_mem)
      refine hx0 (eq_bot_iff.2 fun a ha => ?_)
      have h1 := hsx a ha
      rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at h1
      exact (Ideal.mem_bot).2 ((mul_eq_zero.1 h1).resolve_left hs0)
    obtain ⟨a, hxa, hga⟩ := exists_step' hex hN hιp hdA hζ hζG hd c hc b x π hπ hπx
    have hsub : (Supp.Good A (b - a ≫ c))ᶜ ⊆ (Supp.Good A b)ᶜ \ {x} := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        exact absurd hxa hy
      · exact ⟨fun hyb => hy (KCe.good_sub b (a ≫ c) hyb (hga y (hπy y hyx))), hyx⟩
    have hlt : (⟨(Supp.Good A (b - a ≫ c))ᶜ, (Supp.isOpen_good A _).isClosed_compl⟩ :
        TopologicalSpace.Closeds (Spec (CommRingCat.of A))) < Z :=
      SetLike.lt_iff_le_and_exists.2 ⟨fun y hy => hb (hsub hy).1, x, hb hxb, fun h => h hxa⟩
    obtain ⟨a', ha'⟩ := ih _ hlt (b - a ≫ c) fun y hy => hy
    exact ⟨a' + a, by rw [Preadditive.add_comp, ha', sub_add_cancel]⟩
  exact key ⊤ b (by simp)

/-- **The hypothesis `hs` of `H_push_two_eq_zero'`** under `KumUnif A d`. -/
theorem hs_gen' (N : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))))
    (hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ N (x0 A)), galRep Λ N (x0 A) σ v = v)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) (hK : KumUnif A d) {ζ : SeparableClosure (κ0 A)} (hζ : IsPrimitiveRoot ζ d)
    (hζG : ∀ σ : Gal (x0 A), σ ζ = ζ) (hd : ∀ v : stalk Λ N (x0 A), d • v = 0)
    (b : unitSh Λ (Spec (CommRingCat.of A)) ⟶ R1 (gen A) Λ N) :
    ∃ a : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push (gen A) Λ).obj (Qt Λ N),
      a ≫ cokernel.π (LerayG.pushπ (push (gen A) Λ) N) = b := by
  have hS := (ShortComplex.exact_cokernel (Injective.ι N)).map ((geomPtAt (x0 A)).stalkF Λ)
  rw [ShortComplex.moduleCat_exact_iff] at hS
  exact lift_all' (ι := Injective.ι N) (p := cokernel.π (Injective.ι N)) (fun y hy => hS y hy) hN
    (cokernel.condition _) hdA hK hζ hζG hd (cokernel.π (LerayG.pushπ (push (gen A) Λ) N)) (cokernel.condition _) b

end Lift

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtH2W_IStab =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 6: the inertia of an étale chart is the stabilizer downstairs

For `A → B` injective and étale, `v ∈ Spec B`, put `QA := fA⁻¹ (PP B v)`, a prime of `integralClosure A Ω_A`
over `gM v` (`QA_comap`), where `fA x = EE x`. Then `phi` maps `II B v` into the stabilizer of `QA`
(`phi_mem_stab`), and, when every element of `integralClosure B Ω_B` is congruent mod `PP B v` to an element
of `A` (trivial residue extension), every element of that stabilizer is in the range of `phi`
(`exists_phi_of_stab`, through `IFld.fix_of_stab` and `IPl.exists_phi_eq`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2W.IStab

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtH2W.IPl

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]

/- Low priority, so that `GenPt.algS` stays the instance on `Ω_A` (else `algAB A A` competes). -/
attribute [local instance 10] algAB

attribute [local instance] towerAB

variable (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

/-- HEADLINE: with trivial residue extension at `v`, the stabilizer of `QA` lies in the range of `phi`. -/
theorem exists_phi_of_stab [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal)
    (π : Gal (GenBr.genPt A)) (hπ : ∀ y, galB (GenPt.conj A π) y ∈ QA A B hAB v ↔ y ∈ QA A B hAB v) :
    ∃ σ, phi A B hAB σ = π := by
  have := isAlg_B A B hAB
  have hPv : ∀ c : B, c ∈ v.asIdeal → algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v := by
    intro c hc
    rw [← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]
    exact hc
  have hA : ∀ a : A, algebraMap A (GenPt.genS B).Ω a = 0 → a = 0 := fun a ha =>
    hAB ((GenPt.genS_inj B ((show algebraMap B (GenPt.genS B).Ω (algebraMap A B a) = 0 from ha).trans
      (map_zero _).symm)).trans (map_zero _).symm)
  have hstd : ∃ f : B, algebraMap B (integralClosure B (GenPt.genS B).Ω) f ∉ GenPt.PP B v ∧
      Algebra.IsStandardEtale A (Localization.Away f) := by
    have : v.asIdeal.IsPrime := v.isPrime
    have : Algebra.IsEtaleAt A v.asIdeal := Algebra.FormallyEtale.comp A B (Localization.AtPrime v.asIdeal)
    obtain ⟨f, hf, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) v.asIdeal
    refine ⟨f, fun h => hf ?_, hstd⟩
    rw [← EtPi1Geo.chi_eq_zero_iff, ← RingHom.mem_ker, GenPt.PP_ker]
    exact h
  have hres : ∀ x : integralClosure A (GenPt.genS B).Ω, ∃ a : A,
      IFld.eT x - algebraMap A (integralClosure B (GenPt.genS B).Ω) a ∈ GenPt.PP B v := by
    intro x
    obtain ⟨c, hc⟩ := hPP (IFld.eT x)
    obtain ⟨a, ha⟩ := hresB c
    refine ⟨a, ?_⟩
    have e : IFld.eT x - algebraMap A (integralClosure B (GenPt.genS B).Ω) a =
        (IFld.eT x - algebraMap B (integralClosure B (GenPt.genS B).Ω) c) +
          algebraMap B (integralClosure B (GenPt.genS B).Ω) (c - algebraMap A B a) := by
      rw [map_sub, IsScalarTower.algebraMap_apply A B (integralClosure B (GenPt.genS B).Ω)]
      abel
    rw [e]
    exact (GenPt.PP B v).add_mem hc (hPv _ ha)
  let ρ : (GenPt.genS B).Ω ≃ₐ[A] (GenPt.genS B).Ω :=
    (Ealg A B hAB).symm.trans ((GenPt.conj A π).trans (Ealg A B hAB))
  have hρ : ∀ x : integralClosure A (GenPt.genS B).Ω,
      IFld.eT (galB ρ x) ∈ GenPt.PP B v ↔ IFld.eT x ∈ GenPt.PP B v := by
    intro x
    have h := hπ ((Ealg A B hAB).symm.mapIntegralClosure x)
    have e1 : fA A B hAB (galB (GenPt.conj A π) ((Ealg A B hAB).symm.mapIntegralClosure x)) =
        IFld.eT (galB ρ x) := Subtype.ext rfl
    have e2 : fA A B hAB ((Ealg A B hAB).symm.mapIntegralClosure x) = IFld.eT x :=
      Subtype.ext ((Ealg A B hAB).apply_symm_apply (x : (GenPt.genS B).Ω))
    rw [QA, Ideal.mem_comap, Ideal.mem_comap, e1, e2] at h
    exact h
  refine exists_phi_eq A B hAB π fun b => ?_
  exact IFld.fix_of_stab hA (GenPt.PP B v) hstd hres ρ hρ b

end RamanujanPetersson.EtH2W.IStab

end

end

-- ===== S4.Def_RP_EtH2W_IThm =====
section

/-!
# S4-EtH2-W (b) INERT-ET, part 7: wild inertia at the base point gives `WildAt` on every étale chart

`WildBase t jI G'`: for every prime `Q` of `integralClosure A Ω_A` over `t` there is a subgroup `Pw` of
`Gal(genPt A)` inside the stabilizer of `Q`, normalised by that stabilizer, with `ProUnit Λ Pw`, and with no
nonzero `Pw`-fixed vector in the generic stalk of `(push jI) G'`. This is the absolute wild inertia at `t`
(the stabilizer of `Q` is the inertia group at `t`, the residue field being algebraically closed).

* `chart_wild`: on an étale chart `(B, v)` over `t` with trivial residue extension, `Pw.comap phi` works:
  normalised by `II B v` (`IStab.phi_mem_stab`), pro-unit (`IPro.proUnit_comap_phi`, as `Pw ⊆ range phi` by
  `IStab.exists_phi_of_stab`), no fixed vectors (`IStk.exists_stalkTr`).
* **`wildAt_of_wildBase`** (`A = k[X]`, `t` closed), and **`hc2_eq_zero_of_wildBase`**: H2W under `WildBase`
  at `∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift
  RamanujanPetersson.EtH2W.IPl

section Base

variable {Λ : Type} [CommRing Λ]

/-- HEADLINE: `WildBase` gives the chart condition on an étale chart with trivial residue extension. -/
theorem chart_wild (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    [Algebra.Etale A B] (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]
    (v : Spec (CommRingCat.of B)) {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion jI]
    (G' : EtSh Λ U)
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) (hW : WildBase (gM A B v) jI G') :
    ∃ Pw : Subgroup (Gal (GenBr.genPt B)), (∀ σ ∈ GenPt.II B v, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) ∧
      ProUnit Λ Pw ∧
      ∀ m : stalk Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
          (GenBr.genPt B), (∀ π ∈ Pw, galRep Λ _ (GenBr.genPt B) π m = m) → m = 0 := by
  obtain ⟨Pw, hPs, hPn, hPu, hPm⟩ := hW (IStab.QA A B hAB v) inferInstance (IStab.QA_comap A B hAB v)
  have hrange : Pw ≤ (phi A B hAB).range := fun π hπ =>
    MonoidHom.mem_range.mpr (IStab.exists_phi_of_stab A B hAB v hPP hresB π (hPs π hπ))
  refine ⟨Pw.comap (phi A B hAB), fun σ hσ π hπ => ?_, IPro.proUnit_comap_phi A B hAB Pw hrange hPu,
    fun m hm => ?_⟩
  · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    exact hPn _ (IStab.phi_mem_stab A B hAB v σ hσ) _ hπ
  · obtain ⟨T, hT⟩ := IStk.exists_stalkTr A B hAB jI G'
    apply T.injective
    rw [map_zero]
    refine hPm (T m) fun π hπ => ?_
    obtain ⟨σ, rfl⟩ := MonoidHom.mem_range.mp (hrange hπ)
    rw [← hT, hm σ hπ]

end Base

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- HEADLINE: absolute wild inertia at a closed point `t` of `A¹` gives `WildAt` (every étale chart over `t`). -/
theorem wildAt_of_wildBase (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] (G' : EtSh Λ U) (hW : WildBase t jI G') : WildAt k t jI G' := by
  intro B _ _ _ _ v hv
  have hAB := algebraMap_injective k B
  let _ : Algebra k B := ((algebraMap k[X] B).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have hvc : IsClosed ({v} : Set (Spec (CommRingCat.of B))) :=
    Cech.isClosed_pt (T := LT.specEt k[X] B) v (by
      rw [show (LT.specEt k[X] B).hom v = t from hv]
      exact ht)
  have hmax : v.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal v).mp hvc
  have hresB : ∀ c : B, ∃ a : k[X], c - algebraMap k[X] B a ∈ v.asIdeal := by
    intro c
    letI := Ideal.Quotient.field v.asIdeal
    have : Module.Finite k (B ⧸ v.asIdeal) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ v.asIdeal)
    obtain ⟨c0, hc0⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ v.asIdeal)).2
      (Ideal.Quotient.mk v.asIdeal c)
    refine ⟨algebraMap k k[X] c0, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← IsScalarTower.algebraMap_apply k k[X] B,
      Ideal.Quotient.mk_algebraMap, hc0, sub_self]
  have : Etale (gM k[X] B) := etale_chMap k B
  have hW' : WildBase (gM k[X] B v) jI G' := by
    rw [show gM k[X] B v = t from hv]
    exact hW
  exact chart_wild k[X] B hAB v jI G' (fun b => GenPt.PP_res k B v hvc b) hresB hW'

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_Cmp =====
section

/-!
# S4-AuxSheaf L2c: the composite of two finite Galois covers of `A¹_{F_q}`

For `M₁, M₂ ≤ maxUnram` (finite Galois over `K = F_q(T)`), the joint restriction
`cmpPi : π₁ → range (res₁ × res₂)` has kernel the fixing subgroup of `M₁ ⊔ M₂`
(`cmpPi_eq_one_iff`, the `hπM` input of GOS-C's `k4_h1c` for `Mf := M₁ ⊔ M₂`), is onto and has
open kernel. `restrict_sup` is the field-theory step `restrict (M₁ ⊔ M₂) = restrict M₁ ⊔ restrict M₂`.
-/

set_option autoImplicit false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS

section Cmp

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]
  (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

theorem isOpen_ker_cmpPi :
    IsOpen ((cmpPi Fq h1 h2).ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) :=
  isOpen_ker_prodR _ _ (isOpen_ker_resPt Fq h1) (isOpen_ker_resPt Fq h2)

end Cmp

end RamanujanPetersson.AuxSheaf


end

-- ===== S4.Def_RP_AuxSheaf_Sw =====
section

/-!
# S4-AuxSheaf L2d (part 1): the composite cover group and breaks along towers

`tower_chiAllBrk` moves "all breaks `x`" of a character along a tower (Herbrand). For `M₁, M₂ ≤ K_U`,
`cmpG` is the joint image of `π₁` in `Gal(M₁) × Gal(M₂)` and `twistP_comp_iotaG` identifies `twistP ρ χ` on
`Gal(M₁ ⊔ M₂)` (through GOS's `iotaG`) with the twist of `ρ ∘ res₁` by `χ ∘ res₂`.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine

section Tower

end Tower

section Iota

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]
  (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
  (hMU : M1 ⊔ M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))

theorem prFst_iotaG [Fintype (cmpG Fq h1 h2)] :
    (prFst (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)).comp
      (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU)) =
      resLE (RatFunc Fq) (le_sup_left : M1 ≤ M1 ⊔ M2) := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨σ, rfl⟩ := resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU g
  rw [MonoidHom.comp_apply, iotaG_resPt, resPt_trans Fq h1 le_sup_left hMU]
  rfl

theorem prSnd_iotaG [Fintype (cmpG Fq h1 h2)] :
    (prSnd (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2)).comp
      (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU)) =
      resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2) := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨σ, rfl⟩ := resPt_surjective (Rfin Fq (RatFunc Fq)) (RatFunc Fq) hMU g
  rw [MonoidHom.comp_apply, iotaG_resPt, resPt_trans Fq h2 le_sup_right hMU]
  rfl

/-- `twistP ρ χ` on `Gal(M₁ ⊔ M₂)`: the twist of `ρ ∘ res₁` by `χ ∘ res₂`. -/
theorem twistP_comp_iotaG [Fintype (cmpG Fq h1 h2)] {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) :
    (twistP (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h1) (resPt (Rfin Fq (RatFunc Fq)) (RatFunc Fq) h2) ρ χ).comp
      (iotaG Fq hMU (cmpPi Fq h1 h2) (cmpPi_eq_one_iff Fq h1 h2 hMU)) =
      twistL (ρ.comp (resLE (RatFunc Fq) (le_sup_left : M1 ≤ M1 ⊔ M2)))
        (χ.comp (resLE (RatFunc Fq) (le_sup_right : M2 ≤ M1 ⊔ M2))) := by
  rw [← prFst_iotaG Fq h1 h2 hMU, ← prSnd_iotaG Fq h1 h2 hMU]
  rfl

end Iota

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_CntX =====
section

/-!
# S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`

`twR ρ χ`: `twistP ρ χ` pulled back to `π₁` along `cmpPi`, with `isOpen_ker_twR` and `isEquivariant_twR` (a
`ρ`-equivariant `Λ`-linear map is `twR`-equivariant); `subrep_eq_one` / `quotient_eq_one` (trivial actions pass to
subrepresentations and quotients). **`cx1_surjective_twist`**: the cone differential `d¹` of `twR ρ χ` is onto
(`H2K ≅ H²_c = 0`, `subsingleton_h2c_of_twist`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section Rep

end Rep

section CntX

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

theorem isOpen_ker_twR (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) {Λ V : Type} [CommRing Λ] [AddCommGroup V]
    [Module Λ V] (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V) (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) :
    IsOpen ((twR Fq h1 h2 ρ χ).ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) :=
  isOpen_comp_ker _ _ (isOpen_ker_cmpPi Fq h1 h2)

end CntX

end RamanujanPetersson.AuxSheaf

end

end


