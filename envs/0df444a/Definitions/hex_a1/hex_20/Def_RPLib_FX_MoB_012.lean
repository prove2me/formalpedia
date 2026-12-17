-- Prove2me | Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012
-- name    : RPLib_FX_MoB_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:54:01.406205+00:00
-- url     : https://prove2.me/theorems/a1208714-84e6-56d0-99c8-95ca0fa9825c
-- title:
--   Katz's fourth-moment reduction, library file 012
-- statement:
--   File 012 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
--   * `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
--   * `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
--   * `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
--   * `S4.Def_RP_MomentB_Ew`: S4-MomentB, item 6b: right exact linear functors are bounded by `M ⊗ T(Λ)`
--   * `S4.Def_RP_MomentB_Sh4a`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`
--   * `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
--   * `S4.Def_RP_MomentB_Sfr`: S4-MomentB, item 5(b) link: Schur over `O` from Schur over `E`, and coinvariants over `O/λ^k`
--   * `S4.Def_RP_MomentB_Hyp`: S4-MomentB, part 6a: S4-MomentA's headline as ONE named hypothesis
--   * `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
--   * `S4.Def_RP_MomentB_Upb`: S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis
--   * `S4.Def_RP_MomentB_Fq`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`
--   * `S4.Def_RP_MomentB_Rdx`: S4-MomentB, item 6b link: S4-MomentA's `momentIso` gives the hypothesis `MomentAReduction`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b2.hex_98.Def_RPLib_FX_EtCupB_009
import Definitions.hex_53.hex_24.Def_RPLib_FX_MoA_034

/-!
# Katz's fourth-moment bound, library file 012

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArtinVan_Rng`: S4-EtArtinVan, part 1: the vanishing-range form of Leray
* `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
* `S4.Def_RP_EtPBC_C2_DiagL`: S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)
* `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
* `S4.Def_RP_MomentB_Ew`: S4-MomentB, item 6b: right exact linear functors are bounded by `M ⊗ T(Λ)`
* `S4.Def_RP_MomentB_Sh4a`: S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`
* `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
* `S4.Def_RP_MomentB_Sfr`: S4-MomentB, item 5(b) link: Schur over `O` from Schur over `E`, and coinvariants over `O/λ^k`
* `S4.Def_RP_MomentB_Hyp`: S4-MomentB, part 6a: S4-MomentA's headline as ONE named hypothesis
* `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
* `S4.Def_RP_MomentB_Upb`: S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis
* `S4.Def_RP_MomentB_Fq`: S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`
* `S4.Def_RP_MomentB_Rdx`: S4-MomentB, item 6b link: S4-MomentA's `momentIso` gives the hypothesis `MomentAReduction`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArtinVan_Rng =====
section

/-!
# S4-EtArtinVan, part 1: the vanishing-range form of Leray

`adj : L ⊣ R` with `L` exact, `C` with enough injectives.
* **`ext_eq_zero_of_range`**: if `R^q N = 0` for all `q > a` and `Ext^p(A, M) = 0` for every `M` and
  every `p > b`, then `Ext^n(L A, N) = 0` for every `n > a + b`
  (induction on `a` by the dimension shift `N ↪ P⁰ ↠ Qc P` of S4-EtLeray).
* **`H_eq_zero_of_range`** (étale sheaves, `h : X ⟶ Y`): `R^q h_* N = 0` for `q > a` and
  cohomological dimension `≤ b` on `Y` give `H^n(X, N) = 0` for `n > a + b`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtArtinVan

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe w v v' u u'

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] [R.Additive]
variable [EnoughInjectives C]

include adj in

/-- **Vanishing-range Leray**: `R^q N = 0` for `q > a` and `Ext^p(A, -) = 0` for `p > b` give
`Ext^n(L A, N) = 0` for `n > a + b`. -/
theorem ext_eq_zero_of_range (A : D) (b : ℕ)
    (hb : ∀ (M : D) (p : ℕ), b < p → ∀ e : Ext A M p, e = 0) :
    ∀ (a : ℕ) (N : C), (∀ q : ℕ, a < q → IsZero ((R.rightDerived q).obj N)) →
      ∀ (n : ℕ), a + b < n → ∀ e : Ext (L.obj A) N n, e = 0
  | 0, N, hN, n, hn, e => by
    obtain ⟨x, rfl⟩ := (edgeEquiv adj A N (fun q => hN (q + 1) (by omega)) n).surjective e
    rw [hb _ n (by omega) x, map_zero]
  | a + 1, N, hN, n, hn, e => by
    let P : InjectiveResolution N := injectiveResolution N
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hQ : ∀ q : ℕ, a < q → IsZero ((R.rightDerived q).obj (Qc P)) := by
      intro q hq
      obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      exact (hN (q' + 2) (by omega)).of_iso (dsIso P R q')
    obtain ⟨x, rfl⟩ := (deltaEquiv (L.obj A) P k (k + 2) rfl).surjective e
    rw [ext_eq_zero_of_range A b hb a (Qc P) hQ (k + 1) (by omega) x, map_zero]

end Generic

end RamanujanPetersson.EtArtinVan

end

end

-- ===== S4.Def_RP_EtCupB_Cns =====
section

/-!
# S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)

* **`famDual`**: `R¹ pr_!(L_ψ(-f) ⊗ pr^*M^∨) ≅ Hom(R¹ pr_!(L_ψ(f) ⊗ pr^*M), Λ(-1))` on `S`, for `W∞` fibres;
* **`auxDual`**: the case of Katz's auxiliary sheaves `G = R¹ pr_!(pr^*F ⊗ L_ψ(T^N + aT + bT^e))` on `A²`;
* `auxDualU`: `Ḡ ≅ G^∨` (the geometric form, `Λ(-1)` trivialised).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtFinite Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)

include p hl in
theorem freeClosed_auxR (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (N e r : ℕ) (hK : K4C Fq K Λ ψ F N e r) :
    FreeClosedStalks Λ (auxR Fq K Λ ψ F N e 1) := fun y hy => by
  have := isIso_geomPtAt (AnP.toSpecK K 2) y hy
  obtain ⟨B⟩ := auxR_stalk_basis Fq K Λ ψ p l hl m hΛ' F N e r hK (geomPtAt y)
  exact ⟨Module.Free.of_basis B, Module.Finite.of_basis B⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtPBC_C2_DiagL =====
section

/-! # S4-EtPBC-C2, part 14: the diagonal line in `A^(n+1)` and its closure `P¹` (P3-DIM-CURVE for lines)

The diagonal **`diagA K n : A¹ ⟶ A^n`** (the line `x₁ = ⋯ = xₙ` of `A^n`; for `n = 4` the line `L` of
S4-MomentB) and its closure **`diagZ K n : P¹ ⟶ (An.cpt K n).Z`** in `(P¹)^n`, with the square
**`diagA_j`** (`diagA ≫ j = chartA1 ≫ diagZ`) and **`isClosedImmersion_diagZ`** (a section of the first
projection). Hence **`An.hc_add_three_eq_zero_diag`**: `H^(q+3)_c(S, F) = 0` on `A^(n+1)` for every `S` inside the
diagonal line and every `F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

universe u

section Prod

end Prod

variable (K : Type u) [Field K]

/-- A section `(𝟙, b)` of the first projection of a fibre product over a separated `q` is a closed immersion. -/
theorem isClosedImmersion_lift_id {A C S : Scheme.{u}} (p : A ⟶ S) (q : C ⟶ S) [IsSeparated q] (b : A ⟶ C)
    (w : 𝟙 A ≫ p = b ≫ q) : IsClosedImmersion (pullback.lift (𝟙 A) b w) := by
  have : IsClosedImmersion (pullback.lift (𝟙 A) b w ≫ pullback.fst p q) := by
    rw [pullback.lift_fst]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst p q)

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_MomentB_Pts =====
section

/-!
# S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections

* `cm j : A⁴ ⟶ A¹` (the coordinate maps, `crd_eq`), `an4_hom_ext`, `a1_hom_ext`: morphisms into
  `A⁴` / `A¹` over `K` are determined by their coordinates.
* `appTop_eq_of_ev`: functions with the same value at `x` agree on `Spec κ(x)`;
  `cm_eq_of_tv`: equal coordinate values give equal coordinate maps on `Spec κ(x)`.
* `mem_range_of_lift`: `x ∈ range g` once `Spec κ(x) ⟶ X` factors through `g`.
* `mem_diagLine`: a point with four equal coordinates is on the diagonal line;
  `inter12_sub`, `inter0_sub`: `Z₁ ∩ Z₂` and `Z₀ ∩ (Z₁ ∪ Z₂)` lie on it, so
  `hc3_inter12`, `hc3_inter0`: their `H^3_c` vanish (S4-EtPBC-C2's curve bound).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.MomentA
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] [IsAlgClosed K]

/-- Morphisms into `A¹` over `K` are determined by the pull-back of `X`. -/
theorem a1_hom_ext {T : Scheme.{0}} (f g : T ⟶ A1 K) (h0 : f ≫ A1.toSpecK K = g ≫ A1.toSpecK K)
    (hX : f.appTop.hom (γA K[X] X) = g.appTop.hom (γA K[X] X)) : f = g := by
  apply ext_of_isAffine
  have hC : CommRingCat.ofHom (C : K →+* K[X]) ≫ (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫
      f.appTop = CommRingCat.ofHom C ≫ (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv ≫ g.appTop := by
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.ΓSpecIso_inv_naturality_assoc]
    change _ ≫ (f ≫ A1.toSpecK K).appTop = _ ≫ (g ≫ A1.toSpecK K).appTop
    rw [h0]
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact congrArg (fun φ => φ.hom a) hC
  · exact hX

/-- `x ∈ range g` once `Spec κ(x) ⟶ X` factors through `g`. -/
theorem mem_range_of_lift {X Y : Scheme.{0}} (g : Y ⟶ X) (x : X)
    (σ : Spec (X.residueField x) ⟶ Y) (h : σ ≫ g = X.fromSpecResidueField x) : x ∈ Set.range g := by
  let s : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
  refine ⟨σ s, ?_⟩
  rw [← Scheme.Hom.comp_apply, h]
  exact Scheme.fromSpecResidueField_apply x s

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Ew =====
section

/-!
# S4-MomentB, item 6b: right exact linear functors are bounded by `M ⊗ T(Λ)`

For a right exact `Λ`-linear functor `T` on `Λ`-modules (S4-EtH2-C's `HcFun`) and a finite module `M`,
the map `M ⊗ T(Λ) → T(M)`, `m ⊗ t ↦ T(r ↦ r m)(t)`, is onto (the half of Eilenberg–Watts the upper
bound needs). Hence `|T(M)| ≤ |M ⊗ T(Λ)|`.

* `ewMap T M : M ⊗[Λ] T(Λ) →ₗ[Λ] T(M)`, `ewMap_tmul`;
* `ewMap_surjective`, **`card_le_ew`**.
-/

set_option autoImplicit false

open CategoryTheory TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtH2C

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

/-- `m ⊗ t ↦ ι_t(m) = T(r ↦ r m)(t)`. -/
def ewMap (M : ModuleCat.{0} Λ) : M ⊗[Λ] T.obj (ModuleCat.of Λ Λ) →ₗ[Λ] T.obj M :=
  TensorProduct.lift
    { toFun := fun m =>
        { toFun := fun t => T.iota t M m
          map_add' := fun t t' => (T.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m))).map_add t t'
          map_smul' := fun r t =>
            (T.map (ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m))).map_smul r t }
      map_add' := fun m m' => LinearMap.ext fun t => (T.iotaL t M).map_add m m'
      map_smul' := fun r m => LinearMap.ext fun t => (T.iotaL t M).map_smul r m }

theorem ewMap_tmul (M : ModuleCat.{0} Λ) (m : M) (t : T.obj (ModuleCat.of Λ Λ)) :
    ewMap T M (m ⊗ₜ t) = T.iota t M m :=
  TensorProduct.lift.tmul _ _

theorem ewMap_natural {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : M ⊗[Λ] T.obj (ModuleCat.of Λ Λ)) :
    T.map g (ewMap T M x) = ewMap T N (TensorProduct.map g.hom LinearMap.id x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m t =>
    rw [ewMap_tmul, TensorProduct.map_tmul, ewMap_tmul, HcFun.iota_natural]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem ewMap_surj_free (ι : Type) [Fintype ι] [DecidableEq ι] (y : T.obj (ModuleCat.of Λ (ι → Λ))) :
    y ∈ LinearMap.range (ewMap T (ModuleCat.of Λ (ι → Λ))) := by
  have h1 : y = ∑ i, T.map (HcFun.sng ι i) (T.map (HcFun.prj ι i) y) := by
    conv_lhs => rw [← T.map_id _ y, ← HcFun.sum_prj_sng, HcFun.map_sum]
    exact Finset.sum_congr rfl fun i _ => T.map_comp _ _ y
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ⟨Pi.single i 1 ⊗ₜ T.map (HcFun.prj ι i) y, ?_⟩
  have hs : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ (ModuleCat.of Λ (ι → Λ)) (Pi.single i 1)) =
      HcFun.sng ι i := by
    ext
    simp
  rw [ewMap_tmul, HcFun.iota, hs]

theorem ewMap_surjective (M : ModuleCat.{0} Λ) [Module.Finite Λ M] :
    Function.Surjective (ewMap T M) := by
  intro y
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  obtain ⟨y', rfl⟩ := T.surj π hπ y
  obtain ⟨x, rfl⟩ := ewMap_surj_free T (Fin n) y'
  exact ⟨TensorProduct.map π LinearMap.id x, (ewMap_natural T (ModuleCat.ofHom π) x).symm⟩

/-- **`|T(M)| ≤ |M ⊗ T(Λ)|`** for a finite module `M`. -/
theorem card_le_ew (M : ModuleCat.{0} Λ) [Module.Finite Λ M]
    [Finite (M ⊗[Λ] T.obj (ModuleCat.of Λ Λ))] :
    Nat.card (T.obj M) ≤ Nat.card (M ⊗[Λ] T.obj (ModuleCat.of Λ Λ)) :=
  Nat.card_le_card_of_surjective _ (ewMap_surjective T M)

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Sh4a =====
section

/-!
# S4-MomentB, item 6b: `H^k_c` of a plane `σ(A²) ⊂ A⁴` is `H^k_c(A², σ^* W)`

For a composite `σ = σa ≫ σb` of sections of the coordinate projections `A⁴ ⟶ A³ ⟶ A²`:
compact-support Leray along `A^(n+1) ⟶ A^n` (S4-EtLeray, `anLerayEquiv`) with the section
computation `R^0 pr_!(σ_* G) ≅ G`, `R^(q+1) pr_!(σ_* G) = 0` (S4-FourierB, `Sect`), twice.

* `loft_an`, `isClosedImmersion_sect`;
* `hcSectStep : H^k_c(A^(n+1), σ_* G) ≃+ H^k_c(A^n, G)`;
(part 1; `hcSig`, `hcPlane` in `Def_RP_MomentB_Sh4b`)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.FourierB RamanujanPetersson.Lisse2D

variable (K : Type) [Field K] [IsAlgClosed K]

theorem isClosedImmersion_sect (n : ℕ) (σ : An K n ⟶ An K (n + 1)) (hσ : σ ≫ An.proj K n = 𝟙 _) :
    IsClosedImmersion σ := by
  have := isClosedImmersion_sectJ (An.projCpt K n) σ hσ
  have := (An.projCpt K n).isOpenImmersion_j
  exact IsClosedImmersion.of_comp σ (An.projCpt K n).j

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Ew2 =====
section

/-!
# S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`

`K` algebraically closed, `K₂` a sheaf on `A¹ = An K 1` with free stalks at closed points, `R` a sheaf on
`Spec K` with finite stalk `M`. `M ↦ H²_c(A¹, M_{A¹} ⊗ K₂)` is right exact and `Λ`-linear (S4-EtH2-C's
`CohFun.toHcFun`, `H³_c(A¹, -) = 0` from `Top5.H_gt_two_of_P1`), so `Ew.card_le_ew` bounds it by
`M ⊗ H²_c(A¹, Λ ⊗ K₂)`; `R` is the constant sheaf on its stalk (`ffSpec`).

* `an1_h3`, `cT`, `hc2T`; `specConstIso`;
* **`card_hc2_pullTens_le`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtPBC

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `M ↦ M_{A¹} ⊗ K₂`. -/
abbrev cT (K2 : EtSh Λ (An K 1)) : ModuleCat.{0} Λ ⥤ EtSh Λ (An K 1) :=
  constantSheaf (An K 1).smallEtaleTopology (ModuleCat.{0} Λ) ⋙ tensorRight K2

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Sfr =====
section

/-!
# S4-MomentB, item 5(b) link: Schur over `O` from Schur over `E`, and coinvariants over `O/λ^k`

* `schur_of_injective`: if `R → K` is injective (in the application `O_λ → E_λ`) and every
  `K`-matrix commuting with the image of `G ≤ GL n R` is a scalar, then every `R`-matrix
  commuting with `G` is an `R`-scalar (the scalar is a diagonal entry).
* `coinvKer_restrict`: for a surjection `R → S` (in the application `O → O/λ^k`) and a
  representation `τ` over `S` whose action is also `R`-linear (`τR`, same maps), the
  coinvariant kernels agree as `R`-submodules.
* `coinvResEquiv`: hence `Coinvariants τR ≃ₗ[R] Coinvariants τ` (the latter viewed over `R`
  through `restrictScalars`), and `length_coinv_res`: the `R`-length of `Coinvariants τR`
  equals the `S`-length of `Coinvariants τ`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.MomentB

open Module Matrix Representation

section Schur

end Schur

section Res

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {Γ : Type*} [Monoid Γ]
  {W : Type*} [AddCommGroup W] [Module S W] [Module R W] [IsScalarTower R S W]

theorem coinvKer_restrict (hsur : Function.Surjective (algebraMap R S))
    (τ : Representation S Γ W) (τR : Representation R Γ W) (hτ : ∀ g w, τR g w = τ g w) :
    Coinvariants.ker τR = (Coinvariants.ker τ).restrictScalars R := by
  unfold Coinvariants.ker
  rw [Submodule.restrictScalars_span R S hsur]
  congr 1
  ext x
  simp only [Set.mem_range, hτ]

/-- `Coinvariants τR ≃ₗ[R] Coinvariants τ` for `R ↠ S`. -/
noncomputable def coinvResEquiv (hsur : Function.Surjective (algebraMap R S))
    (τ : Representation S Γ W) (τR : Representation R Γ W) (hτ : ∀ g w, τR g w = τ g w) :
    Coinvariants τR ≃ₗ[R] (W ⧸ Coinvariants.ker τ) :=
  (Submodule.quotEquivOfEq _ _ (coinvKer_restrict hsur τ τR hτ)).trans
    (Submodule.Quotient.restrictScalarsEquiv R (Coinvariants.ker τ))

theorem card_coinv_res (hsur : Function.Surjective (algebraMap R S))
    (τ : Representation S Γ W) (τR : Representation R Γ W) (hτ : ∀ g w, τR g w = τ g w) :
    Nat.card (Coinvariants τR) = Nat.card (Coinvariants τ) :=
  Nat.card_congr (coinvResEquiv hsur τ τR hτ).toEquiv

end Res

end RamanujanPetersson.MomentB


end

-- ===== S4.Def_RP_MomentB_Hyp =====
section

/-!
# S4-MomentB, part 6a: S4-MomentA's headline as ONE named hypothesis

S4-MomentA (on hold before its last two files) reduces `H^m_c(A^2, G ⊗ G ⊗ Gbar ⊗ Gbar)` to
`H^(m')_c(A^4, cut (range iV) W)` with `W = Lpsi(anSum P 4) ⊗ anExt 4` (its NOTES (c), "Headline of
the unit"). This unit does not prove that step; it enters every theorem that needs it as the
explicit hypothesis `MomentAReduction`, stated for arbitrary coefficient sheaves `E` on `A^2`,
`W` on `A^4`, an arbitrary subset `Z ⊆ A^4` and arbitrary degrees, so that MomentA's final
`≃ₗ[Λ]` (in the bundled `hcMod` form: `MomentA.hcModEquiv`) is an instance of it as it stands.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] (Λ : Type) [CommRing Λ]

/-- **S4-MomentA's headline, as a hypothesis**: `H^m_c(A^2, E) ≃ₗ[Λ] H^(m')_c(A^4, cut Z W)`. -/
def MomentAReduction (E : EtSh Λ (An K 2)) (Z : Set (An K 4)) (W : EtSh Λ (An K 4))
    (m m' : ℕ) : Prop :=
  Nonempty ((An.cpt K 2).Hc Λ Set.univ E m ≃ₗ[Λ] (An.cpt K 4).Hc Λ Set.univ (cut Λ Z W) m')

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Exc =====
section

/-!
# S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence

Katz's K14 excision step (pp.33-34), re-proved (REMEDY v5) on S4-EtCompact's excision long exact
sequence `extOE / resCE / bdE` for `H^n_E(S) = H^n(E(cut S F))` (in particular `H^n_c = c.Hc`).
S4-EtCompact has no disjoint-union splitting (the old interface's P2(b)), so the step is proved in
the form the upper bound `M4 ≤ 2 (3)` uses: **sub-multiplicativity of the orders**.

* `card_le_of_exact`, `card_le_of_injective'`: orders along exact sequences of abelian groups.
* `heCongr`: `H^n_E` along an equality of sets.
* `exc_two`: for closed `Z₁, Z₂` with `H^n_E(Z₁ ∩ Z₂) = 0` and `H^(n+1)_E(Zᵢ)` finite,
  `H^(n+1)_E(Z₁ ∪ Z₂)` is finite of order `≤ |H^(n+1)_E(Z₁)| · |H^(n+1)_E(Z₂)|`.
* `exc_three`: the same for `Z₀ ∪ (Z₁ ∪ Z₂)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves

theorem card_le_of_injective' {A D : Type*} (f : A → D) (hf : Function.Injective f) [Finite D] :
    Finite A ∧ Nat.card A ≤ Nat.card D :=
  ⟨Finite.of_injective f hf, Nat.card_le_card_of_injective f hf⟩

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (F : EtSh Λ X)

/-- `H^n_E` along an equality of sets. -/
def heCongr {S T : Set X} (h : S = T) (n : ℕ) : HE E F S n ≃+ HE E F T n := by
  subst h; exact AddEquiv.refl _

/-- The open complement of a closed set. -/
abbrev complO {Z : Set X} (hZ : IsClosed Z) : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Upb =====
section

/-!
# S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis

With S4-MomentA's reduction (the hypothesis `MomentAReduction`) to `H^(n+1)_c(A^4, cut Z W)` and
`Z = Z₁ ∪ Z₂` (`Z₀ ∪ (Z₁ ∪ Z₂)` in characteristic 2) closed, the excision order bounds of
`Def_RP_MomentB_Exc` give

  `|H^m_c(A^2, E)| ≤ |H^(n+1)_c(Z₁, W)| · |H^(n+1)_c(Z₂, W)|`   (`upper_two`)

and the three-piece form (`upper_three`). With `H^4_c(Zᵢ, W) ≅ Λ(-2)` this is the length bound
`length H^4_c(A^2, E_n) ≤ 2n (3n)` that, with the lattice bound, gives `M4 ≤ 2 (3)`.

* `hcCut`: `H^n_c(X, cut S F) ≃+ H^n_c(S, F)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves

section Cut

variable {Λ : Type*} [CommRing Λ]

/-- `H^n_c(X, cut S F) ≃+ H^n_c(S, F)`. -/
def hcCut {X B : Scheme} {f : X ⟶ B} (c : Cpt f) (S : Set X) (F : EtSh Λ X) (n : ℕ) :
    c.Hc Λ Set.univ (cut Λ S F) n ≃+ c.Hc Λ S F n :=
  Hiso Λ ((c.ext Λ).mapIso (cutUnivIso (cut Λ S F))) n

end Cut

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Fq =====
section

/-!
# S4-MomentB, item 6b (B5): `|H⁴_c(A², E)| ≤ q^(2n + c)`

* `H2Bound K Λ F B`: `H²_c(A¹, F^∨ ⊗ F)` is finite, maps onto `Λ`, and has at most `|Λ| · B` elements;
* **`h2Bound_of_DT`**: `H2Bound k Λ F (q^t)` from `Ub6` (`Λ = O ⧸ 𝔪^kk`, `q = |κ_O|`);
* **`card_H4c_le_pow`**: `|Λ| = q^n` and `H2Bound K Λ F (q^t)` give `|H⁴_c(A², E)| ≤ q^(2n + 2 t (2 + q^t))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct Polynomial IsLocalRing

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.MomentA

/-- `H²_c(A¹, F^∨ ⊗ F)` is finite, maps onto `Λ`, and has at most `|Λ| · B` elements. -/
def H2Bound (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (F : EtSh Λ (A1 K)) (B : ℕ) :
    Prop :=
  Finite ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2) ∧
    ∃ fA : (A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2 →ₗ[Λ] Λ, Function.Surjective fA ∧
      Nat.card ((A1.cpt K).Hc Λ Set.univ (dualSh F ⊗ F) 2) ≤ Nat.card Λ * B

section DT

open RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtCupB
  RamanujanPetersson.EtH2C CurveCoh RamanujanPetersson.Places

end DT

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Rdx =====
section

/-!
# S4-MomentB, item 6b link: S4-MomentA's `momentIso` gives the hypothesis `MomentAReduction`

`momentIso` (S4-MomentA, file 28) identifies `H^n_c(A², G ⊗ G ⊗ Ḡ ⊗ Ḡ)` with
`H^n_c(A⁴, iV_* iV^* W)`; S4-EtCompact's `cutRangeIso` turns `iV_* iV^* W` into
`cut (range iV) W`. So the explicit hypothesis `MomentAReduction` of `Def_RP_MomentB_Hyp`, which
`upper_two` / `upper_three` use, holds for `Z = range iV`, in every degree.

* `momentA_reduction`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.MomentA

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (N e : ℕ)
  (hF : IsLisseProj Λ F) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))
  (r : ℕ) (hK : K4C Fq K Λ ψ F N e r) (hRG : FreeClosedStalks Λ (auxRbar Fq K Λ ψ F N e))
  {V : Scheme.{0}} [IsNoetherian V] (iV : V ⟶ An K 4) [IsClosedImmersion iV]
  [LocallyOfFiniteType (iV ≫ An.toSpecK K 4)] (hV1 : iV.appTop.hom (anSum K (sgnN K X) 4) = 0)
  (hV2 : iV.appTop.hom (anSum K (sgnN K (X ^ e)) 4) = 0)
  (hV : ∀ x : An K 4, IsClosed ({x} : Set (An K 4)) → x ∉ Set.range iV →
    x ∈ (An K 4).basicOpen (anSum K (sgnN K X) 4) ∨ x ∈ (An K 4).basicOpen (anSum K (sgnN K (X ^ e)) 4))

include hF hN he hpN hψ hFb hK hRG hV1 hV2 hV p hl hΛ' in
/-- **S4-MomentA's reduction in the form of the hypothesis `MomentAReduction`** (`Z = range iV`). -/
theorem momentA_reduction (n : ℕ) :
    MomentAReduction K Λ ((pull (a2Iso K).hom Λ).obj (((auxR Fq K Λ ψ F N e 1 ⊗ auxR Fq K Λ ψ F N e 1) ⊗
        auxRbar Fq K Λ ψ F N e) ⊗ auxRbar Fq K Λ ψ F N e)) (Set.range iV)
      (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4) n n :=
  ⟨(momentIso Fq K Λ ψ p l hl m hΛ' F N e hF hN he hpN hψ hFb r hK hRG iV hV1 hV2 hV n ≪≫
    hcModIso (An.cpt K 4) (cutRangeIso iV (coefW Fq K Λ ψ (sgnN K (X ^ N)) (momM K Λ F) 4)).symm
      n).toLinearEquiv⟩

end RamanujanPetersson.MomentB

end

end


