-- Prove2me | Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001
-- name    : RPLib_FX_EtCupB_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:12:58.837488+00:00
-- url     : https://prove2.me/theorems/96e5eafd-87e7-5a85-a4b0-70856deb881d
-- title:
--   Duality for the cup pairing on the affine line, library file 001
-- statement:
--   File 001 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
--   * `S4.Def_RP_EtCupB_Ret`: S4-EtCup-B, file 1: a finite representation is a retract of a restricted representation (coinduction)
--   * `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtPi1_Prof`: S4-EtPi1, O6: `π₁` and `π₁^geo` as profinite groups
--   * `S4.Def_RP_EtCupB_Coi`: S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`
--   * `S4.Def_RP_EtCupB_RowQ`: S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_14.hex_43.Def_RPLib_FX_EtCupA_002
import Definitions.hex_7f.hex_15.Def_RPLib_FX_EtCupA_005

/-!
# Duality for the cup pairing on the affine line, library file 001

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_FourierB_Sect`: S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)
* `S4.Def_RP_EtCupB_Ret`: S4-EtCup-B, file 1: a finite representation is a retract of a restricted representation (coinduction)
* `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtPi1_Prof`: S4-EtPi1, O6: `π₁` and `π₁^geo` as profinite groups
* `S4.Def_RP_EtCupB_Coi`: S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`
* `S4.Def_RP_EtCupB_RowQ`: S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

variable {A K} {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)] {S : Type}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)

/-! ## Lisse coefficients -/

/-- A lisse sheaf on `U` in the `π₁` model: a representation of `π₁(U)` with open kernel. -/
def IsLisse : Prop := IsOpen (ρ.ker : Set (Pi1 A K))

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_FourierB_Sect =====
section

/-!
# S4-FourierB, part 1: `R f_!` of a sheaf pushed forward along a section (REPLY_009 Y4)

For a compactification `c : Cpt f` of `f : X ⟶ S` and a section `σ : S ⟶ X` (`σ ≫ f = 𝟙 S`), with `c.Z` locally
of finite type over a field:
* **`extSectIso`**: `c.ext (σ_* H) ≅ (σ ≫ j ≫ i)_* H`;
* **`rshriekSectIso`**: `R^n c_!(σ_* H) ≅ R^n(𝟭) H`;
* **`rshriekSectIsoZero`**: `R^0 c_!(σ_* H) ≅ H`;
* **`isZero_rshriek_sect`**: `R^(n+1) c_!(σ_* H) = 0`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.FourierB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

/-- `R^(n+1)` of the identity functor vanishes. -/
theorem isZero_rightDerived_id_succ {C : Type*} [Category C] [Abelian C] [HasInjectiveResolutions C]
    (n : ℕ) (X : C) : IsZero (((𝟭 C).rightDerived (n + 1)).obj X) :=
  IsZero.of_iso ((injectiveResolution X).cocomplex_exactAt_succ n).isZero_homology
    ((injectiveResolution X).isoRightDerivedObj (𝟭 C) (n + 1))

end RamanujanPetersson.FourierB

end

end

-- ===== S4.Def_RP_EtCupB_Ret =====
section

/-!
# S4-EtCup-B, file 1: a finite representation is a retract of a restricted representation (coinduction)

`φ : G →* Γ` a topologically inducing homomorphism to a profinite group `Γ`. **`exists_retract`**: every
representation `ρ₀` of `G` on a finite module with open kernel is a retract (as a representation of `G`) of `ρ ∘ φ`
for a representation `ρ` of `Γ` on a finite module with open kernel.
`ρ` is the coinduced module `{f : Γ → M | f (φ g x) = ρ₀ g (f x), f (x v) = f x (v ∈ V)}`, `(γ f) x = f (x γ)`,
for an open normal `V` with `φ⁻¹ V ≤ ker ρ₀`; `i m` is supported on `φ(G) V`, `r f = f 1`.
Used with `φ = phiG : π₁(A¹_k) → π₁(R_fin, 𝔽_q(T))` (every geometric representation is a retract of an arithmetic one).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCupB

variable {G Γ : Type} [Group G] [Group Γ] (φ : G →* Γ) (V : Subgroup Γ) [V.Normal]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] (ρ₀ : Representation Λ G M)

/-- The coinduced module of level `V`. -/
def coindV : Submodule Λ (Γ → M) where
  carrier := {f | (∀ g x, f (φ g * x) = ρ₀ g (f x)) ∧ ∀ v ∈ V, ∀ x, f (x * v) = f x}
  add_mem' {a b} ha hb := ⟨fun g x => by simp only [Pi.add_apply, ha.1, hb.1, map_add],
    fun v hv x => by simp only [Pi.add_apply, ha.2 v hv, hb.2 v hv]⟩
  zero_mem' := ⟨fun g x => by simp only [Pi.zero_apply, map_zero], fun v hv x => rfl⟩
  smul_mem' c a ha := ⟨fun g x => by simp only [Pi.smul_apply, ha.1, map_smul],
    fun v hv x => by simp only [Pi.smul_apply, ha.2 v hv]⟩

theorem finite_coindV [Finite M] [Finite (Γ ⧸ V)] : Finite (coindV φ V ρ₀) := by
  refine Finite.of_injective (β := (Γ ⧸ V) → M) (fun f q => f.1 q.out) fun a b h => ?_
  refine Subtype.ext (funext fun x => ?_)
  have key : ∀ f : coindV φ V ρ₀, f.1 x = f.1 (QuotientGroup.mk x : Γ ⧸ V).out := fun f => by
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V x
    rw [hv]
    exact (f.2.2 _ v.2 x).symm
  rw [key a, key b]
  exact congrFun h _

/-- The action of `Γ` on the coinduced module by right translation. -/
def coindRep : Representation Λ Γ (coindV φ V ρ₀) where
  toFun γ :=
    { toFun f := ⟨fun x => f.1 (x * γ), fun g x => by
        change f.1 (φ g * x * γ) = ρ₀ g (f.1 (x * γ))
        rw [mul_assoc]
        exact f.2.1 g _, fun v hv x => by
        have h : x * v * γ = x * γ * (γ⁻¹ * v * γ) := by group
        change f.1 (x * v * γ) = f.1 (x * γ)
        rw [h]
        refine f.2.2 _ ?_ _
        have := ‹V.Normal›.conj_mem v hv γ⁻¹
        rwa [inv_inv] at this⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (mul_one x))
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun x => congrArg f.1 (mul_assoc x a b).symm)

theorem coindRep_apply (γ : Γ) (f : coindV φ V ρ₀) (x : Γ) : (coindRep φ V ρ₀ γ f).1 x = f.1 (x * γ) := rfl

theorem le_ker_coindRep : V ≤ (coindRep φ V ρ₀).ker := fun v hv =>
  MonoidHom.mem_ker.2 (LinearMap.ext fun f => Subtype.ext (funext fun x => f.2.2 v hv x))

open Classical in
/-- `m ↦ (φ g v ↦ ρ₀ g m)`, extended by zero off `φ(G) V`. -/
def coindFun (m : M) (x : Γ) : M := if h : ∃ g, (φ g)⁻¹ * x ∈ V then ρ₀ h.choose m else 0

variable {φ V ρ₀} in
theorem coindFun_eq (hV : ∀ g, φ g ∈ V → ρ₀ g = 1) (m : M) {x : Γ} {g : G} (hg : (φ g)⁻¹ * x ∈ V) :
    coindFun φ V ρ₀ m x = ρ₀ g m := by
  have h : ∃ g, (φ g)⁻¹ * x ∈ V := ⟨g, hg⟩
  rw [coindFun, dif_pos h]
  have h1 : φ (g⁻¹ * h.choose) ∈ V := by
    have e : φ (g⁻¹ * h.choose) = ((φ g)⁻¹ * x) * ((φ h.choose)⁻¹ * x)⁻¹ := by
      rw [map_mul, map_inv]; group
    rw [e]
    exact V.mul_mem hg (V.inv_mem h.choose_spec)
  have h2 := hV _ h1
  have h3 : ρ₀ h.choose = ρ₀ g * ρ₀ (g⁻¹ * h.choose) := by rw [← map_mul, mul_inv_cancel_left]
  rw [h3, h2, mul_one]

variable {φ V ρ₀} in
theorem coindFun_zero (m : M) {x : Γ} (hx : ¬ ∃ g, (φ g)⁻¹ * x ∈ V) : coindFun φ V ρ₀ m x = 0 := dif_neg hx

variable {φ V ρ₀} in
theorem coindFun_mem (hV : ∀ g, φ g ∈ V → ρ₀ g = 1) (m : M) : coindFun φ V ρ₀ m ∈ coindV φ V ρ₀ := by
  refine ⟨fun g x => ?_, fun v hv x => ?_⟩
  · by_cases h : ∃ a, (φ a)⁻¹ * x ∈ V
    · obtain ⟨a, ha⟩ := h
      rw [coindFun_eq hV m ha, coindFun_eq hV m (g := g * a)
        (by rw [map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; exact ha), map_mul]
      rfl
    · rw [coindFun_zero m h, map_zero, coindFun_zero]
      rintro ⟨a, ha⟩
      exact h ⟨g⁻¹ * a, by rwa [map_mul, mul_inv_rev, map_inv, inv_inv, mul_assoc]⟩
  · by_cases h : ∃ a, (φ a)⁻¹ * x ∈ V
    · obtain ⟨a, ha⟩ := h
      rw [coindFun_eq hV m ha, coindFun_eq hV m (g := a) (by rw [← mul_assoc]; exact V.mul_mem ha hv)]
    · rw [coindFun_zero m h, coindFun_zero]
      rintro ⟨a, ha⟩
      exact h ⟨a, by rw [← mul_assoc] at ha; exact (V.mul_mem_cancel_right hv).1 ha⟩

variable {φ V ρ₀} in
/-- The inclusion `M ⟶ coind`. -/
def coindI (hV : ∀ g, φ g ∈ V → ρ₀ g = 1) : M →ₗ[Λ] coindV φ V ρ₀ where
  toFun m := ⟨coindFun φ V ρ₀ m, coindFun_mem hV m⟩
  map_add' a b := Subtype.ext (funext fun x => by
    change coindFun φ V ρ₀ (a + b) x = coindFun φ V ρ₀ a x + coindFun φ V ρ₀ b x
    simp only [coindFun]
    split_ifs <;> simp)
  map_smul' c a := Subtype.ext (funext fun x => by
    change coindFun φ V ρ₀ (c • a) x = c • coindFun φ V ρ₀ a x
    simp only [coindFun]
    split_ifs <;> simp)

/-- The retraction `f ↦ f 1`. -/
def coindR : coindV φ V ρ₀ →ₗ[Λ] M where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coindR_rep (g : G) (f : coindV φ V ρ₀) :
    coindR φ V ρ₀ (coindRep φ V ρ₀ (φ g) f) = ρ₀ g (coindR φ V ρ₀ f) := by
  change f.1 (1 * φ g) = ρ₀ g (f.1 1)
  rw [← f.2.1 g 1, one_mul, mul_one]

variable {φ V ρ₀} in
theorem coindI_rep (hV : ∀ g, φ g ∈ V → ρ₀ g = 1) (g : G) (m : M) :
    coindI hV (ρ₀ g m) = coindRep φ V ρ₀ (φ g) (coindI hV m) := by
  refine Subtype.ext (funext fun x => ?_)
  change coindFun φ V ρ₀ (ρ₀ g m) x = coindFun φ V ρ₀ m (x * φ g)
  have hc : ∀ a : G, (φ (a * g))⁻¹ * (x * φ g) = (φ g)⁻¹ * ((φ a)⁻¹ * x) * φ g := fun a => by
    rw [map_mul]; group
  by_cases h : ∃ a, (φ a)⁻¹ * x ∈ V
  · obtain ⟨a, ha⟩ := h
    rw [coindFun_eq hV _ ha, coindFun_eq hV m (g := a * g) ?_, map_mul]
    · rfl
    · rw [hc]
      have := ‹V.Normal›.conj_mem _ ha (φ g)⁻¹
      rwa [inv_inv] at this
  · rw [coindFun_zero _ h, coindFun_zero]
    rintro ⟨a, ha⟩
    refine h ⟨a * g⁻¹, ?_⟩
    have e : (φ (a * g⁻¹))⁻¹ * x = φ g * ((φ a)⁻¹ * (x * φ g)) * (φ g)⁻¹ := by
      rw [map_mul, map_inv]; group
    rw [e]
    exact ‹V.Normal›.conj_mem _ ha (φ g)

variable {φ V ρ₀} in
theorem coindR_I (hV : ∀ g, φ g ∈ V → ρ₀ g = 1) (m : M) : coindR φ V ρ₀ (coindI hV m) = m := by
  change coindFun φ V ρ₀ m 1 = m
  rw [coindFun_eq hV m (g := 1) (by rw [map_one, inv_one, one_mul]; exact V.one_mem), map_one]
  rfl

/-- **Every finite representation of `G` with open kernel is a retract of the restriction along `φ` of a finite
representation of the profinite group `Γ` with open kernel** (`φ` topologically inducing). -/
theorem exists_retract [TopologicalSpace G] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    [T2Space Γ] [TotallyDisconnectedSpace Γ] (hφ : Topology.IsInducing φ) [Finite M]
    (h₀ : IsOpen (ρ₀.ker : Set G)) :
    ∃ (M₁ : Type) (_ : AddCommGroup M₁) (_ : Module Λ M₁) (_ : Finite M₁) (ρ : Representation Λ Γ M₁)
      (i : M →ₗ[Λ] M₁) (r : M₁ →ₗ[Λ] M), IsOpen (ρ.ker : Set Γ) ∧ (∀ g m, i (ρ₀ g m) = ρ (φ g) (i m)) ∧
        (∀ g x, r (ρ (φ g) x) = ρ₀ g (r x)) ∧ ∀ m, r (i m) = m := by
  obtain ⟨O, hO, hOe⟩ := hφ.isOpen_iff.1 h₀
  have h1 : (1 : Γ) ∈ O := by
    have : (1 : G) ∈ φ ⁻¹' O := by rw [hOe]; exact ρ₀.ker.one_mem
    simpa using this
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  have hV : ∀ g, φ g ∈ W.toSubgroup → ρ₀ g = 1 := fun g hg => by
    have : g ∈ φ ⁻¹' O := hW hg
    rw [hOe] at this
    exact MonoidHom.mem_ker.1 this
  have : Finite (Γ ⧸ W.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ W.isOpen'
  have : W.toSubgroup.Normal := W.isNormal'
  have := finite_coindV φ W.toSubgroup ρ₀
  exact ⟨coindV φ W.toSubgroup ρ₀, inferInstance, inferInstance, inferInstance, coindRep φ W.toSubgroup ρ₀,
    coindI hV, coindR φ W.toSubgroup ρ₀, Subgroup.isOpen_mono (le_ker_coindRep φ W.toSubgroup ρ₀) W.isOpen',
    coindI_rep hV, coindR_rep φ W.toSubgroup ρ₀, coindR_I hV⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtH2C_Loc1 =====
section

/-!
# S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
For `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`: if the generic stalk of `j_* I` has an
`II A t`-fixed vector `ŷ` over the generic germ of `s`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`.
* `stalk_pb_exists`: elements of the generic stalk of `j_*` of a pullback (stalks of `j_*` preserve pullbacks);
* `fixLift_pb`: the pullback `P = I ×_Q Λ_U` then has a fixed lift of `1`;
* **`exists_lift_of_gen`**, `exists_lift_of_gen'` (for `c : Λ_{Spec A} ⟶ j_* Q`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

omit [IsDomain A] in
/-- Stalks of `j_*` turn a pullback into a pullback of modules: existence of elements. -/
theorem stalk_pb_exists {X Y Z : EtSh Λ U} (f : X ⟶ Z) (g : Y ⟶ Z) (x : Spec (CommRingCat.of A))
    (a : stalk Λ ((push j Λ).obj X) x) (b : stalk Λ ((push j Λ).obj Y) x)
    (h : (((geomPtAt x).stalkF Λ).map ((push j Λ).map f)).hom a =
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map g)).hom b) :
    ∃ w : stalk Λ ((push j Λ).obj (pullback f g)) x,
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.fst f g))).hom w = a ∧
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.snd f g))).hom w = b := by
  have : PreservesLimitsOfSize.{0, 0} (push j Λ) := (resAdj j Λ).rightAdjoint_preservesLimits
  have h1 := ((IsPullback.of_hasPullback f g).map (push j Λ)).map ((geomPtAt x).stalkF Λ)
  have h2 := h1.map (forget (ModuleCat.{0} Λ))
  exact Types.exists_of_isPullback h2 a b h

omit [IsDomain A] in
/-- Stalks of `j_*` of a pullback: joint injectivity. -/
theorem stalk_pb_ext {X Y Z : EtSh Λ U} (f : X ⟶ Z) (g : Y ⟶ Z) (x : Spec (CommRingCat.of A))
    (w w' : stalk Λ ((push j Λ).obj (pullback f g)) x)
    (ha : (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.fst f g))).hom w =
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.fst f g))).hom w')
    (hb : (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.snd f g))).hom w =
      (((geomPtAt x).stalkF Λ).map ((push j Λ).map (pullback.snd f g))).hom w') : w = w' := by
  have : PreservesLimitsOfSize.{0, 0} (push j Λ) := (resAdj j Λ).rightAdjoint_preservesLimits
  have h1 := ((IsPullback.of_hasPullback f g).map (push j Λ)).map ((geomPtAt x).stalkF Λ)
  have h2 := h1.map (forget (ModuleCat.{0} Λ))
  exact Types.ext_of_isPullback h2 ha hb

/-- The generic `j_*`-germ of `1` is Galois fixed. -/
theorem galRep_unitPush_one (σ : Gal (GenBr.genPt A)) :
    galRep Λ ((push j Λ).obj (unitSh Λ U)) (GenBr.genPt A) σ
      ((((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))) =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A)) := by
  have e := LinearMap.congr_fun (galRep_natural Λ (ParExt.unitPush (Λ := Λ) j) (GenBr.genPt A) σ)
    (oneStalk Λ (GenBr.genPt A))
  simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at e
  exact e.symm

/-- A fixed generic vector over the generic germ of `s` gives a fixed lift of `1` on `I ×_Q Λ_U`. -/
theorem fixLift_pb {I Q : EtSh Λ U} (g : I ⟶ Q) (s : unitSh Λ U ⟶ Q)
    (y : stalk Λ ((push j Λ).obj I) (GenBr.genPt A)) (hy : y ∈ invII A t ((push j Λ).obj I))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom y =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom
        (oneStalk Λ (GenBr.genPt A))) :
    FixLift A t j (pullback.snd g s) := by
  set o := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))
  obtain ⟨w, hw1, hw2⟩ := stalk_pb_exists A j g s (GenBr.genPt A) y o (by
    rw [h1, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply])
  refine ⟨w, ?_, hw2⟩
  rw [mem_invII]
  intro σ hσ
  apply stalk_pb_ext A j g s (GenBr.genPt A)
  · have e := LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map (pullback.fst g s)) (GenBr.genPt A) σ) w
    simp only [LinearMap.comp_apply] at e
    rw [e, hw1]
    exact (mem_invII A t _ y).1 hy σ hσ
  · have e := LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map (pullback.snd g s)) (GenBr.genPt A) σ) w
    simp only [LinearMap.comp_apply] at e
    rw [e, hw2]
    exact galRep_unitPush_one A j σ

variable [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

include k ht in
/-- **LOC1.** One `II A t`-fixed generic lift `ŷ` of the generic germ of `s` makes the germ of `s` at `t̄` lift
through `(j_* I)_t̄ → (j_* Q)_t̄`. -/
theorem exists_lift_of_gen (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (s : unitSh Λ U ⟶ S.X₃) (y : stalk Λ ((push j Λ).obj S.X₂) (GenBr.genPt A))
    (hy : y ∈ invII A t ((push j Λ).obj S.X₂))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom
        (oneStalk Λ (GenBr.genPt A))) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom (oneStalk Λ t) := by
  have hpb := pb_shortExact hS s
  have hP : IsLisse Λ (pullback S.g s) := isLisse_of_ext hG hpb
  obtain ⟨w', hw', h1'⟩ := fixLift_pb A t j S.g s y hy h1
  obtain ⟨y, hy⟩ := exists_lift_of_inv k A t ht j hP (isLisse_unitSh (Λ := Λ) (X := U)) (pullback.snd S.g s)
    ((((geomPtAt t).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ t)) w' hw' (h1'.trans (by
      rw [spInv_natural, spInv_oneStalk]))
  refine ⟨(((geomPtAt t).stalkF Λ).map ((push j Λ).map (pullback.fst S.g s))).hom y, ?_⟩
  have e : (push j Λ).map (pullback.fst S.g s) ≫ (push j Λ).map S.g =
      (push j Λ).map (pullback.snd S.g s) ≫ (push j Λ).map s := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  have e2 := congrArg (fun φ => (((geomPtAt t).stalkF Λ).map φ).hom y) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at e2 ⊢
  rw [e2, hy]

include k ht in
/-- **LOC1** for any `c : Λ_{Spec A} ⟶ j_* Q`. -/
theorem exists_lift_of_gen' (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (c : unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃)
    (y : stalk Λ ((push j Λ).obj S.X₂) (GenBr.genPt A)) (hy : y ∈ invII A t ((push j Λ).obj S.X₂))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map c).hom (oneStalk Λ (GenBr.genPt A))) :
    ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
      (((geomPtAt t).stalkF Λ).map c).hom (oneStalk Λ t) := by
  have hc : ParExt.unitPush j ≫ (push j Λ).map ((resUnitIsoOf (Λ := Λ) j).inv ≫
      ((resAdj j Λ).homEquiv _ _).symm c) = c := by
    rw [ParExt.unitPush, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc,
      ← (resAdj j Λ).homEquiv_unit, Equiv.apply_symm_apply]
  rw [← hc] at h1 ⊢
  exact exists_lift_of_gen k A t ht j S hS hG _ y hy h1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_PhiB =====
section

/-!
# S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart

* `cocOf`: for `f : M₁ ↪ M₂` equivariant and `y ∈ M₂` with `σy - y ∈ f(M₁)`, the cocycle `σ ↦ f⁻¹(σy - y)` on `Γ`
  (`cocOf_mem_Z1`: locally constant once `y` has an open stabiliser), `cocOf_sub`, `fixed_of_cob`;
* `stalk_push_inj/_exact/_surj`: the generic stalk of `j_*` of a short exact sequence on `U` is short exact;
* **`exists_phiB`**: on a chart `(A, t)`, for `Γ ⊇ II A t`, a map `Φ : Hom(Λ, j_* Q) → H¹(Γ, (j_* G)_η̄)` with
  `Φ c = Φ c' → (c - c')_t̄ (1)` lifts through `(j_* I)_t̄` (LOC1, `exists_lift_of_gen'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Coc

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G]
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
  (ρ₁ : Representation Λ G M₁) (ρ₂ : Representation Λ G M₂) (Γ : Subgroup G)
  (f : M₁ →ₗ[Λ] M₂) (hf : Function.Injective f)

/-- `σ ↦ f⁻¹(σ y - y)`. -/
def cocOf (y : M₂) (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (σ : Γ) : M₁ :=
  (LinearEquiv.ofInjective f hf).symm ⟨_, hy σ⟩

theorem f_cocOf (y : M₂) (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (σ : Γ) :
    f (cocOf ρ₂ Γ f hf y hy σ) = ρ₂ σ y - y := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨_, hy σ⟩)
  rwa [LinearEquiv.ofInjective_apply] at this

theorem cocOf_mem_Z1 [TopologicalSpace G] [IsTopologicalGroup G] (hequiv : ∀ (g : G) (m : M₁), f (ρ₁ g m) = ρ₂ g (f m)) (y : M₂)
    (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hHy : ∀ h ∈ H, ρ₂ h y = y) : cocOf ρ₂ Γ f hf y hy ∈ Z1 ρ₁ Γ := by
  rw [mem_Z1]
  refine ⟨?_, fun g h => hf ?_⟩
  · have hW : IsOpen ((H.comap Γ.subtype : Subgroup Γ) : Set Γ) := hH.preimage continuous_subtype_val
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h1 : ((H.comap Γ.subtype : Subgroup Γ) : Set Γ) ∈ 𝓝 (1 : Γ) := hW.mem_nhds (Subgroup.one_mem _)
    have h2 : Filter.Tendsto (fun x : Γ => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
      have := (continuous_const_mul g⁻¹).tendsto g
      rwa [inv_mul_cancel] at this
    filter_upwards [h2 h1] with x hx
    apply hf
    rw [f_cocOf, f_cocOf]
    have e : (x : G) = (g : G) * ((g⁻¹ * x : Γ) : G) := by simp
    have hx' : ((g⁻¹ * x : Γ) : G) ∈ H := hx
    rw [e, map_mul, Module.End.mul_apply, hHy _ hx']
  · rw [map_add, hequiv, f_cocOf, f_cocOf, f_cocOf, Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
    abel

theorem cocOf_sub (y y' : M₂) (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f)
    (hy' : ∀ σ : Γ, ρ₂ σ y' - y' ∈ LinearMap.range f)
    (hyy : ∀ σ : Γ, ρ₂ σ (y - y') - (y - y') ∈ LinearMap.range f) :
    cocOf ρ₂ Γ f hf (y - y') hyy = cocOf ρ₂ Γ f hf y hy - cocOf ρ₂ Γ f hf y' hy' := by
  funext σ
  apply hf
  rw [Pi.sub_apply, map_sub, f_cocOf, f_cocOf, f_cocOf, map_sub]
  abel

theorem fixed_of_cob (hequiv : ∀ (g : G) (m : M₁), f (ρ₁ g m) = ρ₂ g (f m)) (y : M₂)
    (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (m : M₁)
    (hm : ∀ σ : Γ, cocOf ρ₂ Γ f hf y hy σ = ρ₁ σ m - m) (σ : Γ) : ρ₂ σ (y - f m) = y - f m := by
  have e := congrArg f (hm σ)
  rw [f_cocOf, map_sub, hequiv] at e
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 e

end Coc

section Gen

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y) (x : X)
  (hx : j u0 = x) {S : ShortComplex (EtSh Λ Y)} (hS : S.ShortExact)
include hx hS

theorem stalk_push_inj :
    Function.Injective (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.f)).hom := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).mono_f
  have hi : Function.Injective (((geomPtAt u0).stalkF Λ).map S.f).hom := (ModuleCat.mono_iff_injective _).1 h
  intro a b hab
  apply (pushGenIso j u0 S.X₁).toLinearEquiv.injective
  apply hi
  have e1 := pushGenIso_natural_apply j u0 S.f a
  have e2 := pushGenIso_natural_apply j u0 S.f b
  change (((geomPtAt u0).stalkF Λ).map S.f).hom ((pushGenIso j u0 S.X₁).hom.hom a) =
    (((geomPtAt u0).stalkF Λ).map S.f).hom ((pushGenIso j u0 S.X₁).hom.hom b)
  rw [← e1, ← e2, hab]

theorem stalk_push_exact (y : stalk Λ ((push j Λ).obj S.X₂) x)
    (hy : (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.g)).hom y = 0) :
    ∃ m, (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.f)).hom m = y := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).exact
  rw [ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨m, hm⟩ := h ((pushGenIso j u0 S.X₂).hom.hom y) (by
    change (((geomPtAt u0).stalkF Λ).map S.g).hom ((pushGenIso j u0 S.X₂).hom.hom y) = 0
    rw [← pushGenIso_natural_apply, hy, map_zero])
  refine ⟨(pushGenIso j u0 S.X₁).inv.hom m, (pushGenIso j u0 S.X₂).toLinearEquiv.injective ?_⟩
  change (pushGenIso j u0 S.X₂).hom.hom _ = (pushGenIso j u0 S.X₂).hom.hom y
  rw [pushGenIso_natural_apply]
  change (((geomPtAt u0).stalkF Λ).map S.f).hom m = _ at hm
  rw [← hm]
  congr 1
  exact congrArg (fun φ => ModuleCat.Hom.hom φ m) (pushGenIso j u0 S.X₁).inv_hom_id

theorem stalk_push_surj :
    Function.Surjective (((geomPtAt x).stalkF Λ).map ((push j Λ).map S.g)).hom := by
  subst hx
  have h := (hS.map_of_exact ((geomPtAt u0).stalkF Λ)).epi_g
  have hs : Function.Surjective (((geomPtAt u0).stalkF Λ).map S.g).hom := (ModuleCat.epi_iff_surjective _).1 h
  intro q
  obtain ⟨y, hy⟩ := hs ((pushGenIso j u0 S.X₃).hom.hom q)
  refine ⟨(pushGenIso j u0 S.X₂).inv.hom y, (pushGenIso j u0 S.X₃).toLinearEquiv.injective ?_⟩
  change (pushGenIso j u0 S.X₃).hom.hom _ = (pushGenIso j u0 S.X₃).hom.hom q
  rw [pushGenIso_natural_apply, ← hy]
  congr 1
  exact congrArg (fun φ => ModuleCat.Hom.hom φ y) (pushGenIso j u0 S.X₂).inv_hom_id

end Gen

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

include k ht in
/-- **FL (d)** on a chart: for any `Γ ⊇ II A t`, a map `Φ` to `H¹(Γ, (j_* G)_η̄)` whose fibres consist of
sections with liftable difference germs at `t̄`. -/
theorem exists_phiB (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (Γ : Subgroup (Gal (GenBr.genPt A))) (hΓ : II A t ≤ Γ) :
    ∃ Φ : (unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃) →
        H1 (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ,
      ∀ c c', Φ c = Φ c' → ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
        (((geomPtAt t).stalkF Λ).map (c - c')).hom (oneStalk Λ t) := by
  obtain ⟨u0, hu0⟩ : GenBr.genPt A ∈ Set.range j :=
    GenTr.genPt_mem A _ j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  set f := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.f)).hom
  set g := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom
  have hf : Function.Injective f := stalk_push_inj j u0 _ hu0 hS
  have hex : ∀ y, g y = 0 → ∃ m, f m = y := stalk_push_exact j u0 _ hu0 hS
  have hsurj : Function.Surjective g := stalk_push_surj j u0 _ hu0 hS
  have hequiv : ∀ (σ : Gal (GenBr.genPt A)) (m : stalk Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)),
      f (galRep Λ _ (GenBr.genPt A) σ m) = galRep Λ _ (GenBr.genPt A) σ (f m) := fun σ m =>
    LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map S.f) (GenBr.genPt A) σ) m
  have hequiv2 : ∀ (σ : Gal (GenBr.genPt A)) (m : stalk Λ ((push j Λ).obj S.X₂) (GenBr.genPt A)),
      g (galRep Λ _ (GenBr.genPt A) σ m) = galRep Λ _ (GenBr.genPt A) σ (g m) := fun σ m =>
    LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map S.g) (GenBr.genPt A) σ) m
  have hgf : ∀ m, g (f m) = 0 := fun m => by
    change (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.f) ≫
      ((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom m = 0
    rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero, Functor.map_zero]
    rfl
  -- the generic germ of `c` and a chosen lift
  let q : (unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃) → stalk Λ ((push j Λ).obj S.X₃) (GenBr.genPt A) :=
    fun c => (((geomPtAt (GenBr.genPt A)).stalkF Λ).map c).hom (oneStalk Λ (GenBr.genPt A))
  have hq : ∀ c (σ : Gal (GenBr.genPt A)), galRep Λ _ (GenBr.genPt A) σ (q c) = q c := fun c σ => by
    have e := LinearMap.congr_fun (galRep_natural Λ c (GenBr.genPt A) σ) (oneStalk Λ (GenBr.genPt A))
    simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at e
    exact e.symm
  choose yh hyh using fun c => hsurj (q c)
  have hrange : ∀ c (σ : Γ), galRep Λ _ (GenBr.genPt A) σ (yh c) - yh c ∈ LinearMap.range f := fun c σ => by
    obtain ⟨m, hm⟩ := hex (galRep Λ _ (GenBr.genPt A) σ (yh c) - yh c) (by rw [map_sub, hequiv2, hyh, hq, sub_self])
    exact ⟨m, hm⟩
  have hZ : ∀ c, cocOf (galRep Λ _ (GenBr.genPt A)) Γ f hf (yh c) (hrange c) ∈
      Z1 (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ := fun c => by
    obtain ⟨H, hH, hHy⟩ := exists_open_fix Λ _ (GenBr.genPt A) (yh c)
    exact cocOf_mem_Z1 _ _ _ f hf hequiv _ _ H hH hHy
  refine ⟨fun c => H1.mk (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ ⟨_, hZ c⟩,
    fun c c' hcc => ?_⟩
  have hd := (Submodule.Quotient.eq _).1 hcc
  obtain ⟨-, m, hm0⟩ := (mem_B1 _ _ _).1 hd
  have hyy : ∀ σ : Γ, galRep Λ _ (GenBr.genPt A) σ (yh c - yh c') - (yh c - yh c') ∈ LinearMap.range f := fun σ => by
    rw [map_sub, sub_sub_sub_comm]
    exact Submodule.sub_mem _ (hrange c σ) (hrange c' σ)
  have hm : ∀ σ : Γ, cocOf (galRep Λ _ (GenBr.genPt A)) Γ f hf (yh c - yh c') hyy σ =
      galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A) σ m - m := fun σ => by
    rw [cocOf_sub _ _ f hf _ _ (hrange c) (hrange c') hyy]
    exact hm0 σ
  have hfix := fixed_of_cob _ _ _ f hf hequiv _ hyy m hm
  refine exists_lift_of_gen' k A t ht j S hS hG (c - c') (yh c - yh c' - f m) ?_ ?_
  · rw [mem_invII]
    intro σ hσ
    exact hfix ⟨σ, hΓ hσ⟩
  · change g (yh c - yh c' - f m) = _
    rw [map_sub, map_sub, hyh, hyh, hgf, sub_zero, Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_KAr =====
section

/-!
# S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`

For the cone complex of `S4-PD` (`cx1 (c, b) = (c|_{Γ ⊓ I s} - d b_s)_s`, `H2K = Π_s Z¹(Γ ⊓ I s) / range cx1`):
* `bdB`: the coboundaries `Π_s B¹(Γ ⊓ I s)`; `H1K := Π_s Z¹(Γ ⊓ I s) / bdB` (local `H¹`'s);
* `resK : Z¹(Γ) → H1K`, with kernel the parabolic cocycles (`ker_resK`);
* **`card_H1K`**: `Nat.card H1K = Nat.card H2K * Nat.card (H¹ / H¹_par)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- `b ↦ (d b_s)_s`. -/
def cobAll : (S → M) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearMap.pi fun s => cob ρ hρ (Γ ⊓ I s) ∘ₗ LinearMap.proj s

/-- `Π_s B¹(Γ ⊓ I s)`. -/
def bdB : Submodule k ((s : S) → Z1 ρ (Γ ⊓ I s)) := LinearMap.range (cobAll ρ Γ I hρ)

/-- `H¹_K := Π_s Z¹(Γ ⊓ I s) / Π_s B¹(Γ ⊓ I s)`. -/
abbrev H1K : Type := ((s : S) → Z1 ρ (Γ ⊓ I s)) ⧸ bdB ρ Γ I hρ

/-- Restriction of a global cocycle to all boundary groups. -/
def resAll : Z1 ρ Γ →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) := LinearMap.pi fun s => res ρ Γ inf_le_left

/-- `Z¹(Γ) → H1K`. -/
def resK : Z1 ρ Γ →ₗ[k] H1K ρ Γ I hρ := (bdB ρ Γ I hρ).mkQ ∘ₗ resAll ρ Γ I

theorem cx1_eq (p : Z1 ρ Γ × (S → M)) :
    cx1 ρ Γ I hρ p = resAll ρ Γ I p.1 - cobAll ρ Γ I hρ p.2 := by
  funext s
  rfl

theorem range_cx1 :
    LinearMap.range (cx1 ρ Γ I hρ) = bdB ρ Γ I hρ ⊔ LinearMap.range (resAll ρ Γ I) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    rw [cx1_eq, Submodule.mem_sup]
    refine ⟨cobAll ρ Γ I hρ (-p.2), ⟨-p.2, rfl⟩, resAll ρ Γ I p.1, ⟨p.1, rfl⟩, ?_⟩
    rw [map_neg]
    abel
  · refine sup_le ?_ ?_
    · rintro _ ⟨b, rfl⟩
      refine ⟨(0, -b), ?_⟩
      rw [cx1_eq, map_zero, map_neg, zero_sub, neg_neg]
    · rintro _ ⟨c, rfl⟩
      refine ⟨(c, 0), ?_⟩
      rw [cx1_eq, map_zero, sub_zero]

theorem map_range_cx1 :
    (LinearMap.range (cx1 ρ Γ I hρ)).map (bdB ρ Γ I hρ).mkQ = LinearMap.range (resK ρ Γ I hρ) := by
  rw [range_cx1, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, resK, LinearMap.range_comp]

theorem bdB_le : bdB ρ Γ I hρ ≤ LinearMap.range (cx1 ρ Γ I hρ) := by
  rw [range_cx1]
  exact le_sup_left

/-- `H2K ≃ H1K / range resK`. -/
def h2KEquiv : H2K ρ Γ I hρ ≃ₗ[k] H1K ρ Γ I hρ ⧸ LinearMap.range (resK ρ Γ I hρ) :=
  ((Submodule.quotientQuotientEquivQuotient _ _ (bdB_le ρ Γ I hρ)).symm).trans
    (Submodule.quotEquivOfEq _ _ (map_range_cx1 ρ Γ I hρ))

theorem mem_Z1par_iff (c : Γ → M) : c ∈ Z1par ρ Γ I ↔
    c ∈ Z1 ρ Γ ∧ ∀ s : S, ∃ b : M, ∀ g : Γ, (g : G) ∈ I s → c g = ρ g b - b := Iff.rfl

theorem mem_ker_resK (c : Z1 ρ Γ) :
    c ∈ LinearMap.ker (resK ρ Γ I hρ) ↔ (c : Γ → M) ∈ Z1par ρ Γ I := by
  rw [LinearMap.mem_ker, resK, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_Z1par_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨c.2, fun s => ⟨b s, fun g hg => ?_⟩⟩
    have h := congrArg (fun z : (s : S) → Z1 ρ (Γ ⊓ I s) =>
      ((z s : Z1 ρ (Γ ⊓ I s)) : (Γ ⊓ I s : Subgroup G) → M) ⟨g.1, Subgroup.mem_inf.2 ⟨g.2, hg⟩⟩) hb
    exact h.symm
  · rintro ⟨-, hc⟩
    choose b hb using hc
    refine ⟨b, funext fun s => Subtype.ext (funext fun g => ?_)⟩
    exact (hb s ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ (Subgroup.mem_inf.1 g.2).2).symm

theorem ker_resK : LinearMap.ker (resK ρ Γ I hρ) = (Z1par ρ Γ I).comap (Z1 ρ Γ).subtype := by
  ext c
  exact (mem_ker_resK ρ Γ I hρ c).trans Iff.rfl

theorem B1_le_Z1par : (B1 ρ Γ).comap (Z1 ρ Γ).subtype ≤ (Z1par ρ Γ I).comap (Z1 ρ Γ).subtype := by
  intro c hc
  rw [Submodule.mem_comap, mem_B1] at hc
  obtain ⟨hc, m, hm⟩ := hc
  rw [Submodule.mem_comap, mem_Z1par_iff]
  exact ⟨hc, fun _ => ⟨m, fun g _ => hm g⟩⟩

/-- `H¹ / H¹_par ≃ range resK`. -/
def h1QuotEquiv : (H1 ρ Γ ⧸ H1par ρ Γ I) ≃ₗ[k] LinearMap.range (resK ρ Γ I hρ) :=
  (Submodule.quotientQuotientEquivQuotient _ _ (B1_le_Z1par ρ Γ I)).trans
    ((Submodule.quotEquivOfEq _ _ (ker_resK ρ Γ I hρ).symm).trans (resK ρ Γ I hρ).quotKerEquivRange)

/-- **K arithmetic**: `|H1K| = |H2K| · |H¹ / H¹_par|`. -/
theorem card_H1K :
    Nat.card (H1K ρ Γ I hρ) = Nat.card (H2K ρ Γ I hρ) * Nat.card (H1 ρ Γ ⧸ H1par ρ Γ I) := by
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range (resK ρ Γ I hρ)), mul_comm,
    Nat.card_congr (h2KEquiv ρ Γ I hρ).toEquiv, Nat.card_congr (h1QuotEquiv ρ Γ I hρ).toEquiv]

end

end RamanujanPetersson.EtH2C


end

-- ===== S4.Def_RP_EtH2C_TrG =====
section

/-!
# S4-EtH2-C FL (e), generic part: transporting degree-1 classes

* `exists_inj_H1`: a cocycle transport `c ↦ c'` with `c' ∘ φ = T ∘ c` (`T` a linear equivalence intertwining `ρ₁`
  and `ρ₂ ∘ φ`) gives an injective map `H¹(Γ₁, M₁) → H¹(Γ₂, M₂)`;
* `exists_z1_of_equiv`: such a transport along a group isomorphism `e : Γ₁ ≃* Γ₂` with continuous inverse;
* `exists_inj_H1K`: `H¹(Γ ⊓ I s₀, M) ↪ H¹_K` when the boundary index type is `{s₀}`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Tr

variable {k : Type} [CommRing k] {G₁ G₂ : Type} [Group G₁] [Group G₂] [TopologicalSpace G₁]
  [TopologicalSpace G₂] {M₁ M₂ : Type} [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
  (ρ₁ : Representation k G₁ M₁) (ρ₂ : Representation k G₂ M₂) (Γ₁ : Subgroup G₁) (Γ₂ : Subgroup G₂)

/-- A cocycle transport with `c' ∘ φ = T ∘ c` gives an injective map on `H¹`. -/
theorem exists_inj_H1 (φ : Γ₁ → Γ₂) (T : M₁ ≃ₗ[k] M₂)
    (hT : ∀ (σ : Γ₁) (m : M₁), T (ρ₁ σ m) = ρ₂ (φ σ) (T m))
    (hex : ∀ c ∈ Z1 ρ₁ Γ₁, ∃ c' ∈ Z1 ρ₂ Γ₂, ∀ σ, c' (φ σ) = T (c σ)) :
    ∃ F : H1 ρ₁ Γ₁ → H1 ρ₂ Γ₂, Function.Injective F := by
  choose c' hc' hcc' using fun c : Z1 ρ₁ Γ₁ => hex c c.2
  have hs : Function.Surjective (H1.mk ρ₁ Γ₁) := Submodule.mkQ_surjective _
  refine ⟨fun x => H1.mk ρ₂ Γ₂ ⟨c' (Function.surjInv hs x), hc' (Function.surjInv hs x)⟩, fun x y hxy => ?_⟩
  rw [← Function.surjInv_eq hs x, ← Function.surjInv_eq hs y]
  set a := Function.surjInv hs x
  set b := Function.surjInv hs y
  have hd := (Submodule.Quotient.eq _).1 hxy
  obtain ⟨-, m, hm⟩ := (mem_B1 _ _ _).1 hd
  apply (Submodule.Quotient.eq _).2
  show ((a - b : Z1 ρ₁ Γ₁) : Γ₁ → M₁) ∈ B1 ρ₁ Γ₁
  refine (mem_B1 _ _ _).2 ⟨(a - b).2, T.symm m, fun σ => T.injective ?_⟩
  have h1 : c' a (φ σ) - c' b (φ σ) = ρ₂ (φ σ) m - m := hm (φ σ)
  rw [hcc', hcc'] at h1
  rw [map_sub, hT, LinearEquiv.apply_symm_apply, ← h1, Submodule.coe_sub, Pi.sub_apply, map_sub]

/-- Transport of cocycles along `e : Γ₁ ≃* Γ₂` (continuous inverse) and an intertwining `T`. -/
theorem exists_z1_of_equiv (e : Γ₁ ≃* Γ₂) (he : Continuous e.symm) (T : M₁ ≃ₗ[k] M₂)
    (hT : ∀ (σ : Γ₁) (m : M₁), T (ρ₁ σ m) = ρ₂ (e σ) (T m)) :
    ∀ c ∈ Z1 ρ₁ Γ₁, ∃ c' ∈ Z1 ρ₂ Γ₂, ∀ σ, c' (e σ) = T (c σ) := by
  intro c hc
  rw [mem_Z1] at hc
  refine ⟨fun τ => T (c (e.symm τ)), (mem_Z1 _ _ _).2 ⟨?_, fun g h => ?_⟩, fun σ => by simp⟩
  · exact (hc.1.comp_continuous he).comp T
  · rw [map_mul, hc.2, map_add, hT, MulEquiv.apply_symm_apply]

end Tr

section K

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- With one boundary point `s₀`, `H¹(Γ ⊓ I s₀, M)` injects into `H¹_K`. -/
theorem exists_inj_H1K (s₀ : S) (hS : ∀ s, s = s₀) :
    ∃ F : H1 ρ (Γ ⊓ I s₀) → H1K ρ Γ I hρ, Function.Injective F := by
  have hle : ∀ s, Γ ⊓ I s ≤ Γ ⊓ I s₀ := fun s => le_of_eq (by rw [hS s])
  let R : Z1 ρ (Γ ⊓ I s₀) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
    LinearMap.pi fun s => res ρ (Γ ⊓ I s₀) (hle s)
  have hs : Function.Surjective (H1.mk ρ (Γ ⊓ I s₀)) := Submodule.mkQ_surjective _
  refine ⟨fun x => Submodule.Quotient.mk (R (Function.surjInv hs x)), fun x y hxy => ?_⟩
  rw [← Function.surjInv_eq hs x, ← Function.surjInv_eq hs y]
  set a := Function.surjInv hs x
  set b := Function.surjInv hs y
  have hd := (Submodule.Quotient.eq _).1 hxy
  rw [← map_sub] at hd
  obtain ⟨m, hm⟩ := hd
  apply (Submodule.Quotient.eq _).2
  show ((a - b : Z1 ρ (Γ ⊓ I s₀)) : (Γ ⊓ I s₀ : Subgroup G) → M) ∈ B1 ρ (Γ ⊓ I s₀)
  refine (mem_B1 _ _ _).2 ⟨(a - b).2, m s₀, fun σ => ?_⟩
  have h1 := congrArg (fun f : ((s : S) → Z1 ρ (Γ ⊓ I s)) => ((f s₀ : Z1 ρ (Γ ⊓ I s₀)) :
    (Γ ⊓ I s₀ : Subgroup G) → M) σ) hm
  simp only [cobAll, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, cob_apply, R,
    res_apply] at h1
  simpa using h1.symm

end K

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfT =====
section

/-!
# S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`

* `continuous_of_intertwine`: a homomorphism of Krull Galois groups intertwined by an injective ring map
  `e (φ σ x) = σ (e x)` is continuous;
* **`psiInf`** `= genToPi1 ∘ θ∞ : Gal(η̄, ∞-chart) →* π₁(A¹)` and **`continuous_psiInf`**;
* **`isClosed_II`**: the stabiliser `II A t` of `PP A t` is closed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift Polynomial

section Gen

/-- A homomorphism of Krull Galois groups intertwined by an injective ring map is continuous. -/
theorem continuous_of_intertwine {F1 Ω1 F2 Ω2 : Type*} [Field F1] [Field Ω1] [Algebra F1 Ω1]
    [Algebra.IsIntegral F1 Ω1] [Field F2] [Field Ω2] [Algebra F2 Ω2] (φ : (Ω1 ≃ₐ[F1] Ω1) →* (Ω2 ≃ₐ[F2] Ω2))
    (e : Ω2 →+* Ω1) (he : Function.Injective e) (hφ : ∀ σ x, e (φ σ x) = σ (e x)) : Continuous φ := by
  refine continuous_of_continuousAt_one φ ?_
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F2 Ω2 U).1 hU
  let b := Module.finBasis F2 E
  let S : Set Ω1 := Set.range (fun i => e (b i : Ω2))
  have : Finite S := Set.finite_range _
  have : FiniteDimensional F1 (IntermediateField.adjoin F1 S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hO : IsOpen ((IntermediateField.adjoin F1 S).fixingSubgroup : Set (Ω1 ≃ₐ[F1] Ω1)) :=
    IntermediateField.fixingSubgroup_isOpen _
  refine Filter.mem_of_superset (hO.mem_nhds (Subgroup.one_mem _)) fun σ hσ => hEU ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  have hb : ∀ i, φ σ (b i : Ω2) = b i := fun i => he (by
    rw [hφ]
    exact hσ _ (IntermediateField.subset_adjoin F1 S ⟨i, rfl⟩))
  intro w hw
  have hw' : w = ((⟨w, hw⟩ : E) : Ω2) := rfl
  rw [hw', ← b.sum_repr ⟨w, hw⟩]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

end Gen

section II

end II

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- `ψ∞ = genToPi1 ∘ θ∞ : Gal(η̄, ∞-chart) →* π₁(A¹)`. -/
def psiInf : Gal (GenBr.genPt k[X]) →* Pi1 k[X] FK :=
  (GenBr.genToPi1 k[X] FK).comp (EtH2W.thInf k).toMonoidHom

theorem psiInf_apply (σ : Gal (GenBr.genPt k[X])) :
    psiInf k FK σ = GenBr.genToPi1 k[X] FK (EtH2W.thInf k σ) := rfl

/-- **`ψ∞` is continuous.** -/
theorem continuous_psiInf : Continuous (psiInf k FK) := by
  refine continuous_of_intertwine (psiInf k FK)
    (((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm.toRingHom).comp (GenBr.genEmb k[X] FK))
    ((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm.injective.comp (GenBr.genEmb k[X] FK).injective)
    fun σ x => ?_
  show (GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm (GenBr.genEmb k[X] FK (GenBr.genToPi1 k[X] FK
      (EtH2W.thInf k σ) x)) = σ ((GenFld.sepP1 (chartA1 k) (P1.infPt k)).symm (GenBr.genEmb k[X] FK x))
  rw [GenBr.genEmb_genToPi1, GenFld.thetaP1_apply, RingEquiv.symm_apply_apply]

end Psi

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrB =====
section

/-!
# S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base

`B` etale over `A` (domains, `A → B` injective), `v` a point of `Spec B` with trivial residue extension.
* `continuous_phi`: `phi : Gal(η̄_B) →* Gal(η̄_A)` is continuous;
* `GamB := (stabQ A QA).comap phi ⊇ II B v` (`II_le_GamB`), `phiE : GamB ≃* stabQ A QA`, continuous inverse;
* **`exists_inj_chart`**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stabQ A QA, (j* G')_η̄)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem continuous_phi : Continuous (phi A B hAB) :=
  continuous_of_intertwine (phi A B hAB) (IPro.TT A B hAB).toRingHom (IPro.TT A B hAB).injective
    fun σ x => by
      show IPro.TT A B hAB (phi A B hAB σ x) = σ (IPro.TT A B hAB x)
      rw [IPro.phi_apply, RingEquiv.apply_symm_apply]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem map_II_psiInf :
    (GenPt.II k[X] (tInf k)).map (psiInf k FK) = inertP1 FK (chartA1 k) (P1.infPt k) := by
  rw [← map_II_eq_inertP1 FK (chartA1 k) (P1.infPt k) (P1.isClosed_infPt k), Subgroup.map_map]
  rfl

/-- `ψ∞` restricted to `II`, onto `I∞`. -/
def psiII : GenPt.II k[X] (tInf k) →* inertP1 FK (chartA1 k) (P1.infPt k) :=
  ((psiInf k FK).comp (GenPt.II k[X] (tInf k)).subtype).codRestrict _ fun σ => by
    rw [← map_II_psiInf k FK]
    exact Subgroup.mem_map_of_mem _ σ.2

theorem coe_psiII (σ : GenPt.II k[X] (tInf k)) :
    (psiII k FK σ : Pi1 k[X] FK) = psiInf k FK σ := rfl

end Psi

section Tame

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem PP_tInf_comap :
    (GenPt.PP k[X] (tInf k)).comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) =
      (tInf k).asIdeal := by
  ext a
  rw [Ideal.mem_comap, ← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]

variable (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **Generic-stalk step**: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)`. -/
theorem exists_inj_gen {Λ : Type} [CommRing Λ] (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    ∃ F : H1 (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X]))
        (GenPt.II k[X] (tInf k)) →
      H1 ((EssSurj.fibRep k[X] FK G hG).comp (psiInf k FK)) (GenPt.II k[X] (tInf k)),
      Function.Injective F := by
  have : Nonempty (Spec (CommRingCat.of k[X])) := ⟨GenBr.genPt _⟩
  let T := (GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).toLinearEquiv
  have hT : ∀ (σ : GenPt.II k[X] (tInf k)) m,
      T (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X]) σ m) =
        ((EssSurj.fibRep k[X] FK G hG).comp (psiInf k FK)) (MulEquiv.refl _ σ) (T m) := by
    intro σ m
    show (GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).hom.hom
        (galRep Λ ((push (jInf k) Λ).obj ((res (sInf k) Λ).obj G)) (GenBr.genPt k[X]) σ m) =
      EssSurj.fibRep k[X] FK G hG (psiInf k FK σ) ((GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).hom.hom m)
    rw [GenTr.genIso_galRep, psiInf_apply, EssSurj.fibRep_genToPi1]
    rfl
  exact exists_inj_H1 _ _ _ _ (MulEquiv.refl _) T hT
    (exists_z1_of_equiv _ _ _ _ (MulEquiv.refl _) continuous_id T hT)

/-- **Boundary step**: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (the only boundary point of `A¹` is `∞`). -/
theorem exists_inj_bd {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK))) :
    ∃ F : H1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)) →
      H1K ρ ⊤ (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ,
      Function.Injective F := by
  let s₀ : {b : P1 k // b ∉ Set.range (chartA1 k)} :=
    ⟨P1.infPt k, fun h => (P1.mem_range_chartA1_iff k _).1 h rfl⟩
  have hS : ∀ s, s = s₀ := fun s => Subtype.ext (by
    by_contra h
    exact s.2 ((P1.mem_range_chartA1_iff k s.1).2 h))
  obtain ⟨F₂, hF₂⟩ := exists_inj_H1K ρ ⊤
    (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ s₀ hS
  let e : inertP1 FK (chartA1 k) (P1.infPt k) ≃* (⊤ ⊓ inertP1 FK (chartA1 k) s₀.1 : Subgroup (Pi1 k[X] FK)) :=
    MulEquiv.subgroupCongr (top_inf_eq _).symm
  have he : Continuous e.symm := continuous_subtype_val.subtype_mk _
  obtain ⟨F₁, hF₁⟩ := exists_inj_H1 ρ ρ _ _ e (LinearEquiv.refl Λ M) (fun _ _ => rfl)
    (exists_z1_of_equiv ρ ρ _ _ e he _ fun _ _ => rfl)
  exact ⟨F₂ ∘ F₁, hF₂.comp hF₁⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem h1mk_eq_of_mem (a b : (s : S) → Z1 ρ (Γ ⊓ I s)) (hab : a - b ∈ bdB ρ Γ I hρ) (s : S) :
    H1.mk ρ (Γ ⊓ I s) (a s) = H1.mk ρ (Γ ⊓ I s) (b s) := by
  obtain ⟨m, hm⟩ := hab
  have h1 : a s - b s = cob ρ hρ (Γ ⊓ I s) (m s) := by
    rw [← Pi.sub_apply, ← hm]
    rfl
  show Submodule.Quotient.mk (a s) = Submodule.Quotient.mk (b s)
  rw [Submodule.Quotient.eq, h1, Submodule.mem_comap, mem_B1]
  exact ⟨(cob ρ hρ (Γ ⊓ I s) (m s)).2, m s, fun _ => rfl⟩

theorem mem_of_h1mk_eq (a b : (s : S) → Z1 ρ (Γ ⊓ I s))
    (h : ∀ s, H1.mk ρ (Γ ⊓ I s) (a s) = H1.mk ρ (Γ ⊓ I s) (b s)) : a - b ∈ bdB ρ Γ I hρ := by
  have h' : ∀ s, ∃ m : M, ∀ g : (Γ ⊓ I s : Subgroup G),
      (((a - b) s : Z1 ρ (Γ ⊓ I s)) : _ → M) g = ρ g m - m := by
    intro s
    have hs := h s
    change Submodule.Quotient.mk (a s) = Submodule.Quotient.mk (b s) at hs
    rw [Submodule.Quotient.eq, Submodule.mem_comap, mem_B1] at hs
    exact hs.2
  choose m hm using h'
  exact LinearMap.mem_range.2 ⟨m, _root_.funext fun s => Subtype.ext (_root_.funext fun g => (hm s g).symm)⟩

/-- `H1K → Π_s H¹(Γ ⊓ I s)`, `[(z_s)_s] ↦ ([z_s])_s` (a plain map). -/
def h1KFun (q : H1K ρ Γ I hρ) : (s : S) → H1 ρ (Γ ⊓ I s) :=
  Quotient.liftOn' q (fun a s => H1.mk ρ (Γ ⊓ I s) (a s))
    (fun a b hab => _root_.funext (h1mk_eq_of_mem ρ Γ I hρ a b
      ((Submodule.Quotient.eq (bdB ρ Γ I hρ)).1 (Quotient.sound hab))))

theorem h1KFun_injective : Function.Injective (h1KFun ρ Γ I hρ) := by
  intro q q' h
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ q'
  exact (Submodule.Quotient.eq (bdB ρ Γ I hρ)).2 (mem_of_h1mk_eq ρ Γ I hρ a b (congrFun h))

/-- `H1K` is finite when `S` and all local `H¹(Γ ⊓ I s)` are. -/
theorem finite_H1K_of [Finite S] (h : ∀ s, Finite (H1 ρ (Γ ⊓ I s))) : Finite (H1K ρ Γ I hρ) := by
  have : ∀ s, Finite (H1 ρ (Γ ⊓ I s)) := h
  exact Finite.of_injective _ (h1KFun_injective ρ Γ I hρ)

end Gen

section Pull

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem bdA1_eq_inf (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) : b.1 = P1.infPt k := by
  by_contra h
  exact b.2 ((P1.mem_range_chartA1_iff k b.1).2 h)

instance finite_bdA1 : Finite {b : P1 k // b ∉ Set.range (chartA1 k)} :=
  have : Subsingleton {b : P1 k // b ∉ Set.range (chartA1 k)} :=
    ⟨fun a b => Subtype.ext ((bdA1_eq_inf k a).trans (bdA1_eq_inf k b).symm)⟩
  Finite.of_subsingleton

/-- `II → ⊤ ⊓ I_b` (`b = ∞`). -/
def psiIIb (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) :
    GenPt.II k[X] (tInf k) →* (⊤ ⊓ inertP1 FK (chartA1 k) b.1 : Subgroup (Pi1 k[X] FK)) :=
  (Subgroup.inclusion (show inertP1 FK (chartA1 k) (P1.infPt k) ≤ ⊤ ⊓ inertP1 FK (chartA1 k) b.1 by
    rw [bdA1_eq_inf k b, top_inf_eq])).comp (psiII k FK)

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1_Prof =====
section

/-!
# S4-EtPi1, O6: `π₁` and `π₁^geo` as profinite groups

`Pi1 A K = Gal(K_U/K)` with the Krull topology is compact, Hausdorff and totally disconnected (`K_U/K` is algebraic),
so it is a profinite group `pi1Prof A K`; the geometric subgroup `pi1geo A K q` is closed (`pi1geo_isClosed`), hence
a profinite group `pi1geoProf A K q`, and the inclusion `geoIncl` is a morphism of profinite groups.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open CurveCoh CategoryTheory

noncomputable section

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

instance pi1_t2Space : T2Space (Pi1 A K) := krullTopology_t2

instance pi1_compactSpace : CompactSpace (Pi1 A K) := inferInstance

instance pi1_totallyDisconnectedSpace : TotallyDisconnectedSpace (Pi1 A K) := inferInstance

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCupB_Coi =====
section

/-!
# S4-EtCup-B, file 2: `c_G : H²_c(A¹, G) → (G_η̄)_{π₁}` is bijective for **every** lisse `G`

`EtH2C.cG_bijective` needs an arithmetic structure on `G`. **`exists_arith_retract`**: every lisse `G` on `A¹_k`
is a retract (`a ≫ b = 𝟙`) of a lisse `G₁` whose fibre representation is `ρ ∘ phiG` (`exists_retract` and
`exists_lisse_of_rep`, `EssSurj.full`). With `cG_natural`: **`cG_injective`**, **`cG_bijective'`** for every `G`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh RamanujanPetersson.Places
  RamanujanPetersson.EtArithA RamanujanPetersson.EtH2C GenBr TorSec

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] [Finite Λ]

theorem isInducing_phiG : Topology.IsInducing (phiG p Fq k FK) :=
  Topology.IsInducing.subtypeVal.comp (cmpR p Fq k FK).toHomeomorph.isInducing

/-- **Every lisse `G` on `A¹_k` is a retract of an arithmetic one.** -/
theorem exists_arith_retract (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) :
    ∃ (G₁ : EtSh Λ (A1 k)) (hG₁ : IsLisse Λ G₁)
      (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (stalk Λ G₁ (GenBr.genPt k[X])))
      (a : G ⟶ G₁) (b : G₁ ⟶ G),
      IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) ∧
      EssSurj.fibRep k[X] FK G₁ hG₁ = ρ.comp (phiG p Fq k FK) ∧ a ≫ b = 𝟙 G := by
  have hfg : Module.Finite Λ (stalk Λ G (GenBr.genPt k[X])) := hG.finite_stalkF _
  have hfin : Finite (stalk Λ G (GenBr.genPt k[X])) := Module.finite_of_finite Λ
  obtain ⟨M₁, _, _, _, ρ, i, r, hρ, hi, hr, hri⟩ := exists_retract (phiG p Fq k FK)
    (EssSurj.fibRep k[X] FK G hG) (isInducing_phiG p Fq k FK) (EssSurj.isOpen_ker_fibRep k[X] FK G hG)
  have hM₁ : Module.Finite Λ M₁ := Module.Finite.of_finite
  have hcont : Continuous (phiG p Fq k FK) := (isInducing_phiG p Fq k FK).continuous
  obtain ⟨L, hL, ρL, -, hlis, e, he⟩ := TorSec.exists_lisse_of_rep k[X] FK Λ (ρ.comp (phiG p Fq k FK))
    (hρ.preimage hcont)
  have hE : ∀ (σ : Gal (genPt k[X])) (w : stalk Λ (FV (coverOf k[X] FK L hL) Λ ρL) (genPt k[X])),
      e.hom.hom (EssSurj.fibRep k[X] FK (FV (coverOf k[X] FK L hL) Λ ρL) hlis (genToPi1 k[X] FK σ) w) =
        ρ (phiG p Fq k FK (genToPi1 k[X] FK σ)) (e.hom.hom w) := fun σ w =>
    (congrArg e.hom.hom (LinearMap.congr_fun (EssSurj.fibRep_genToPi1 k[X] FK _ hlis σ) w)).trans (he σ w)
  let ρ' : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
      (stalk Λ (FV (coverOf k[X] FK L hL) Λ ρL) (genPt k[X])) :=
    (e.toLinearEquiv.symm.conjAlgEquiv Λ).toAlgHom.toMonoidHom.comp ρ
  have hρ' : ∀ γ w, e.hom.hom (ρ' γ w) = ρ γ (e.hom.hom w) := fun γ w =>
    iso_inv_hom_apply Λ e _
  have hinj : Function.Injective e.hom.hom := e.toLinearEquiv.injective
  have hGr : ∀ (σ : Gal (genPt k[X])) (v : stalk Λ G (genPt k[X])),
      EssSurj.fibRep k[X] FK G hG (genToPi1 k[X] FK σ) v = galRep Λ G (genPt k[X]) σ v := fun σ v =>
    LinearMap.congr_fun (EssSurj.fibRep_genToPi1 k[X] FK G hG σ) v
  obtain ⟨a, ha⟩ := EssSurj.full k[X] hlis (F := G) (e.inv.hom ∘ₗ i) fun σ v => hinj (by
    rw [he σ, LinearMap.comp_apply, LinearMap.comp_apply, iso_inv_hom_apply, iso_inv_hom_apply, ← hGr, hi]
    rfl)
  obtain ⟨b, hb⟩ := EssSurj.full k[X] hG (F := FV (coverOf k[X] FK L hL) Λ ρL) (r ∘ₗ e.hom.hom) fun σ w => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he σ, ← hGr]
    exact hr _ _
  refine ⟨_, hlis, ρ', a, b, ?_, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := ρ.ker) (fun γ hγ => ?_) hρ
    refine MonoidHom.mem_ker.2 (LinearMap.ext fun w => hinj ?_)
    rw [hρ', MonoidHom.mem_ker.1 hγ]
    rfl
  · refine MonoidHom.ext fun τ => LinearMap.ext fun w => hinj ?_
    obtain ⟨σ, rfl⟩ := genToPi1_surjective k[X] FK τ
    rw [hE, MonoidHom.comp_apply, hρ']
  · let s := geomPtAt (genPt k[X])
    refine stalk_faithful hG hG.isLocConst s ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map b).hom (((s.stalkF Λ).map a).hom v) = v
    rw [ha, hb, LinearMap.comp_apply, LinearMap.comp_apply, iso_inv_hom_apply, hri]

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_RowQ =====
section

/-!
# S4-EtCup-B, file 12a (step C on `P × P`): the diagonal is acyclic, the Leray row

`π := prodPr c c` (second projection of `c.P ×_S c.P`), `Δ := dP c`.
* `diagPrIso Y : Y ≅ π_* Δ_* Y` and `diag_acyc`: `Δ_* Y` is `π_*`-acyclic;
* `row_zero`: the conclusion of `cupGen_zero` in terms of the Leray row.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA
  RamanujanPetersson.EtPBC.EtMV

attribute [local instance 2000] etale_cj isProper_ccfbar
attribute [local instance 2100] etale_ccj

section Geo

variable {Λ : Type} [CommRing Λ] {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f)

theorem dP_prodPr : dP c ≫ prodPr c c = 𝟙 c.P := pullback.lift_snd _ _ _

/-- `Y ≅ π_* Δ_* Y`. -/
def diagPrIso (Y : EtSh Λ c.P) : Y ≅ (push (prodPr c c) Λ).obj ((push (dP c) Λ).obj Y) :=
  (pushId Λ c.P).symm.app Y ≪≫ (pushCongr (dP_prodPr c).symm).app Y ≪≫
    (pushCompIso Λ (dP c) (prodPr c c)).symm.app Y

/-- `Δ_* Y` is acyclic for the projection. -/
theorem diag_acyc (Y : EtSh Λ c.P) (q : ℕ) :
    IsZero (((push (prodPr c c) Λ).rightDerived (q + 1)).obj ((push (dP c) Λ).obj Y)) :=
  (FourierB.isZero_rightDerived_id_succ q Y).of_iso
    (ambCore Λ (dP c) (prodPr c c) (𝟙 c.P) (dP_prodPr c) (q + 1) Y ≪≫ (rderIso (pushId Λ c.P) (q + 1)).app Y)

end Geo

section Row

end Row

end RamanujanPetersson.EtCupB

end

end


