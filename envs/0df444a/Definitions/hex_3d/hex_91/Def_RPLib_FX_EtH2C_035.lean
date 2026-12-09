-- Prove2me | Definitions.hex_3d.hex_91.Def_RPLib_FX_EtH2C_035
-- name    : RPLib_FX_EtH2C_035
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:31:01.485523+00:00
-- url     : https://prove2.me/theorems/3d916ede-7bc6-54c1-9d77-e307909c72f7
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 035
-- statement:
--   File 035 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtH2C_HcB`: S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_4f.hex_46.Def_RPLib_FX_EtArtinVan_028
import Definitions.hex_bb.hex_44.Def_RPLib_FX_EtH2W_022
import Definitions.hex_78.hex_5e.Def_RPLib_FX_EtH2C_030
import Definitions.hex_9c.hex_0d.Def_RPLib_FX_EtH2C_031

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 035

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtH2C_HcB`: S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_GmKc =====
section

/-!
# S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m)`, `N = lⁿ` invertible in `k`, `k` algebraically
closed, `γ ^ N = X`.

* `LX.exists_kchar_eq_one`: some `σ₁` has `kchar γ σ₁ = 1` (else `γ ^ l^(n-1) ∈ K` and `X` is an `l`-th power).
* `LX.hom_eq_kchar_smul`: every locally constant homomorphism `c : Γ → V` (`N • V = 0`) is
  `c σ = (kchar γ σ).val • c σ₁`.
* `LX.h1LinEquiv`: `H¹_cont(Γ, M) ≃ M` (trivial action, `N • M = 0`), evaluation at `σ₁`.
* **`Gm.nonempty_h1Equiv`**: `H^1(G_m, Λ) ≃+ Λ` for `lⁿ • Λ = 0`.
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Gen

end Gen

section Kc

end Kc

section H1Gen

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {N : ℕ} [NeZero N]
  {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 (LX k) (RatFunc k)) M)

/-- **`H¹_cont(π₁(G_m), M) ≃ M`** for the trivial action on `M` with `N • M = 0`. -/
def LX.h1LinEquiv (hρ : ∀ g, ρ g = LinearMap.id) (hM : ∀ v : M, N • v = 0) {ζ : maxUnram (LX k) (RatFunc k)}
    (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), σ ζ = ζ)
    {γ : (maxUnram (LX k) (RatFunc k))ˣ}
    (hγ : (γ : maxUnram (LX k) (RatFunc k)) ^ N = algebraMap (RatFunc k) _ RatFunc.X)
    {σ₁ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k)))} (h1 : kchar hζ γ σ₁ = 1) :
    CurveCoh.H1 ρ ⊤ ≃ₗ[Λ] M :=
  have hγr : γ ∈ rad (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) N := fun σ _ => by
    rw [hγ, AlgEquiv.commutes]
  LinearEquiv.ofBijective (LX.h1Lin ρ hρ σ₁) ⟨(injective_iff_map_eq_zero _).2 fun q hq => by
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    have hz : z.1 σ₁ = 0 := hq
    have hz0 : z = 0 := by
      have hzc := (CurveCoh.mem_Z1 _ _ _).1 z.2
      refine Subtype.ext (funext fun σ => ?_)
      rw [LX.hom_eq_kchar_smul hζ hζΓ hγ h1 hM z.1 hzc.1 (fun g h => by rw [hzc.2, hρ, LinearMap.id_apply]) σ,
        hz, smul_zero]
      rfl
    rw [hz0, map_zero], fun v => by
    refine ⟨CurveCoh.H1.mk ρ ⊤ ⟨fun σ => (kchar hζ γ σ).val • v, (CurveCoh.mem_Z1 _ _ _).2
      ⟨(isLocallyConstant_kchar hζ γ).comp fun a => a.val • v, fun g h => by
        rw [kchar_mul hζ hζΓ hγr, val_add_nsmul (hM v), hρ, LinearMap.id_apply]⟩⟩, ?_⟩
    rw [LX.h1Lin_mk]
    show (kchar hζ γ σ₁).val • v = v
    rw [h1, val_one_nsmul (hM v)]⟩

end H1Gen

section GmH1

end GmH1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- **`σ ∈ II` iff `θ_s σ` stabilizes `𝔓'`.** -/
theorem stab_iff (σ : Gal (GenBr.genPt (Polynomial k))) :
    thetaP1 j s σ • PPq j s hΦ = PPq j s hΦ ↔ σ ∈ II (Polynomial k) (p1Pt k s) := by
  rw [mem_II]
  constructor
  · intro h b0
    have e := phiB_symm_smul j s hΦ σ (phiB j s hΦ b0)
    rw [AlgEquiv.symm_apply_apply] at e
    rw [← e, ← mem_PPq, ← h, Ideal.smul_mem_pointwise_smul_iff, mem_PPq, AlgEquiv.symm_apply_apply]
  · intro h
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e := phiB_symm_smul j s hΦ σ ((thetaP1 j s σ)⁻¹ • x)
    rw [smul_inv_smul] at e
    rw [mem_PPq, mem_PPq, e, h]

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

variable (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)_c(S, F) = 0`** on `A¹` for every `S` and every `F`. -/
theorem A1.hc_add_three_eq_zero_all (S : Set (A1 k)) (F : EtSh Λ (A1 k)) (n : ℕ) (e : (A1.cpt k).Hc Λ S F (n + 3)) :
    e = 0 :=
  have : IsClosedImmersion (show (A1.cpt k).P ⟶ P1 k from 𝟙 (P1 k)) := (inferInstance : IsClosedImmersion (𝟙 (P1 k)))
  Cpt.hc_add_three_eq_zero_P1 k l hl m hΛ (A1.cpt k) (show (A1.cpt k).P ⟶ P1 k from 𝟙 (P1 k)) S F n e

end RamanujanPetersson.EtCompact.CurveHn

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

end Psi

section Tame

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- A locally constant hom on `II` has an open level. -/
theorem exists_level_of_isLocallyConstant {N : ℕ} (χ : GenPt.II k[X] (tInf k) →* Multiplicative (ZMod N))
    (hχ : IsLocallyConstant χ) : ∃ L : FL k, ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → χ x = 1 := by
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hχ.isOpen_fiber 1)
  have h1U : (1 : Gal (GenBr.genPt k[X])) ∈ U := by
    have h : (1 : GenPt.II k[X] (tInf k)) ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := by
      rw [hUe]
      exact map_one χ
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  obtain ⟨L, hL⟩ := exists_level k V.toSubgroup V.isOpen'
  refine ⟨L, fun x hx => ?_⟩
  have h : x ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := hV (hL _ hx)
  rw [hUe] at h
  exact h

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

end Gen

section Adj

end Adj

section Et

variable (Λ : Type u) [CommRing Λ] {X : AlgebraicGeometry.Scheme.{u}}

theorem HisoL_apply {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) (x : H Λ F n) : HisoL Λ e n x = Hiso Λ e n x :=
  rfl

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtH2C_HcB =====
section

/-!
# S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`

`H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`), `H²(A¹, G) = 0` for `G` lisse (`H_two_eq_zero_of_lisse`), and the
Leray count `card_H_push_two_le`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **E2**: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im(Γ(P¹, j_* (I/G)))|` for `G` lisse. -/
theorem card_hc2_le_V (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    [Finite ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range)] :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
        (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) := by
  have e : Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) = Nat.card (H Λ ((push (chartA1 k) Λ).obj G) 2) :=
    Nat.card_congr
      (CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0).toEquiv
  rw [e]
  exact card_H_push_two_le G (EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fp k l hl m hΛ G hG)

end RamanujanPetersson.EtH2C

end

end


