-- Prove2me | Definitions.hex_87.hex_fd.Def_RPLib_FX_EtH2C_004
-- name    : RPLib_FX_EtH2C_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:49:55.628678+00:00
-- url     : https://prove2.me/theorems/87fd805e-0f91-5c94-9584-9df201190210
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 004
-- statement:
--   File 004 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
--   * `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
--   * `S4.Def_RP_EtPBC_A_O2N1b`: S4-EtPBC-A, O2 M5 N1b: restriction of `H^n` along an etale map
--   * `S4.Def_RP_EtPBC_A_O2N4`: S4-EtPBC-A, O2 M5 P0: `resMapX` on ring elements (the bridge to field-level Kummer data)
--   * `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
--   * `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
--   * `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
--   * `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
--   * `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
--   * `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_16.hex_bd.Def_RPLib_FX_EtH2W_020

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 004

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_TameInertia_Coef`: Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)
* `S4.Def_RP_EtCompact_P1H3`: S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`
* `S4.Def_RP_EtPBC_A_O2N1b`: S4-EtPBC-A, O2 M5 N1b: restriction of `H^n` along an etale map
* `S4.Def_RP_EtPBC_A_O2N4`: S4-EtPBC-A, O2 M5 P0: `resMapX` on ring elements (the bridge to field-level Kummer data)
* `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_EtArith_A_FrobNat`: S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`
* `S4.Def_RP_EtCompact_RelDat`: S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation
* `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtH2C_TrG`: S4-EtH2-C FL (e), generic part: transporting degree-1 classes
* `S4.Def_RP_EtH2W_PiB`: S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtH2C_Cmn`: S4-EtH2-C FL (b): finitely many germs on one common chart
* `S4.Def_RP_EtH2C_FL`: S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
* `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
-/

set_option autoImplicit false

-- ===== S4.Def_RP_TameInertia_Coef =====
section

/-!
# Tame inertia, part Coef: homomorphisms to `N`-torsion modules (S4-PD item (2), T9)

Abstract step: let `θ : Γ → ℤ/N` with `θ σ₀ = 1` be such that every locally constant homomorphism `Γ → ℤ/N` is a
multiple of `θ`. Then for every abelian group `M` killed by `N`, every locally constant homomorphism `χ : Γ → M` is
`σ ↦ (θ σ).val • χ σ₀` (`eq_val_nsmul_of_gen`), and conversely `σ ↦ (θ σ).val • m` is a locally constant homomorphism
for every `m` with value `m` at `σ₀`. So `Hom(Γ, M) ≅ M` by evaluation at `σ₀`. The proof separates points of `M` by
characters `M → ℚ/ℤ` (`CharacterModule`) and identifies the `N`-torsion of `ℚ/ℤ` with `ℤ/N` (`toQCircle`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace TameInertia

noncomputable section

section Circ

end Circ

section Gen

variable {Γ : Type*} [Mul Γ] [TopologicalSpace Γ] {N : ℕ} [NeZero N] {θ : Γ → ZMod N}
  {M : Type*} [AddCommGroup M] (hM : ∀ m : M, N • m = 0)

include hM in
/-- `σ ↦ (θ σ).val • m` is a homomorphism. -/
theorem val_nsmul_mul (hθm : ∀ σ τ, θ (σ * τ) = θ σ + θ τ) (m : M) (σ τ : Γ) :
    (θ (σ * τ)).val • m = (θ σ).val • m + (θ τ).val • m := by
  rw [hθm, ZMod.val_add, nsmul_mod_eq hM, add_nsmul]

theorem isLocallyConstant_val_nsmul (hθc : IsLocallyConstant θ) (m : M) :
    IsLocallyConstant (fun σ => (θ σ).val • m) :=
  hθc.comp (fun k : ZMod N => k.val • m)

end Gen

end

end TameInertia
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_P1H3 =====
section

/-!
# S4-EtCompact, E4 (O7b): `H^(n+3)(P¹, F) = 0` for every sheaf `F`

`j = chartA1 : A¹ ⟶ P¹`, `g = gen k[X]` the generic point of `A¹`.
* `P1.H_of_lsh`: `0 → j_! j^* F → F → Q → 0` with `Q` point-supported (E3) reduces to `j_! j^* F`;
* `P1.lsh_H`: `j_! Y ≅ j_! j^* j_* Y ↪ j_* Y` in `H^(n+3)` (the cokernel is point-supported);
* `P1.isZero_R1_gen`, `P1.isZero_R1_qt`, **`P1.H_push_eq_zero`**: `H^(n+3)(P¹, (g ≫ j)_* N) = 0` (Leray-lite);
* **`P1.H_add_three_eq_zero_all`**: dévissage along `j_!` of the unit `G ⟶ g_* g^* G` (kernel and cokernel vanish at
  the generic point, so they are acyclic by E3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

section H3

open RamanujanPetersson.CdOne RamanujanPetersson.Tsen RamanujanPetersson.EtCompact.GenFrac

/-- `H^(n+3)(P¹, j_! Y) = 0` follows from `H^(n+3)(P¹, j_* Y) = 0`. -/
theorem P1.lsh_H (Y : EtSh Λ (A1 k)) (n : ℕ) (h : ∀ e : H Λ ((push (chartA1 k) Λ).obj Y) (n + 3), e = 0)
    (e : H Λ ((lsh (chartA1 k) Λ).obj Y) (n + 3)) : e = 0 := by
  have hm := mono_lshAdj_counit (chartA1 k) Λ ((push (chartA1 k) Λ).obj Y)
  have hS := @Cech.cokSC_shortExact _ _ _ _ _ _ hm
  have hQ : IsZero (Cech.Mx (cokernel ((lshAdj (chartA1 k) Λ).counit.app ((push (chartA1 k) Λ).obj Y)))
      (P1.genPt k)) := by
    rw [← map_genPt k k[X] (chartA1 k)]
    exact StkTr.isZero_cokernel_counit (chartA1 k) _ _
  let ι : (lsh (chartA1 k) Λ).obj ((res (chartA1 k) Λ).obj ((push (chartA1 k) Λ).obj Y)) ≅
      (lsh (chartA1 k) Λ).obj Y :=
    (lsh (chartA1 k) Λ).mapIso ((asIso (resAdj (chartA1 k) Λ).counit).app Y)
  refine (Hiso Λ ι.symm (n + 3)).injective ?_
  rw [map_zero]
  obtain ⟨x₃, hx₃⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS (Hiso Λ ι.symm (n + 3) e) (h _)
    (show n + 2 + 1 = n + 3 from rfl)
  rw [← hx₃, P1.H_closed k _ hQ (n + 1) x₃, Abelian.Ext.zero_comp]

end H3

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtPBC_A_O2N1b =====
section

/-!
# S4-EtPBC-A, O2 M5 N1b: restriction of `H^n` along an etale map

* `hasExtEt`: a named (high priority) `HasExt` instance for etale sheaves;
* generic (any exact `Φ : C ⥤ D` of abelian categories): `mapExtU Φ u B n : Ext^n(A, B) →+ Ext^n(A', Φ B)`
  (`e ↦ mk₀ u ∘ Φ(e)`), `mapExtU_apply`, `mapSE` (image of a short exact sequence, end changed by `e : A' ≅ Φ A`),
  **`mapExtU_extClass`**;
* for an etale `g : U ⟶ X`: `resHE g F n := mapExtU (res g Λ) (unitRes g Λ) F n : H^n(X, F) →+ H^n(U, g^* F)`,
  `resHE_apply`, `resSE`, **`resHE_extClass`**.
The point transport and NAT (`trIso`, `galTrX`, `resHE_kappa`) are in O2N1c.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves.GenBr
  RamanujanPetersson.EtSheaves.TorSec

universe u

/-- A named `HasExt` instance for etale sheaves: downstream terms then carry this constant instead of a fresh
`IsGrothendieckAbelian.hasExt` proof term, which the kernel would re-check in every declaration. -/
instance (priority := high) hasExtEt (Λ : Type u) [CommRing Λ] (X : Scheme.{u}) : HasExt.{u} (EtSh Λ X) :=
  inferInstance

section Gen

universe w v₁ u₁ v₂ u₂

end Gen

section Res

end Res

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtPBC_A_O2N4 =====
section

/-!
# S4-EtPBC-A, O2 M5 P0: `resMapX` on ring elements (the bridge to field-level Kummer data)

* `algebraMap_residueFieldIso_inv_residueFieldMap` (category level): for `φ : R ⟶ S` and `y : Spec S`,
  `R → κ(φ y) → κ(y)` equals `R → S → κ(y)`;
* `resMapX_spec`, `resMapX_toGen`: `resMapX (Spec.map φ) h (toGen A a) = toGen A' (φ a)`;
* `resMapX_fracIso`: for `ψ : K → K'` extending `φ`, `resMapX (fracIso A K k) = fracIso A' K' (ψ k)`;
* `sepX_genEmb_algebraMap`: `sepX (genEmb (k)) = genEmb (ψ k)` for `k ∈ K`;
* **`resLE_kappaL_kum_field`**: NAT for Kummer classes along `Spec.map φ` when `ζ` and `γ^N` come from `K`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GalTrE

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves.GenBr
  RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.Kummer

section Cat

universe u

/-- `R → κ(φ y) → κ(y)` equals `R → S → κ(y)` (residue fields of `Spec` through `residueFieldIso`). -/
theorem algebraMap_residueFieldIso_inv_residueFieldMap {R S : CommRingCat.{u}} (φ : R ⟶ S) (y : Spec S) :
    CommRingCat.ofHom (algebraMap R _) ≫ (Scheme.Spec.residueFieldIso R (Spec.map φ y)).inv ≫
        (Spec.map φ).residueFieldMap y =
      φ ≫ CommRingCat.ofHom (algebraMap S _) ≫ (Scheme.Spec.residueFieldIso S y).inv := by
  rw [Scheme.Spec.algebraMap_residueFieldIso_inv_assoc, Scheme.Spec.algebraMap_residueFieldIso_inv,
    Scheme.residue_residueFieldMap, Scheme.ΓSpecIso_inv_naturality_assoc]
  congr 1
  exact Scheme.Hom.germ_stalkMap_assoc (Spec.map φ) ⊤ y trivial _

end Cat

section Gen

end Gen

end RamanujanPetersson.EtCompact.GalTrE

end

end

-- ===== S4.Def_RP_EtPi1_FunA =====
section

/-!
# S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change

`A → A'`, `K → K'` compatible (`A → K → K'`, `A → A' → K'`), `ι : K̄ →ₐ[K] K̄'` any `K`-embedding.

* `bcField f = K'(roots of f)` in `K̄'` (splitting field, finite, Galois when `f` is separable);
* `rootSet_bc`: the roots of `f` in `K̄'` are the `ι`-images of its roots in `K̄`;
* `icMap`: `integralClosure A L → integralClosure A' L'` induced by `ι`;
* `bcField_unram`: for `L ∈ unramSet A K` the splitting field of `L` over `K'` has trivial inertia over `A'`
  (an inertia element restricts, via `ι`, to an inertia element of `Gal(L/K)`, which is trivial);
* `map_mem_maxUnram`: `ι (K_U(A)) ⊆ K_U(A')`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover Lefschetz Polynomial

noncomputable section

section FunA

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

/-- `K'(roots of f)` inside `K̄'`. -/
def bcField (f : K[X]) : IntermediateField K' (AlgebraicClosure K') :=
  IntermediateField.adjoin K' ((f.map (algebraMap K K')).rootSet (AlgebraicClosure K'))

instance bcField_isSplittingField (f : K[X]) :
    (f.map (algebraMap K K')).IsSplittingField K' (bcField (K' := K') f) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance bcField_finiteDimensional (f : K[X]) : FiniteDimensional K' (bcField (K' := K') f) := by
  let g : K'[X] := f.map (algebraMap K K')
  haveI : g.IsSplittingField K' (bcField (K' := K') f) := bcField_isSplittingField f
  exact IsSplittingField.finiteDimensional _ g

theorem bcField_isGalois {f : K[X]} (hf : f.Separable) : IsGalois K' (bcField (K' := K') f) := by
  have hg : (f.map (algebraMap K K')).Separable := hf.map
  exact IsGalois.of_separable_splitting_field hg

theorem rootSet_bc (f : K[X]) :
    (f.map (algebraMap K K')).rootSet (AlgebraicClosure K') = ι '' f.rootSet (AlgebraicClosure K) := by
  rw [(IsAlgClosed.splits _ : (f.map (algebraMap K (AlgebraicClosure K))).Splits).image_rootSet ι]
  ext w
  rw [mem_rootSet, mem_rootSet, Polynomial.map_ne_zero_iff (algebraMap K K').injective, aeval_map_algebraMap]

theorem adjoin_rootSet_eq (L : IntermediateField K (AlgebraicClosure K)) (f : K[X]) [f.IsSplittingField K L] :
    Algebra.adjoin K (f.rootSet (AlgebraicClosure K)) = L.toSubalgebra := by
  rw [IsSplittingField.adjoin_rootSet_eq_range (f := f) (i := L.val), IntermediateField.range_val]

theorem map_mem_bcField {L : IntermediateField K (AlgebraicClosure K)} (f : K[X]) [f.IsSplittingField K L]
    (y : L) : ι y ∈ bcField (K' := K') f := by
  have h1 : (y : AlgebraicClosure K) ∈ Algebra.adjoin K (f.rootSet (AlgebraicClosure K)) := by
    rw [adjoin_rootSet_eq L f]
    exact y.2
  have h2 : ι y ∈ Algebra.adjoin K (ι '' f.rootSet (AlgebraicClosure K)) := by
    rw [← AlgHom.map_adjoin]
    exact Subalgebra.mem_map.2 ⟨_, h1, rfl⟩
  rw [← rootSet_bc ι f] at h2
  exact Algebra.adjoin_le (S := ((bcField (K' := K') f).restrictScalars K).toSubalgebra)
    (fun w hw => IntermediateField.subset_adjoin K' _ hw) h2

/-- The map of integral closures induced by `ι` when `ι L ⊆ L'`. -/
def icMap (L : IntermediateField K (AlgebraicClosure K)) (L' : IntermediateField K' (AlgebraicClosure K'))
    (h : ∀ y : L, ι y ∈ L') : integralClosure A L →+* integralClosure A' L' where
  toFun b := ⟨⟨ι b, h b⟩, by
    have h1 : IsIntegral A (ι ((b : L) : AlgebraicClosure K)) :=
      IsIntegral.map (ι.restrictScalars A) (IsIntegral.map (L.val.restrictScalars A) b.2)
    exact (isIntegral_algHom_iff (L'.val.restrictScalars A') Subtype.val_injective).1 h1.tower_top⟩
  map_one' := Subtype.ext (Subtype.ext (map_one ι))
  map_mul' x y := Subtype.ext (Subtype.ext
    (map_mul ι ((x : L) : AlgebraicClosure K) ((y : L) : AlgebraicClosure K)))
  map_zero' := Subtype.ext (Subtype.ext (map_zero ι))
  map_add' x y := Subtype.ext (Subtype.ext
    (map_add ι ((x : L) : AlgebraicClosure K) ((y : L) : AlgebraicClosure K)))

end FunA

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_ChA =====
section

/-!
# S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap

`Lx K = K[X][1/X]`. The chart `chartA1'` (coordinate `X = X₀/X₁`, the chart at `∞`) restricted to the overlap is
`Spec` of `algebraMap K[X] → K[X][1/X]`; the chart `chartA1` (coordinate `T = X₁/X₀`) restricted to the overlap is
`Spec` of **`betaA1 : T ↦ 1/X`**. **`chart_square`**: these two maps `Spec K[X][1/X] ⟶ P¹` agree (both are
`Spec (gammaA1) ≫ awayι (X₀X₁)`, Mathlib's `Proj.SpecMap_awayMap_awayι`).
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtCompact

attribute [local instance] MvPolynomial.gradedAlgebra

section ChA

variable (K : Type) [Field K]

/-- `K[X][1/X]`, the coordinate ring of the overlap of the two charts. -/
abbrev Lx : Type := Localization.Away (Polynomial.X : Polynomial K)

/-- `T ↦ 1/X`: the overlap seen in the chart `chartA1` (coordinate `T = X₁/X₀`). -/
def betaA1 : Polynomial K →+* Lx K :=
  Polynomial.eval₂RingHom (algebraMap K (Lx K)) (IsLocalization.Away.invSelf (Polynomial.X : Polynomial K))

theorem betaA1_X : betaA1 K Polynomial.X = IsLocalization.Away.invSelf (Polynomial.X : Polynomial K) :=
  Polynomial.eval₂_X _ _

theorem betaA1_C (a : K) : betaA1 K (Polynomial.C a) = algebraMap K (Lx K) a := Polynomial.eval₂_C _ _

/-- `X₀ X₁`. -/
abbrev x01 : MvPolynomial (Fin 2) K := X 0 * X 1

/-- `a/(X₀X₁)^n ↦ dehom'(a)/X^n`. -/
def gammaA1 : Away (homogeneousSubmodule (Fin 2) K) (x01 K) →+* Lx K :=
  (IsLocalization.Away.lift (x01 K) (S := Localization.Away (x01 K))
    (g := (algebraMap (Polynomial K) (Lx K)).comp (dehom' (K := K)).toRingHom) (by
      show IsUnit (algebraMap (Polynomial K) (Lx K) (dehom' (X 0 * X 1)))
      rw [map_mul, dehom'_X0, dehom'_X1, mul_one]
      exact IsLocalization.Away.algebraMap_isUnit _)).comp
    (algebraMap (Away (homogeneousSubmodule (Fin 2) K) (x01 K)) (Localization.Away (x01 K)))

theorem monomial_two (d : Fin 2 →₀ ℕ) (c : K) :
    (monomial d c : MvPolynomial (Fin 2) K) = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]

/-- Homogeneity: `a(X, 1) = X^n a(1, 1/X)` on the overlap. -/
theorem dehom'_eq {n : ℕ} {a : MvPolynomial (Fin 2) K} (ha : a.IsHomogeneous n) :
    algebraMap (Polynomial K) (Lx K) (dehom' a) =
      algebraMap (Polynomial K) (Lx K) Polynomial.X ^ n * betaA1 K (dehom a) := by
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd2 := degree_two_of_mem_support ha hd
  have hu := IsLocalization.Away.mul_invSelf (S := Lx K) (Polynomial.X : Polynomial K)
  rw [monomial_two, ← hd2]
  simp only [map_mul, map_pow, dehom'_X0, dehom'_X1, dehom_X0, dehom_X1, one_pow, mul_one,
    betaA1_X]
  have hc : betaA1 K (algebraMap K (Polynomial K) (coeff d a)) =
      algebraMap (Polynomial K) (Lx K) (algebraMap K (Polynomial K) (coeff d a)) := by
    rw [← IsScalarTower.algebraMap_apply K (Polynomial K) (Lx K), Polynomial.algebraMap_eq, betaA1_C]
  rw [MvPolynomial.algHom_C, MvPolynomial.algHom_C, hc, pow_add]
  generalize algebraMap (Polynomial K) (Lx K) (algebraMap K (Polynomial K) (coeff d a)) = A
  generalize algebraMap (Polynomial K) (Lx K) Polynomial.X = x at hu ⊢
  calc A * x ^ d 0 = A * x ^ d 0 * (x * IsLocalization.Away.invSelf (Polynomial.X : Polynomial K)) ^ d 1 := by
        rw [hu, one_pow, mul_one]
    _ = _ := by ring

end ChA

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

variable (K : Type) [Field K]

theorem p1Chart_infPt : p1Chart K (P1.infPt K) = chartA1' K := by
  unfold p1Chart
  exact if_neg (P1.infPt_not_mem_range K)

end ChB

section Res

/-- The residue map `R → κ(x)` at the point `x` of `Spec R`. -/
def resA (R : Type) [CommRing R] (x : Spec (CommRingCat.of R)) :
    R →+* (Spec (CommRingCat.of R)).residueField x :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).inv.hom.comp (algebraMap (CommRingCat.of R) _)

theorem resA_congr (R : Type) [CommRing R] {x y : Spec (CommRingCat.of R)} (e : x = y) (a : R) :
    ((Spec (CommRingCat.of R)).residueFieldCongr e).hom.hom (resA R x a) = resA R y a := by
  subst e
  simp

end Res

section TS

end TS

section SpE

variable (A : Type) [CommRing A] [IsDomain A]

theorem sepE_symm_algebraMap (a : A) :
    (sepE A).symm (algebraMap A (SeparableClosure (κ0 A)) a) =
      algebraMap _ _ (resA A (GenBr.genPt A) a) := by
  rw [RingEquiv.symm_apply_eq, sepE_algebraMap, IsScalarTower.algebraMap_apply A (κ0 A)]
  congr 1

end SpE

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtArith_A_FrobNat =====
section

/-!
# S4-EtArith-A, part 6a (row FROB-HC): `H^n_c` on sheaf maps and naturality of `hcIso`

* `hcMapU c a n : H^n_c(X, F) →+ H^n_c(X, G)` for a sheaf map `a : F ⟶ G` (`S = univ`);
* `hcIso_natural`: `hcIso` (S4-EtPBC-B) commutes with `hcMapU`.
(Part 6b, `Def_RP_EtArith_A_FrobNatB`: `hcTr_natural`, `arithHc_natural`, `frobHc_natural`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section ExtAlg

variable {C : Type*} [Category C] [Abelian C] [HasExt.{u} C]

theorem ext_comp_mk₀_comp_mk₀ {A B B' B'' : C} {n : ℕ} (x : Ext.{u} A B n) (f : B ⟶ B') (g : B' ⟶ B'') :
    (x.comp (Ext.mk₀ f) (add_zero n)).comp (Ext.mk₀ g) (add_zero n) = x.comp (Ext.mk₀ (f ≫ g)) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end ExtAlg

variable {Λ : Type u} [CommRing Λ]

section Map

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- **`H^n_c(X, -)` on sheaf maps** (`S = univ`, through `cut univ ≅ id`). -/
def hcMapU {F G : EtSh Λ X} (a : F ⟶ G) (n : ℕ) : c.Hc Λ Set.univ F n →+ c.Hc Λ Set.univ G n :=
  Hmap Λ ((c.ext Λ).map ((cutUnivIso F).hom ≫ a ≫ (cutUnivIso G).inv)) n

end Map

end RamanujanPetersson.EtArithA

end

end

-- ===== S4.Def_RP_EtCompact_RelDat =====
section

/-!
# S4-EtCompact, O9c assembly A2: the relative class `Φ₀ s` of a pulled-back injective presentation

`j : Spec A ⟶ P¹` open, `G` lisse on `Spec A`, `X₁ := j_! j^* j_* G` (the first term of the boundary sequence),
`s : Λ_{P¹} ⟶ I/X₁` (`I` the injective hull `Injective.under X₁`), `E_s := pbSES s`:

* `isIso_res_cnt`, `aIso : j^* X₁ ≅ G`; `SU`, `hSU` (`0 → G → j^* E_s → Λ_U → 0`), `hP` (lisse), `hR`;
* `lift` (`w`, a lift of `1` at `η̄`), `eps` (a lift of `1` at a boundary point `b`), `vS` (`ψ⁻¹ 1 = v • γ`),
  `wb` (`w'_b := v • sp_b (unit_b ε_b)`), `gs_wb`, `wb_fix` (fixed by the inertia `I_b`);
* **`relD s ∈ H¹_c`**, the class of the relative data, and **`relD_eq`** (any lift `w` computes it).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

instance isIso_res_cnt (G : EtSh Λ U) : IsIso ((res j Λ).map (cnt j G)) := by
  have h := IsIso.eq_inv_of_hom_inv_id ((lshAdj j Λ).right_triangle_components ((push j Λ).obj G))
  rw [h]
  exact IsIso.inv_isIso

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- The boundary points `b ∉ U`. -/
abbrev Bd : Type := {b : P1 k // b ∉ Set.range j}

end P1

end RamanujanPetersson.EtCompact.RelDat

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

end Coc

section Gen

end Gen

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

/-- Restriction of a global cocycle to all boundary groups. -/
def resAll : Z1 ρ Γ →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) := LinearMap.pi fun s => res ρ Γ inf_le_left

theorem mem_Z1par_iff (c : Γ → M) : c ∈ Z1par ρ Γ I ↔
    c ∈ Z1 ρ Γ ∧ ∀ s : S, ∃ b : M, ∀ g : Γ, (g : G) ∈ I s → c g = ρ g b - b := Iff.rfl

theorem B1_le_Z1par : (B1 ρ Γ).comap (Z1 ρ Γ).subtype ≤ (Z1par ρ Γ I).comap (Z1 ρ Γ).subtype := by
  intro c hc
  rw [Submodule.mem_comap, mem_B1] at hc
  obtain ⟨hc, m, hm⟩ := hc
  rw [Submodule.mem_comap, mem_Z1par_iff]
  exact ⟨hc, fun _ => ⟨m, fun g _ => hm g⟩⟩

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

end K

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2W_PiB =====
section

/-!
# S4-EtH2-W (f), phase 3, `PiB`: the `π₁` bridge (f0) `wInf_of_pi1`

R27's `π₁`-form of W∞ is a sufficient hypothesis for `WInf` (ROUTE_DECISION_1202.md section 4, (f0)).

* `PiA.exists_fgal_of_open`: an open subgroup of a Krull Galois group, transported along a field isomorphism,
  contains the kernel of restriction to a finite Galois level;
* `PiA.exists_pow_trick`: a power of `σ` with the same `r`-image whose image in a finite quotient is a `p`-element;
* `PiA.exists_conj_mem_W`: finite-level transitivity, conjugating `p`-elements of inertia at `Q₁` into `W L Q₂`;
* `pp_over`, `exists_fgal_galRep` (`galRep G ∘ θ∞` factors through a finite level of `Ω_∞`);
* **`wInf_of_pi1`** (f0).
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace RamanujanPetersson.EtH2W.PiA

/-- An open subgroup of `Gal(Ω'/F)`, transported along a ring isomorphism `e : Ω' ≃ Ω` to a Galois
extension `Ω/K`, contains every element whose partner restricts trivially to some finite Galois level. -/
theorem exists_fgal_of_open {F Ω' K Ω : Type} [Field F] [Field Ω'] [Algebra F Ω'] [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] (N : Subgroup (Ω' ≃ₐ[F] Ω')) (hN : IsOpen (N : Set (Ω' ≃ₐ[F] Ω')))
    (e : Ω' ≃+* Ω) :
    ∃ L : FiniteGaloisIntermediateField K Ω, ∀ (x : Ω' ≃ₐ[F] Ω') (y : Ω ≃ₐ[K] Ω),
      (∀ z, y (e z) = e (x z)) → AlgEquiv.restrictNormalHom L y = 1 → x ∈ N := by
  obtain ⟨E, hE, hEN⟩ := (krullTopology_mem_nhds_one_iff F Ω' (N : Set (Ω' ≃ₐ[F] Ω'))).mp
    (hN.mem_nhds N.one_mem)
  let b := Module.finBasis F E
  let S : Set Ω := Set.range (fun i => e (b i : Ω'))
  have : Finite S := Set.finite_range _
  refine ⟨FiniteGaloisIntermediateField.adjoin K S, fun x y hxy hy => hEN ?_⟩
  have hfix : ∀ w : Ω, w ∈ (FiniteGaloisIntermediateField.adjoin K S).toIntermediateField → y w = w := by
    intro w hw
    have h1 := AlgEquiv.restrictNormal_commutes y (FiniteGaloisIntermediateField.adjoin K S) ⟨w, hw⟩
    have h2 : y.restrictNormal (FiniteGaloisIntermediateField.adjoin K S) = 1 := hy
    rw [h2] at h1
    exact h1.symm
  have hb : ∀ i, x (b i : Ω') = b i := by
    intro i
    apply e.injective
    rw [← hxy]
    exact hfix _ (FiniteGaloisIntermediateField.subset_adjoin K S ⟨i, rfl⟩)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro w hw
  have hw' : w = ((⟨w, hw⟩ : E) : Ω') := rfl
  rw [hw', ← b.sum_repr ⟨w, hw⟩]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum, map_smul, hb]

section Conj

end Conj

end RamanujanPetersson.EtH2W.PiA

namespace RamanujanPetersson.EtH2W

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtH2W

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

end Psi

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Cmn =====
section

/-!
# S4-EtH2-C FL (b): finitely many germs on one common chart

* `exists_common`: finitely many objects of a cofiltered category have a common lower bound;
* **`exists_sep_germs`**: for finitely many germs `x i` at a closed point `t` of `A¹` of `jI_* S.X₃`, a map
  `f : ι → T` with `f i = f j → x i - x j ∈ range (jI_* S.g)_t` (common chart via `GenPt.exists_chart_lift`,
  then `exists_sep_chart` and `germ_mem_range`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

theorem exists_common {E : Type*} [Category E] [IsCofiltered E] {ι : Type*} [Finite ι] (X : ι → E) :
    ∃ S : E, ∀ i, Nonempty (S ⟶ X i) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image X)
  exact ⟨S, fun i => hS (Finset.mem_image_of_mem X (Finset.mem_univ i))⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_FL =====
section

/-!
# S4-EtH2-C FL: `|Γ(P¹, R¹ j_* G)| ≤ |T|`

`j = chartA1 k`. If for every prime `Q` over `t∞` the group `H¹(stab Q, (j∞* G|U∞)_η̄)` injects into a finite `T`,
then **`card_R1_le`**: `Nat.card (Λ_{P¹} ⟶ R¹ j_* G) ≤ Nat.card T`.
Proof: germs at `∞` (`R1_hom_eq_zero`), lifted to `(j_* (I/G))_∞`, moved to the `∞`-chart (`stkBC`), separated by
`exists_sep_germs`, and pulled back along `stkBC_natural`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh

/-- A type all of whose finsets have at most `N` elements is finite with `Nat.card ≤ N`. -/
theorem card_le_of_finset {X : Type*} {N : ℕ} (h : ∀ s : Finset X, s.card ≤ N) : Finite X ∧ Nat.card X ≤ N := by
  have : Finite X := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X (N + 1)
    have := h s
    omega
  refine ⟨this, ?_⟩
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact h _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

variable {G L k : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)
  [Field k] [Algebra k L]

/-- `u σ = σ ϖ · ϖ⁻¹`. -/
abbrev uT (σ : G) : L := σ • D.ϖ * D.ϖ⁻¹

theorem smul_ϖ_eq (σ : G) : σ • D.ϖ = uT D σ * D.ϖ := by
  rw [uT, inv_mul_cancel_right₀ D.ϖ_ne_zero]

theorem uT_mul (σ τ : G) : uT D (σ * τ) = σ • uT D τ * uT D σ := by
  have h1 : (σ * τ) • D.ϖ = σ • (uT D τ * D.ϖ) := by rw [mul_smul, smul_ϖ_eq]
  rw [uT, h1, smul_mul', smul_ϖ_eq D σ, mul_assoc, mul_assoc, mul_inv_cancel₀ D.ϖ_ne_zero, mul_one]

theorem uT_one : uT D (1 : G) = 1 := by
  rw [uT, one_smul, mul_inv_cancel₀ D.ϖ_ne_zero]

variable {D} in
theorem v_alg_eq_zero (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c)) {c : k} (hc : c ≠ 0) :
    D.v (algebraMap k L c) = 0 := by
  have hsum : D.v (algebraMap k L c) + D.v (algebraMap k L c⁻¹) = 0 := by
    rw [← AddValuation.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, AddValuation.map_one]
  exact ((add_eq_zero_iff_of_nonneg (hv0 c) (hv0 c⁻¹)).1 hsum).1

theorem not_one_le_zero : ¬ ((1 : WithTop ℤ) ≤ 0) := by
  rw [← WithTop.coe_one, ← WithTop.coe_zero, WithTop.coe_le_coe]
  omega

theorem one_le_add_of {a b : WithTop ℤ} (ha : 1 ≤ a) (hb : 0 ≤ b) : 1 ≤ a + b :=
  le_trans (le_of_eq (add_zero 1).symm) (add_le_add ha hb)

variable (hres : ∀ x : L, 0 ≤ D.v x → ∃ c : k, 1 ≤ D.v (x - algebraMap k L c))

theorem mem_lower_one_iff (σ : G) : σ ∈ D.ramFn.lower 1 ↔ 1 ≤ D.v (uT D σ - 1) := by
  rw [Swan.RamFn.mem_lower, Swan.LocData.ramFn_i]
  have e : σ • D.ϖ - D.ϖ = (uT D σ - 1) * D.ϖ := by rw [sub_mul, one_mul, ← smul_ϖ_eq]
  rw [e, D.v.map_mul, D.v_ϖ]
  induction hx : D.v (uT D σ - 1) with
  | top =>
    rw [top_add, Swan.toENat_top]
    exact ⟨fun _ => le_top, fun _ => le_top⟩
  | coe m =>
    have e1 : ((m : WithTop ℤ) + 1) = ((m + 1 : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_add, WithTop.coe_one]
    have e2 : ((1 : WithTop ℤ) ≤ (m : WithTop ℤ)) ↔ 1 ≤ m := by
      rw [← WithTop.coe_one, WithTop.coe_le_coe]
    rw [e1, Swan.toENat_coe, e2, ENat.natCast_le_natCast]
    omega

include hres

end Gen

section Grp

end Grp

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_IC =====
section

/-!
# S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map

Generic algebra for the prime matching at `∞`. Let `f : C →+* B` be injective, `S ≤ C` a submonoid missing the
prime `𝔭`, and assume every `b : B` has a denominator `s ∈ S` with `f s * b ∈ f(C)` (`hloc`). Then
`locIdeal = {b | ∃ s ∈ S, ∃ x ∈ 𝔭, f s * b = f x}` is a prime of `B` with `locIdeal.comap f = 𝔭`, and for a
compatible group map `r` fixing `f(S)`, `r σ` lies in the inertia of `locIdeal` iff `σ` lies in the inertia of
`𝔭` (**`mem_inertia_locIdeal_iff`**).
-/

set_option autoImplicit false

namespace RamanujanPetersson.EtPi1Geo

section LocIdeal

variable {C B : Type} [CommRing C] [CommRing B] (f : C →+* B) (Sm : Submonoid C) (𝔭 : Ideal C)
  (hloc : ∀ b : B, ∃ s ∈ Sm, ∃ y : C, f s * b = f y)

/-- `{b | ∃ s ∈ S, s b ∈ f(𝔭)}`. -/
def locIdeal : Ideal B where
  carrier := {b | ∃ s ∈ Sm, ∃ x ∈ 𝔭, f s * b = f x}
  add_mem' := by
    rintro a b ⟨s, hs, x, hx, h⟩ ⟨t, ht, y, hy, h'⟩
    refine ⟨s * t, Sm.mul_mem hs ht, t * x + s * y,
      𝔭.add_mem (𝔭.mul_mem_left _ hx) (𝔭.mul_mem_left _ hy), ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨1, Sm.one_mem, 0, 𝔭.zero_mem, by simp⟩
  smul_mem' := by
    rintro c b ⟨s, hs, x, hx, h⟩
    obtain ⟨t, ht, z, hz⟩ := hloc c
    refine ⟨t * s, Sm.mul_mem ht hs, z * x, 𝔭.mul_mem_left _ hx, ?_⟩
    rw [smul_eq_mul, map_mul, map_mul, ← hz, ← h]
    ring

theorem mem_locIdeal {b : B} : b ∈ locIdeal f Sm 𝔭 hloc ↔ ∃ s ∈ Sm, ∃ x ∈ 𝔭, f s * b = f x := Iff.rfl

variable {f Sm 𝔭} (hf : Function.Injective f) [h𝔭 : 𝔭.IsPrime] (hS : ∀ s ∈ Sm, s ∉ 𝔭)

include hf hS in
theorem comap_locIdeal : (locIdeal f Sm 𝔭 hloc).comap f = 𝔭 := by
  ext x
  constructor
  · rintro ⟨s, hs, y, hy, h⟩
    rw [← map_mul] at h
    have hm : s * x ∈ 𝔭 := (hf h) ▸ hy
    rcases h𝔭.mem_or_mem hm with h1 | h1
    · exact absurd h1 (hS s hs)
    · exact h1
  · intro hx
    exact ⟨1, Sm.one_mem, x, hx, by rw [map_one, one_mul]⟩

end LocIdeal

end RamanujanPetersson.EtPi1Geo


end

-- ===== S4.Def_RP_EtPi1Geo_ICP =====
section

/-!
# S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart

`IC`'s `locIdeal` restated with target the generic pro-chart `proChart A K R0`, so that concrete instances
(`𝔽_q(T)`) unify first-order with the pro-chart's own `Semiring`/`Mul` paths (`locIdeal`'s `CommRing`-derived
`Ideal` type does not unify with them at instance transparency).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {C : Type} [CommRing C] (f : C →+* proChart A K R0) (Sm : Submonoid C) (𝔭 : Ideal C)
  (hloc : ∀ b : proChart A K R0, ∃ s ∈ Sm, ∃ y : C, f s * b = f y)

/-- `Q.inertia` for pro-chart ideals, elaborated generically (`Ideal.inertia` needs a `Ring` path that does not
unify with a concrete pro-chart's `Semiring` at instance transparency). -/
abbrev inertiaP (Q : Ideal (proChart A K R0)) : Subgroup (Pi1 A K) := Q.inertia (Pi1 A K)

end RamanujanPetersson.EtPi1Geo

end


end


