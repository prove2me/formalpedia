-- Prove2me | Definitions.hex_d1.hex_2a.Def_RPLib_FX_EtArtinVan_002
-- name    : RPLib_FX_EtArtinVan_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T04:42:51.288393+00:00
-- url     : https://prove2.me/theorems/d12a21b5-53b9-5861-912b-f79e1b5f0f61
-- title:
--   Artin vanishing for lisse étale sheaves on the affine line, library file 002
-- statement:
--   File 002 of the library for Artin vanishing of lisse étale sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
--   * `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
--   * `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
--   * `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
--   * `S4.Def_RP_EtCompact_FixFld`: S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
--   * `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
--   * `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
--   * `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
--   * `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
--   * `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
--   * `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
--   * `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtPBC_A_LocRep`: S4-EtPBC-A, M2 F6a: local representation of a section of `ι^* π_* C`
--   * `S4.Def_RP_EtPBC_A_FGS`: S4-EtPBC-A, R2(a,b): sections over compact etale objects, and local lifts on the whole fibre
--   * `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
--   * `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
--   * `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
--   * `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
--   * `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
--   * `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
--   * `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
--
--   **Formalization note.** One file of a library formalizing the vanishing $H^n(\mathbb{A}^1_k, G) = 0$ for $n \ge 2$ and $G$ a lisse étale sheaf of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`; $H^n = \operatorname{Ext}^n(\Lambda_X, G)$), $k$ an algebraic closure of a finite field and $\ell^m \Lambda = 0$ with $\ell$ invertible in $k$: Galois covers and the sheaves $F_V$ attached to representations, cohomology of finite étale pushforwards, $H^2(\operatorname{Spec} B, \Lambda) = 0$ for Dedekind $B$ with $\ell$-divisible class group, and the $\ell$-divisibility of the class group of the integral closure of $k[X]$ in a finite separable extension of $k(X)$. It builds on the curve and Jacobian libraries (`RPLib_F2_*`, `RPLib_FX_GOSC_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé X (cohomological dimension of curves), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, Arcata (cohomology of curves); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_1a.hex_ab.Def_RPLib_F2_008
import Definitions.hex_67.hex_8e.Def_RPLib_F2_020

/-!
# Artin vanishing for lisse étale sheaves on the affine line, library file 002

Declarations of the formalization of H^n(A^1_k, G) = 0 (n >= 2) for lisse étale sheaves G of Λ-modules
on the affine line over an algebraic closure k of a finite field (l^m Λ = 0, l invertible in k): Galois
covers and induced sheaves F_V, finite étale pushforward, H^2 of Dedekind schemes with l-divisible class
group, and the l-divisibility of class groups of integral closures of k[X], re-hosted declaration by
declaration from the library modules below, on top of the curve and Jacobian libraries RPLib_F2_* and
RPLib_FX_GOSC_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_LerayG`: S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)
* `S4.Def_RP_EtCompact_KumForm`: S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)
* `S4.Def_RP_EtCompact_GenPt`: S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)
* `S4.Def_RP_EtCompact_Cartan`: S4-EtCompact: Cartan's lemma (O8c (B), file C5b)
* `S4.Def_RP_EtCompact_FixFld`: S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtCompact_CurveAll`: S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`
* `S4.Def_RP_EtArtinVan_ClDiv`: S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is
* `S4.Def_RP_EtArtinVan_KumLoc`: S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)
* `S4.Def_RP_EtArtinVan_KumCl`: S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group
* `S4.Def_RP_EtArtinVan_DedA`: S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`
* `S4.Def_RP_EtArtinVan_Desc1`: S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants
* `S4.Def_RP_EtArtinVan_Desc2`: S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group
* `S4.Def_RP_EtArtinVan_Desc3`: S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtPBC_A_LocRep`: S4-EtPBC-A, M2 F6a: local representation of a section of `ι^* π_* C`
* `S4.Def_RP_EtPBC_A_FGS`: S4-EtPBC-A, R2(a,b): sections over compact etale objects, and local lifts on the whole fibre
* `S4.Def_RP_EtPBC_A_O2Fl`: S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero
* `S4.Def_RP_EtPBC_A_O2Tr1`: S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open
* `S4.Def_RP_EtCompact_ParSuf`: S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary
* `S4.Def_RP_EtPBC_A_O2Sh1`: S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree
* `S4.Def_RP_EtArtinVan_FreeH`: S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`
* `S4.Def_RP_EtArtinVan_Ind`: S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`
* `S4.Def_RP_EtArtinVan_IndIso`: S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_LerayG =====
section

/-!
# S4-EtCompact, part 40: a two-row Leray argument for `g_*` (CC4, formal part)

Generic part (`LerayG`): `adj : L ⊣ R` between abelian categories, `L` preserving monomorphisms, `eAB : L A ≅ B`.
For `N : D` with injective presentation `N ↪ I ↠ Qt N`:
* `R1 R N := coker(R I → R (Qt N))` (`= R¹R N`), short exact `presA : 0 → R N → R I → C → 0` and
  `presB : 0 → C → R (Qt N) → R1 → 0`;
* `lift_push`: lifting `A`-sections along `R φ` from lifting `B`-sections along `φ`.
Under `hη : Ext²(B, -) = 0` and `hR : R1 R (Qt M) = 0` for all `M` (`R²R = 0`):
* **`H_push_Qt_eq_zero`**: `Ext^(m+1)(A, R (Qt M)) = 0`;
* **`H_push_eq_zero_of_R1`**: `Ext^(n+3)(A, R N) = 0` if `Ext^(n+1)(A, R1 R N) = 0`;
* **`H_push_two_eq_zero`**: `Ext²(A, R N) = 0` if every `A`-section of `R1 R N` lifts to `R (Qt N)`.
Specialised to `pull g ⊣ push g`, `A = Λ_X`, `B = Λ_Y` (étale cohomology `H Λ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

variable [R.PreservesZeroMorphisms]

variable [L.PreservesMonomorphisms]

variable {A : C} {B : D} (eAB : L.obj A ≅ B)

include adj eAB in
/-- **Lifting `A`-sections along `R φ`** from lifting `B`-sections along `φ`. -/
theorem lift_push {F F' : D} (φ : F ⟶ F') (h : ∀ b : B ⟶ F', ∃ a : B ⟶ F, a ≫ φ = b)
    (b : A ⟶ R.obj F') : ∃ a : A ⟶ R.obj F, a ≫ R.map φ = b := by
  obtain ⟨a', ha'⟩ := h (eAB.inv ≫ (adj.homEquiv _ _).symm b)
  refine ⟨adj.homEquiv _ _ (eAB.hom ≫ a'), ?_⟩
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc, ha', Iso.hom_inv_id_assoc,
    Equiv.apply_symm_apply]

end LerayG

open RamanujanPetersson.EtSheaves

universe u

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_KumForm =====
section

/-!
# S4-EtCompact, part 56: Kummer arithmetic for the local step (F7e1 of plan v5)

`ζ` a primitive `d`-th root of unity in a field `Ω`, `σ ∈ Aut_K(Ω)`.

* `dlog_mul_of`, `dlog_pow_of` (on `d`-th roots of unity), `ratio_pow_eq_one`;
* **`root_twist_pow`**: from `t c = v π^n`, `γ^d = c`, `ϖ^d = π`: `(γ t / ϖ^n)^d = v t^(d-1)`;
* **`dlog_twist`**: `dlog(σβ/β) = dlog(σγ/γ) - n dlog(σϖ/ϖ)` for `β = γ t / ϖ^n` with `σ t = t`;
* **`sum_twist`**: on a `d`-torsion group, `∑ (a i - n i b).val • e i = ∑ (a i).val • e i - b.val • ∑ n i • e i`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.KumForm

open RamanujanPetersson.Kummer

section Dlog

end Dlog

section Twist

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {d : ℕ} [NeZero d] {ζ : Ω} (hζ : IsPrimitiveRoot ζ d)

theorem ratio_pow_eq_one (σ : Ω ≃ₐ[K] Ω) {z : Ω} (hz : z ≠ 0) (h : σ (z ^ d) = z ^ d) : (σ z / z) ^ d = 1 := by
  rw [div_pow, ← map_pow, h, div_self (pow_ne_zero _ hz)]

theorem root_twist_pow {γ t ϖ c v π : Ω} (n : ℕ) (hπ : π ≠ 0) (hγ : γ ^ d = c) (hϖ : ϖ ^ d = π)
    (hrel : t * c = v * π ^ n) : (γ * t / ϖ ^ n) ^ d = v * t ^ (d - 1) := by
  obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne d)).symm⟩
  have hd1 : d - 1 = e := by omega
  rw [hd1, div_pow, mul_pow, hγ, ← pow_mul, mul_comm n d, pow_mul, hϖ, div_eq_iff (pow_ne_zero _ hπ), he]
  linear_combination t ^ e * hrel

end Twist

section Sum

variable {M : Type*} [AddCommGroup M] {d : ℕ} [NeZero d]

theorem val_nsmul_eq (hd : ∀ v : M, d • v = 0) (z : ZMod d) (v : M) :
    z.val • v = (letI := AddCommGroup.zmodModule hd; z • v) := by
  let _ := AddCommGroup.zmodModule hd
  rw [← Nat.cast_smul_eq_nsmul (ZMod d), ZMod.natCast_zmod_val]

theorem sum_twist (hd : ∀ v : M, d • v = 0) {k : ℕ} (a : Fin k → ZMod d) (n : Fin k → ℕ) (b : ZMod d)
    (e : Fin k → M) :
    ∑ i, (a i - n i * b).val • e i = ∑ i, (a i).val • e i - b.val • ∑ i, n i • e i := by
  let _ := AddCommGroup.zmodModule hd
  simp only [val_nsmul_eq hd]
  have hn : ∀ i, n i • e i = (n i : ZMod d) • e i := fun i => (Nat.cast_smul_eq_nsmul (ZMod d) (n i) (e i)).symm
  simp only [hn, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, mul_comm b]

end Sum

end RamanujanPetersson.EtCompact.KumForm

end

end

-- ===== S4.Def_RP_EtCompact_GenPt =====
section

/-!
# S4-EtCompact, part 39: `H^(n+2)` of `C₁` points and of the generic point of `A¹` (CC2d)

* `isC1_of_ringEquiv`: `C₁` transfers along ring isomorphisms;
* **`pt_H_eq_zero_of_C1`**: on `X ≅ Spec κ` with `κ` a `C₁` field containing a primitive `ℓ`-th root of unity
  (`ℓ ≠ char κ`) and `ℓ^m = 0` in `Λ`: `H^(n+2)(X, F) = 0` (`hypL_gal` + `pt_H_eq_zero_of_hypL`);
* `H_ptOf_eq_zero_of_C1`: the same on `Spec κ(y)` for a point `y` with `C₁` residue field;
* `isC1_genField_polynomial`: `κ(η)` of `A¹_k = Spec k[X]` is `C₁` (Tsen, `κ(η) ≅ k(X)`), and
  **`H_genPt_eq_zero`**: `H^(n+2)(Spec κ(η), F) = 0` for `k` algebraically closed, `ℓ ≠ char k`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.Tsen

universe u

/-- `C₁` transfers along a ring isomorphism. -/
theorem isC1_of_ringEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (hK : IsC1 K) : IsC1 L := by
  let _ : Algebra K L := e.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic K L := ⟨fun x => by
    have h : algebraMap K L (e.symm x) = x := e.apply_symm_apply x
    exact h ▸ isAlgebraic_algebraMap _⟩
  exact hK.of_algebraic

section Point

end Point

section Generic

variable (k : Type) [Field k] [IsAlgClosed k]

/-- A primitive `ℓ`-th root of unity in an algebraically closed field with `ℓ ≠ 0`. -/
theorem exists_isPrimitiveRoot_of_ne {l : ℕ} [NeZero l] (hl : (l : k) ≠ 0) : ∃ ζ : k, IsPrimitiveRoot ζ l := by
  have : NeZero (l : k) := ⟨hl⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic l k) (degree_cyclotomic_pos l k (NeZero.pos l)).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).1 hζ⟩

end Generic

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_Cartan =====
section

/-!
# S4-EtCompact: Cartan's lemma (O8c (B), file C5b)

**`H_eq_zero_of_cechExact`**: on an affine scheme `Y`, an etale sheaf `F` that is Cech-exact on surjective arrows
between affine etale objects (`CechExact Λ F`) has `H^(n+1)(Y, F) = 0` for all `n`.

Proof: embed `F` into the injective, Cech-exact sheaf `god Λ F`; the quotient `Q` is Cech-exact (`cechExact_X₃`), global
sections of `god Λ F → Q` are surjective (`sections_surj`), so `H¹(F) = 0`, and `H^(n+2)(F) ≅ H^(n+1)(Q)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtCompact.Cech

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- `0 → A → B → B / A → 0` for a monomorphism `A ⟶ B`. -/
abbrev cokSC {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) : ShortComplex C :=
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

theorem cokSC_shortExact {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) [Mono f] :
    (cokSC f).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)

end RamanujanPetersson.EtCompact.Cech

end

end

-- ===== S4.Def_RP_EtCompact_FixFld =====
section

/-!
# S4-EtCompact, part 47: elements fixed by the stabiliser of an embedding (F4a of plan v5)

`A` a domain with fraction field `K`, `Ω/K` Galois, `B` an `A`-algebra and `φ : B →ₐ[A] Ω`.

* **`exists_mul_eq_of_fixed`**: if `x ∈ Ω` is fixed by every `σ ∈ Gal(Ω/K)` with `σ ∘ φ = φ`, then `x * s = φ c` for
  some `c ∈ B` and `0 ≠ s ∈ A` (the fixed field of the stabiliser is `K(φ B) = K[φ B]`, by infinite Galois theory
  and algebraicity);
* `algebraMap_ne_zero`: `s ≠ 0` in `A` stays nonzero in `Ω`;
* `exists_pow_eq_of_fixed`: a unit `β` whose `N`-th power is so fixed becomes, after multiplying by some `0 ≠ s ∈ A`,
  an `N`-th root of an element of `φ B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtCompact.FixFld

variable {A K Ω B : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [CommRing B] [Algebra A B]

include K in
theorem algebraMap_ne_zero {s : A} (hs : s ≠ 0) : algebraMap A Ω s ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A K Ω]
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hs)

variable (K) in
/-- The elements `x` with `x * s = φ c` (`0 ≠ s ∈ A`, `c ∈ B`) form a `K`-subalgebra containing `φ B`. -/
theorem mem_of_mem_adjoin (φ : B →ₐ[A] Ω) {x : Ω} (hx : x ∈ Algebra.adjoin K (Set.range φ)) :
    ∃ c : B, ∃ s : A, s ≠ 0 ∧ x * algebraMap A Ω s = φ c := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨c, 1, one_ne_zero, by rw [map_one, mul_one]⟩
  | algebraMap r =>
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) r
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    refine ⟨algebraMap A B a, s, hs0, ?_⟩
    rw [φ.commutes, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      div_mul_cancel₀ _ (algebraMap_ne_zero (K := K) hs0)]
  | add x y _ _ hx hy =>
    obtain ⟨c₁, s₁, hs₁, h₁⟩ := hx
    obtain ⟨c₂, s₂, hs₂, h₂⟩ := hy
    refine ⟨c₁ * algebraMap A B s₂ + c₂ * algebraMap A B s₁, s₁ * s₂, mul_ne_zero hs₁ hs₂, ?_⟩
    simp only [map_add, map_mul, φ.commutes, ← h₁, ← h₂]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c₁, s₁, hs₁, h₁⟩ := hx
    obtain ⟨c₂, s₂, hs₂, h₂⟩ := hy
    refine ⟨c₁ * c₂, s₁ * s₂, mul_ne_zero hs₁ hs₂, ?_⟩
    simp only [map_mul, ← h₁, ← h₂]
    ring

/-- **Fixed elements of the stabiliser of `φ`** lie in `K[φ B]`: `x * s = φ c`. -/
theorem exists_mul_eq_of_fixed [IsGalois K Ω] (φ : B →ₐ[A] Ω) (x : Ω)
    (hx : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c, σ (φ c) = φ c) → σ x = x) :
    ∃ c : B, ∃ s : A, s ≠ 0 ∧ x * algebraMap A Ω s = φ c := by
  let L : IntermediateField K Ω := IntermediateField.adjoin K (Set.range φ)
  have hxL : x ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    intro σ
    refine hx σ.1 (fun c => ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff L σ.1).1 σ.2 (φ c)
      (IntermediateField.subset_adjoin K _ ⟨c, rfl⟩)
  have hS : ∀ y ∈ Set.range φ, IsAlgebraic K y := fun y _ => Algebra.IsAlgebraic.isAlgebraic y
  have hxA : x ∈ Algebra.adjoin K (Set.range φ) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hS]
    exact hxL
  exact mem_of_mem_adjoin K φ hxA

end RamanujanPetersson.EtCompact.FixFld


end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

section Closed

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

include k

theorem locallyOfFiniteType_spec : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 (RingHom.finiteType_algebraMap.2 inferInstance)

end Closed

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtCompact_CurveAll =====
section

/-!
# S4-EtCompact, D2 (O7, curve part): `H^(n+3) = 0` on `A¹`, `G_m` for every sheaf; `H^(n+4)(P¹, -) = 0`

* `s1`, `s2`, **`ext_eq_zero_of_map`**: for `φ : F ⟶ G` with `Ext^(n+2)(A, ker φ) = Ext^(n+1)(A, coker φ) =
  Ext^(n+2)(A, G) = 0`, `Ext^(n+2)(A, F) = 0` (`0 → ker φ → F → im φ → 0`, `0 → im φ → G → coker φ → 0`);
* **`affine_H_add_three_eq_zero_all`**: `H^(n+3)(Spec A, F) = 0` for EVERY `F` (`A` noetherian integrally closed of
  dimension `≤ 1`, `H²(η, -) = 0`, `R²g_* = 0`, Galois-trivial closed points): `u = η_F : F ⟶ g_* g^* F` has kernel
  and cokernel supported on closed points (`GenUnit`), which are acyclic (`Cech.H_eq_zero_of_closed`);
* **`A1.H_add_three_eq_zero_all`**, **`Gm.H_add_three_eq_zero_all`** (`k = k̄`, `ℓ ≠ char k`, `ℓ^m Λ = 0`);
* **`P1.H_add_four_eq_zero_all`**: `H^(n+4)(P¹, G) = 0` for every `G` (Mayer-Vietoris).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

universe u

section Devissage

universe w v

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {F G : C} (φ : F ⟶ G)

/-- `0 → ker φ → F → im φ → 0`. -/
abbrev s1 : ShortComplex C :=
  ShortComplex.mk (kernel.ι φ) (Abelian.factorThruImage φ) (by
    rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac, Limits.zero_comp, kernel.condition])

end Devissage

section Curves

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArtinVan_ClDiv =====
section

/-!
# S4-EtArtinVan, part `ClDiv`: the class group of `Rfin` is divisible when `Pic⁰` is

For a function field `F / K(x)` over an algebraically closed `K`:
* `count_spanSingleton`: the `v`-adic count of the principal fractional ideal `(f)` is `ord_v f`;
* `classGroup_pow_surj`: if every class of `Pic⁰(F / K)` is `d`-divisible, so is every class of
  `ClassGroup (Rfin K F)` (the class of `I` comes from `Σ count_v(I)·v − deg·∞` in `Pic⁰`);
* `pow_surj_of_mulEquiv`, `classGroup_pow_surj_of_ringEquiv`: divisibility moves along ring isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace RamanujanPetersson.EtArtinVan.ClDiv

open RamanujanPetersson.Places (Rfin Rinf Place Divisor)
open RamanujanPetersson.JacComplete (PicK Pic0K clsK PrincK)

/-- `d`-divisibility moves along a multiplicative isomorphism. -/
theorem pow_surj_of_mulEquiv {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) {d : ℕ}
    (h : ∀ c : G, ∃ c', c' ^ d = c) (c : H) : ∃ c', c' ^ d = c := by
  obtain ⟨c', hc'⟩ := h (e.symm c)
  exact ⟨e c', by rw [← map_pow, hc', e.apply_symm_apply]⟩

/-- `d`-divisibility of the class group moves along a ring isomorphism. -/
theorem classGroup_pow_surj_of_ringEquiv {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) {d : ℕ} (h : ∀ c : ClassGroup R, ∃ c', c' ^ d = c) (c : ClassGroup S) :
    ∃ c', c' ^ d = c :=
  pow_surj_of_mulEquiv (ClassGroup.mulEquiv e) h c

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- The count of a principal fractional ideal is the order. -/
theorem count_spanSingleton (v : HeightOneSpectrum (Rfin K F)) {f : F} (hf : f ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (Rfin K F)⁰ f) = Places.ord v f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Rfin K F) f
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hB : algebraMap (Rfin K F) F b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Rfin K F) F)).2 hb0
  have hA : algebraMap (Rfin K F) F a ≠ 0 := by
    intro h0; rw [h0, zero_div] at hf; exact hf rfl
  have ha0 : a ≠ 0 := by rintro rfl; exact hA (map_zero _)
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    ← FractionalIdeal.spanSingleton_inv,
    FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.2 hA)
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.2 hB)),
    FractionalIdeal.count_inv, ← FractionalIdeal.coeIdeal_span_singleton,
    ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe F v (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]),
    FractionalIdeal.count_coe F v (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]),
    ← div_eq_mul_inv, PlacesK.ord_div v hA hB, PlacesK.ord_algebraMap v ha0,
    PlacesK.ord_algebraMap v hb0, sub_eq_add_neg]
  rfl

end RamanujanPetersson.EtArtinVan.ClDiv


end

-- ===== S4.Def_RP_EtArtinVan_KumLoc =====
section

/-!
# S4-EtArtinVan, DED-GLS part 1: local uniformisers (O3-LISSE (a), Dedekind form of `KumEt` / `LFq`)

* `LocGen x π`: `π ∈ x` generates `x` near `x` (`s * x ⊆ (π)` for some `s ∉ x`);
* `LocPow d y π`: near `y`, `π` is a unit times a `d`-th power (`π * s ^ n = w * t ^ d`, `s, w ∉ y`);
* `KumUnif A d`: every nonzero prime `x` has a `π` with `LocGen x π` and `LocPow d y π` at every other `y`
  (the class group of a Dedekind `A` is `d`-divisible: `div π = x + d D`);
* **`exists_mul_eq_unit_mul_pow'`**, **`exists_lf'`**: `KumEt.exists_mul_eq_unit_mul_pow` and `LFq.exists_lf` for a
  prime `x` with `LocGen x π` in place of `x = (π)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

/-- `π ∈ x` generates `x` near `x`. -/
def LocGen {A : Type*} [CommRing A] (x : Ideal A) (π : A) : Prop :=
  π ∈ x ∧ ∃ s : A, s ∉ x ∧ ∀ a ∈ x, s * a ∈ Ideal.span {π}

/-- Near `y`, `π` is a unit times a `d`-th power. -/
def LocPow {A : Type*} [CommRing A] (d : ℕ) (y : Ideal A) (π : A) : Prop :=
  ∃ (s w t : A) (n : ℕ), s ∉ y ∧ w ∉ y ∧ π * s ^ n = w * t ^ d

/-- Every nonzero prime has a local uniformiser that is a unit times a `d`-th power at every other prime. -/
def KumUnif (A : Type*) [CommRing A] (d : ℕ) : Prop :=
  ∀ x : PrimeSpectrum A, x.asIdeal ≠ ⊥ → ∃ π : A, LocGen x.asIdeal π ∧ ∀ y : PrimeSpectrum A, y ≠ x →
    LocPow d y.asIdeal π

section LF

variable {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra A B]
  [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]

/-- **Local factorisation** at a prime `w` over `x` with `LocGen x π`. -/
theorem exists_mul_eq_unit_mul_pow' (x : Ideal A) [x.IsPrime] (π : A) (hπx : LocGen x π) (w : Ideal B) [w.IsPrime]
    (hw : w.comap (algebraMap A B) = x) (hπ : algebraMap A B π ≠ 0) {a : B} (ha : a ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ w ∧ s ∉ w ∧ s * a = v * algebraMap A B π ^ n := by
  obtain ⟨hπmem, s₀, hs₀, hsx⟩ := hπx
  have : w.LiesOver x := ⟨hw.symm⟩
  let _ := Localization.AtPrime.algebraOfLiesOver x w
  have : Algebra.IsUnramifiedAt A w := Algebra.FormallyUnramified.comp A B (Localization.AtPrime w)
  have hm0 := ((Algebra.isUnramifiedAt_iff_map_eq A x w).mp inferInstance).2
  have hsu : IsUnit (algebraMap A (Localization.AtPrime w) s₀) := by
    rw [IsScalarTower.algebraMap_apply A B (Localization.AtPrime w)]
    refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w _).2 fun h => hs₀ ?_
    rw [← hw]
    exact h
  have hxπ : Ideal.map (algebraMap A (Localization.AtPrime w)) x =
      Ideal.span {algebraMap A (Localization.AtPrime w) π} := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a' ha'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hsx a' ha')
      rw [Ideal.mem_comap, Ideal.mem_span_singleton']
      refine ⟨algebraMap A (Localization.AtPrime w) c * ↑hsu.unit⁻¹, ?_⟩
      have h2 : algebraMap A (Localization.AtPrime w) c * algebraMap A (Localization.AtPrime w) π =
          algebraMap A (Localization.AtPrime w) s₀ * algebraMap A (Localization.AtPrime w) a' := by
        rw [← map_mul, ← map_mul, hc]
      calc algebraMap A (Localization.AtPrime w) c * ↑hsu.unit⁻¹ * algebraMap A (Localization.AtPrime w) π
          = (algebraMap A (Localization.AtPrime w) c * algebraMap A (Localization.AtPrime w) π) *
              ↑hsu.unit⁻¹ := by ring
        _ = algebraMap A (Localization.AtPrime w) a' := by
          rw [h2, mul_comm, ← mul_assoc]
          have h3 : (↑hsu.unit⁻¹ : Localization.AtPrime w) * algebraMap A (Localization.AtPrime w) s₀ = 1 := by
            exact hsu.val_inv_mul
          rw [h3, one_mul]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hπmem
  have hm : Ideal.span {algebraMap A (Localization.AtPrime w) π} = IsLocalRing.maximalIdeal _ :=
    hxπ.symm.trans hm0
  have hinj : Function.Injective (algebraMap B (Localization.AtPrime w)) :=
    IsLocalization.injective (Localization.AtPrime w) (Ideal.primeCompl_le_nonZeroDivisors w)
  have hprinc : (IsLocalRing.maximalIdeal (Localization.AtPrime w)).IsPrincipal := ⟨⟨_, hm.symm⟩⟩
  have ha' : algebraMap B (Localization.AtPrime w) a ≠ 0 := fun h => ha (hinj (h.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal (R := Localization.AtPrime w) hprinc
    (Ideal.span {algebraMap B (Localization.AtPrime w) a}) (by simpa using ha')
  rw [← hm, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hn
  obtain ⟨c, hc⟩ := hn
  obtain ⟨⟨v, s⟩, hvs⟩ := IsLocalization.surj w.primeCompl (↑c⁻¹ : Localization.AtPrime w)
  refine ⟨n, v, s, ?_, s.2, ?_⟩
  · intro hv
    have hu : IsUnit (algebraMap B (Localization.AtPrime w) v) := by
      rw [← hvs]; exact c⁻¹.isUnit.mul (IsLocalization.map_units (Localization.AtPrime w) s)
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime w) w v).mp hu hv
  · apply hinj
    have ha2 : algebraMap B (Localization.AtPrime w) a = algebraMap A (Localization.AtPrime w) π ^ n * ↑c⁻¹ := by
      rw [← hc, mul_assoc, Units.mul_inv, mul_one]
    rw [map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ha2, ← hvs]
    ring

end LF

section LFq

end LFq

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_KumCl =====
section

/-!
# S4-EtArtinVan, DED-GLS part 5: `KumUnif` from a `d`-divisible class group

`A` a Dedekind domain whose class group is `d`-divisible.

* `exists_mem_mul_eq`: for `E ≠ 0` and a prime `y`, some `t ∈ E` has `(t) = E G` with `G ⊄ y`;
* **`kumUnif_of_classGroup`**: `KumUnif A d`. For `x ≠ 0` take `F ⊄ x` with `x F^d = (π)`
  (`[F] = [x]^(-1/d)` moved off `x` by the lemma above); at `y ≠ x`, `(t) = F G` with `G ⊄ y` and `s₁ ∈ x \ y`
  give `π g = s₁ t^d` with `g ∉ y` (cancel `F^d` in `x F^d (g) = (s₁) F^d G^d`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open nonZeroDivisors

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

/-- Some `t ∈ E` has `(t) = E G` with `G ⊄ y`. -/
theorem exists_mem_mul_eq (E : Ideal A) (hE : E ≠ ⊥) (y : Ideal A) [y.IsPrime] :
    ∃ t ∈ E, ∃ G : Ideal A, Ideal.span {t} = E * G ∧ ¬ G ≤ y := by
  have hlt : E * y < E := by
    refine lt_of_le_of_ne (Ideal.mul_le_inf.trans inf_le_left) fun h => (‹y.IsPrime›).ne_top ?_
    have h2 : E * y = E * ⊤ := by rw [Ideal.mul_top]; exact h
    exact mul_left_cancel₀ hE h2
  obtain ⟨t, htE, hty⟩ := SetLike.exists_of_lt hlt
  obtain ⟨G, hG⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem E).2 htE)
  refine ⟨t, htE, G, hG, fun hGy => hty ?_⟩
  have h1 : t ∈ Ideal.span {t} := Ideal.subset_span rfl
  rw [hG] at h1
  exact Ideal.mul_mono_right hGy h1

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_DedA =====
section

/-!
# S4-EtArtinVan, DED-GLS (a): `H²(Spec B, Λ) = 0` for a Dedekind curve ring over `k = k̄`

`k` algebraically closed, `B` a Dedekind domain over `k` whose fraction field `L` is algebraic over `k(T)`,
`ℓ ≠ char k` prime, `ℓ^m = 0` in `Λ`.

* `pow_root`: `ℓ`-divisible groups are `ℓ^m`-divisible;
* `H_genPt_eq_zero_of_alg`: `H^(n+2)` of the generic point of `Spec B` vanishes (Tsen);
* **`H_two_eq_zero_of_alg`** (DED-GLS): if `ClassGroup B` is `ℓ`-divisible, `H²(Spec B, Λ) = 0`
  (`H_two_eq_zero_of_kumUnif` with `kumUnif_of_classGroup`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Ded

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Tsen

/-- `ℓ`-divisible monoids are `ℓ^m`-divisible. -/
theorem pow_root {G : Type*} [Monoid G] {l : ℕ} (h : ∀ c : G, ∃ c', c' ^ l = c) (m : ℕ) :
    ∀ c : G, ∃ c', c' ^ (l ^ m) = c := by
  induction m with
  | zero => exact fun c => ⟨c, by rw [pow_zero, pow_one]⟩
  | succ m ih =>
    intro c
    obtain ⟨c₁, hc₁⟩ := h c
    obtain ⟨c₂, hc₂⟩ := ih c₁
    exact ⟨c₂, by rw [pow_succ, pow_mul, hc₂, hc₁]⟩

end RamanujanPetersson.EtArtinVan.Ded

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc1 =====
section

/-!
# S4-EtArtinVan, part `Desc1`: a finite extension of `k(X)` descends to a finite field of constants

`k` is algebraic over a field `Fp`; `Ω = (k(X))^alg`, `x = X ∈ Ω`. For an intermediate field `E ⊆ k`:
* `transcendental_xO`: `x` is transcendental over `E`; `ratE E : E(X) →ₐ[E] Ω`, `X ↦ x`;
* `ratE_poly`: `ratE` agrees with `k(X) → Ω` on polynomials with coefficients in `E`;
* `exists_level`: every polynomial over `k(X)` has its image in `Ω[X]` lifted to `E(X)` for a finite `E / Fp`;
* `exists_desc`: a finite separable `L / k(X)` inside `Ω` is `k(X)⟮α⟯` with `α` a root of a monic separable
  polynomial over `E(X)`, `E / Fp` finite.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

/-- The coordinate `x` of `Ω = (k(X))^alg`. -/
noncomputable abbrev xO (k : Type) [Field k] : AlgebraicClosure (RatFunc k) :=
  algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) RatFunc.X

theorem transcendental_xO (E : IntermediateField Fp k) : Transcendental E (xO k) := by
  have h1 : Transcendental k (xO k) :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective).2
      RatFunc.transcendental_X
  intro h
  exact h1 (h.tower_top (L := k))

/-- `E(X) → Ω`, `X ↦ x`. -/
noncomputable def ratE (E : IntermediateField Fp k) : RatFunc E →ₐ[E] AlgebraicClosure (RatFunc k) :=
  JacComplete.ratHom E (transcendental_xO E)

theorem algebraMap_poly_eq_aeval (q : k[X]) :
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) q) = aeval (xO k) q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k (RatFunc k) (AlgebraicClosure (RatFunc k)))
    (RatFunc.X : RatFunc k) q
  rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h
  exact h.symm

theorem ratE_poly (E : IntermediateField Fp k) (p : E[X]) :
    ratE E (algebraMap E[X] (RatFunc E) p) =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) (p.map (algebraMap E k))) := by
  rw [algebraMap_poly_eq_aeval, aeval_map_algebraMap, ratE, JacComplete.ratHom_algebraMap]

theorem lifts_of_coeff (E : IntermediateField Fp k) {q : k[X]} (hq : ∀ n, q.coeff n ∈ E) :
    q ∈ Polynomial.lifts (algebraMap E k) :=
  (Polynomial.lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, hq n⟩, rfl⟩

theorem mem_range_ratE (E : IntermediateField Fp k) {c : RatFunc k} (hn : ∀ n, c.num.coeff n ∈ E)
    (hd : ∀ n, c.denom.coeff n ∈ E) :
    algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) c ∈ Set.range (ratE E) := by
  obtain ⟨p, hp⟩ := lifts_of_coeff E hn
  obtain ⟨q, hq⟩ := lifts_of_coeff E hd
  rw [coe_mapRingHom] at hp hq
  refine ⟨algebraMap E[X] (RatFunc E) p / algebraMap E[X] (RatFunc E) q, ?_⟩
  rw [map_div₀, ratE_poly, ratE_poly, hp, hq, ← map_div₀, RatFunc.num_div_denom]

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc2 =====
section

/-!
# S4-EtArtinVan, part `Desc2`: the descended function field and its geometric class group

For `E ⊆ k` and `α ∈ Ω = (k(X))^alg` (scoped instances `E(X) → Ω` by `ratE`, `E[X] → Ω`):
* `Fun E α := E(X)⟮α⟯ ⊆ Ω`, with the function-field package over `E` (towers `towerFunPR`, `towerFunEP`);
* `classGroup_fbar`: for `KF` the constant field of `Fun E α` and `l ≠ char`, every class of
  `ClassGroup (Rfin k̄ (Fun · k̄))` (inside `Ω`) is an `l`-th power (`pic0K_divisible` + `ClDiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

variable {Fp : Type} [Field Fp] {k : Type} [Field k] [Algebra Fp k]

noncomputable scoped instance algRat (E : IntermediateField Fp k) :
    Algebra (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  (ratE E).toRingHom.toAlgebra

theorem algebraMap_rat (E : IntermediateField Fp k) :
    algebraMap (RatFunc E) (AlgebraicClosure (RatFunc k)) = (ratE E).toRingHom := rfl

scoped instance towerRat (E : IntermediateField Fp k) :
    IsScalarTower E (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  IsScalarTower.of_algebraMap_eq fun c => ((ratE E).commutes c).symm

noncomputable scoped instance algPoly (E : IntermediateField Fp k) :
    Algebra E[X] (AlgebraicClosure (RatFunc k)) :=
  ((algebraMap (RatFunc E) (AlgebraicClosure (RatFunc k))).comp (algebraMap E[X] (RatFunc E))).toAlgebra

scoped instance towerPolyRat (E : IntermediateField Fp k) :
    IsScalarTower E[X] (RatFunc E) (AlgebraicClosure (RatFunc k)) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The descended function field `E(X)⟮α⟯ ⊆ Ω`. -/
noncomputable abbrev Fun (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IntermediateField (RatFunc E) (AlgebraicClosure (RatFunc k)) := (RatFunc E)⟮α⟯

scoped instance towerFunPR (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) :
    IsScalarTower E[X] (RatFunc E) (Fun E α) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem functionField_Fun (E : IntermediateField Fp k) {α : AlgebraicClosure (RatFunc k)}
    (hα : IsIntegral (RatFunc E) α) : FunctionField E (Fun E α) :=
  IntermediateField.adjoin.finiteDimensional hα

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc3 =====
section

/-!
# S4-EtArtinVan, part `Desc3`: `k ≃ k̄` and `F̄ = L` inside `Ω`

* generic: `isIntegral_of_pow_eq_self`, `exists_pow_eq_self`, `exists_algebraMap_eq_of_isIntegral`,
  `integralClosureEquiv` (integral closures along compatible ring isomorphisms);
* `kbar_eq_range`: `k̄ = alg. closure of KF in Ω` is the image of `k`; `sigmaK : k ≃+* k̄`;
* `mem_Fbar_iff`: `F̄ = Fun · k̄` and `L` have the same elements of `Ω`;
* the final `classGroup_div` is in `Desc4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

/-- An element with `z ^ N = z`, `N ≥ 2`, is integral over any field. -/
theorem isIntegral_of_pow_eq_self {K A : Type*} [Field K] [CommRing A] [Algebra K A] {z : A} {N : ℕ}
    (hN : 2 ≤ N) (h : z ^ N = z) : IsIntegral K z := by
  refine ⟨X ^ N - X, monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < N)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, h, sub_self]

/-- An element integral over a finite field satisfies `z ^ N = z` for some `N ≥ 2`. -/
theorem exists_pow_eq_self {K A : Type*} [Field K] [Fintype K] [Field A] [Algebra K A] {z : A}
    (hz : IsIntegral K z) : ∃ N, 2 ≤ N ∧ z ^ N = z := by
  haveI : FiniteDimensional K K⟮z⟯ := adjoin.finiteDimensional hz
  haveI : Finite K⟮z⟯ := Module.finite_of_finite K
  letI : Fintype K⟮z⟯ := Fintype.ofFinite _
  refine ⟨Fintype.card K⟮z⟯, Fintype.one_lt_card, ?_⟩
  have h := FiniteField.pow_card (⟨z, mem_adjoin_simple_self K z⟩ : K⟮z⟯)
  exact congrArg Subtype.val h

/-- Over an algebraically closed `k`, an integral element is in the image of `k`. -/
theorem exists_algebraMap_eq_of_isIntegral {k A : Type*} [Field k] [IsAlgClosed k] [Field A] [Algebra k A]
    {z : A} (hz : IsIntegral k z) : ∃ c, algebraMap k A c = z := by
  haveI : FiniteDimensional k k⟮z⟯ := adjoin.finiteDimensional hz
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮z⟯)).2
    ⟨z, mem_adjoin_simple_self k z⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- Integral closures along compatible ring isomorphisms. -/
noncomputable def integralClosureEquiv {R₁ R₂ S₁ S₂ : Type*} [CommRing R₁] [CommRing R₂] [CommRing S₁]
    [CommRing S₂] [Algebra R₁ S₁] [Algebra R₂ S₂] (φ : R₁ ≃+* R₂) (e : S₁ ≃+* S₂)
    (h : (algebraMap R₂ S₂).comp φ.toRingHom = e.toRingHom.comp (algebraMap R₁ S₁)) :
    integralClosure R₁ S₁ ≃+* integralClosure R₂ S₂ :=
  have h' : (algebraMap R₁ S₁).comp φ.symm.toRingHom = e.symm.toRingHom.comp (algebraMap R₂ S₂) := by
    ext r
    have := congrArg (fun f => e.symm (f (φ.symm r))) h
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at this
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact this.symm
  { toFun := fun a => ⟨e a.1, IsIntegral.map_of_comp_eq φ.toRingHom e.toRingHom h a.2⟩
    invFun := fun b => ⟨e.symm b.1, IsIntegral.map_of_comp_eq φ.symm.toRingHom e.symm.toRingHom h' b.2⟩
    left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
    right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1)
    map_mul' := fun a b => Subtype.ext (map_mul e a.1 b.1)
    map_add' := fun a b => Subtype.ext (map_add e a.1 b.1) }

/-- Every element of `k` (algebraic over a finite field) satisfies `c ^ N = c`. -/
theorem exists_pow_eq_self_k (Fp : Type) [Field Fp] [Fintype Fp] {k : Type} [Field k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] (c : k) : ∃ N, 2 ≤ N ∧ c ^ N = c :=
  exists_pow_eq_self (K := Fp) (Algebra.IsIntegral.isIntegral c)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Fixed

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem ratE_mem (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (r : RatFunc E) :
    ratE E r ∈ L := by
  rw [← RatFunc.num_div_denom r, map_div₀, ratE_poly, ratE_poly]
  exact div_mem (IntermediateField.algebraMap_mem L _) (IntermediateField.algebraMap_mem L _)

end Fixed

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem coe_algebraMap_L (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (p : k[X]) :
    ((algebraMap k[X] L p : L) : AlgebraicClosure (RatFunc k)) =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (RatFunc k) p) := by
  rw [← IsScalarTower.algebraMap_apply]; rfl

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtPBC_A_LocRep =====
section

/-!
# S4-EtPBC-A, M2 F6a: local representation of a section of `ι^* π_* C`

For `ι : X ⟶ P`, `π : Y ⟶ P`, `G = π_* C` (`C = constSh Λ Y M`) and `b : Λ_X ⟶ ι^* G`:
* `germ_elem`: germs along an arrow of the category of elements;
* **`exists_pullRep`**: near any geometric point `y` of `X` there are `W`, an etale `U ⟶ ι⁻¹ W` through `y` and
  `z ∈ C(π⁻¹ W)` with `b(1)|_U = η(z)|_U`;
* **`xi_of_pullRep`**: for such a representation, `ξ_{y'}(b)` at every geometric point `y'` through `U` is the germ
  of `z` at the corresponding point.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech

universe u

/-- Germs along an arrow of the category of elements of a point. -/
theorem germ_elem {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}} (Φ : (Z.smallEtaleTopology).Point)
    (F : (Z.Etale)ᵒᵖ ⥤ ModuleCat.{u} Λ) {j j' : Φ.fiber.Elements} (a : j' ⟶ j) (x : F.obj (op j.1)) :
    (Φ.toPresheafFiber j'.1 j'.2 F).hom ((F.map a.1.op).hom x) = (Φ.toPresheafFiber j.1 j.2 F).hom x :=
  (ConcreteCategory.congr_hom (Φ.toPresheafFiber_w a.1 j'.2 F) x).trans
    (congrArg (fun w => (Φ.toPresheafFiber j.1 w F).hom x) a.2)

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_FGS =====
section

/-!
# S4-EtPBC-A, R2(a,b): sections over compact etale objects, and local lifts on the whole fibre

* `exists_affine_refine'`: finite affine refinement of a covering sieve of a COMPACT etale object;
* `exists_cover_lift`: for an epimorphism `S.g` and a global section `q` of `S.X₃` on a compact `Y`, an affine etale
  surjection `V ⟶ Y` and a section of `S.X₂` over `V` lifting `q`;
* `isAffine_nv1`: `V ×_Y V` is affine when `V` is affine and `V ⟶ Y` is an affine morphism;
* `exists_common_rep'`, `exists_fib_at`, `exists_pullRepS`: local representation of a section of `ι^* G` over `U`;
* **`exists_fg_sec`**: a section `d` of `ι^* G` over a compact `U` is killed by every `p : G ⟶ Q` that kills
  finitely many sections `z x ∈ G(W x)` over affines.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite GrothendieckTopology Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech

universe u

section Refine

end Refine

/-- Common refinement of two germ representatives, compatible with the fibre element of the second. -/
theorem exists_common_rep' {Λ : Type u} [CommRing Λ] {Z : Scheme.{u}} (Φ : (Z.smallEtaleTopology).Point)
    (F : (Z.Etale)ᵒᵖ ⥤ ModuleCat.{u} Λ) {j₁ j₀ : Φ.fiber.Elements} (x₁ : F.obj (op j₁.1)) (x₀ : F.obj (op j₀.1))
    (h : (Φ.toPresheafFiber j₁.1 j₁.2 F).hom x₁ = (Φ.toPresheafFiber j₀.1 j₀.2 F).hom x₀) :
    ∃ (U : Z.Etale) (f₁ : U ⟶ j₁.1) (f₀ : U ⟶ j₀.1) (u : Φ.fiber.obj U), Φ.fiber.map f₀ u = j₀.2 ∧
      (F.map f₁.op).hom x₁ = (F.map f₀.op).hom x₀ := by
  have e4 := (germ_elem Φ F (IsCofiltered.minToLeft j₁ j₀) x₁).trans
    (h.trans (germ_elem Φ F (IsCofiltered.minToRight j₁ j₀) x₀).symm)
  obtain ⟨U, f, u, hu, hs⟩ := (Φ.toPresheafFiber_eq_iff' (IsCofiltered.min j₁ j₀).1
    (IsCofiltered.min j₁ j₀).2 _ _).1 e4
  refine ⟨U, f ≫ (IsCofiltered.minToLeft j₁ j₀).1, f ≫ (IsCofiltered.minToRight j₁ j₀).1, u, ?_, ?_⟩
  · rw [Functor.map_comp_apply, hu]
    exact (IsCofiltered.minToRight j₁ j₀).2
  · have c1 := ConcreteCategory.congr_hom (F.map_comp (IsCofiltered.minToLeft j₁ j₀).1.op f.op) x₁
    have c0 := ConcreteCategory.congr_hom (F.map_comp (IsCofiltered.minToRight j₁ j₀).1.op f.op) x₀
    exact c1.trans (hs.trans c0.symm)

section Gen

end Gen

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Fl =====
section

/-!
# S4-EtPBC-A, O2 (MV route), Fl: free sheaves are extensions by zero

For an etale `e : U ⟶ X` and `V : U.Etale`:
* `res e` is additive and exact (left and right adjoint);
* **`lshFreeIso`**: `Λ[e ∘ V] ≅ e_! Λ[V]`.
For `W : P.Etale`:
* **`freeLshIso`**: `Λ[W] ≅ e_! Λ_W` (`e = W.hom`);
* **`extFree`**: `Ext_P(Λ[W], F) ≃ H(W, F|_W)`, with `extFree_comp_mk₀` (natural in `F`) and `ext_free_eq_zero`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtPBC.EtMV

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

section Free

end Free

section GenFl

universe w₁ v₁ u₁ v₂ u₂

end GenFl

section Obj

variable {P : Scheme.{u}}

instance etale_hom (W : P.Etale) : Etale W.hom := W.prop

end Obj

end RamanujanPetersson.EtPBC.EtMV

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Tr1 =====
section

/-!
# S4-EtPBC-A, O2 M6b (O2Tr1): the trace section of a separated etale `W` of constant degree over an open

* `agr τ₁ τ₂`: for `τ₁ τ₂ : T ⟶ W` over `P` (`W` separated etale), the range of the pull-back of the diagonal of `W`
  along `(τ₁, τ₂)`: closed (`isClosed_agr`), and a fibre point `v` of `T` has `τ₁ v = τ₂ v` iff `fpt v ∈ agr τ₁ τ₂`
  (`mem_agr_iff`).
* **`exists_split_inj`**: for `x ∈ U₀` and `W` quasi-compact separated etale, an etale `T` over `U₀` with a point `t`
  over `x̄` and maps `τ p : T ⟶ W` (`p` in the fibre of `W` over `x̄`) with `τ p (t) = p`, pairwise distinct at every
  geometric point of `T`.
* `locSec τ = Σ_p τ_p^* taut`; `stalkFree_locSec_apply` (all coefficients of its germ are `1` where the `τ_p` biject
  onto the fibre); `stalkFree_injective`.
* **`exists_tr`**: if every geometric fibre of `W` over `U₀` has `n` points, there is a section `s ∈ Λ[W](U₀)` whose
  germ at every geometric point of `U₀` is the sum of all points of the fibre (the trace `Λ[U₀] ⟶ Λ[W]`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.EtTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.EtMV

universe u

variable {P : Scheme.{u}}

section Agr

variable {T W : P.Etale} (τ₁ τ₂ : T ⟶ W)

theorem agr_w : τ₁.left ≫ W.hom = τ₂.left ≫ W.hom :=
  (MorphismProperty.Over.w τ₁).trans (MorphismProperty.Over.w τ₂).symm

/-- **The agreement locus** of `τ₁, τ₂` (pull-back of the diagonal of `W`). -/
def agr : Set T.left :=
  Set.range (pullback.snd (pullback.diagonal W.hom) (pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂)))

theorem agr_eq : pullback.snd (pullback.diagonal W.hom) (pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂)) ≫ τ₁.left =
    pullback.snd (pullback.diagonal W.hom) (pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂)) ≫ τ₂.left := by
  have h := pullback.condition (f := pullback.diagonal W.hom) (g := pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂))
  have h1 := congrArg (· ≫ pullback.fst W.hom W.hom) h
  have h2 := congrArg (· ≫ pullback.snd W.hom W.hom) h
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst, pullback.lift_snd,
    Category.comp_id] at h1 h2
  exact h1.symm.trans h2

theorem mem_agr_of_comp_eq {S : Scheme.{u}} (g : S ⟶ T.left) (h : g ≫ τ₁.left = g ≫ τ₂.left) (s : S) :
    g s ∈ agr τ₁ τ₂ := by
  have hl : (g ≫ τ₁.left) ≫ pullback.diagonal W.hom = g ≫ pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      exact (congrArg (g ≫ ·) (pullback.lift_fst τ₁.left τ₂.left (agr_w τ₁ τ₂))).symm
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, h]
      exact (congrArg (g ≫ ·) (pullback.lift_snd τ₁.left τ₂.left (agr_w τ₁ τ₂))).symm
  refine ⟨pullback.lift (g ≫ τ₁.left) g hl s, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.lift_snd]

theorem comp_eq_of_range_sub {S : Scheme.{u}} (g : S ⟶ T.left) (hg : Set.range g ⊆ agr τ₁ τ₂) :
    g ≫ τ₁.left = g ≫ τ₂.left := by
  have hm := IsOpenImmersion.lift_fac
    (pullback.snd (pullback.diagonal W.hom) (pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂))) g hg
  rw [← hm, Category.assoc, Category.assoc, agr_eq]

variable [IsSeparated W.hom] in
theorem isClosed_agr : IsClosed (agr τ₁ τ₂) :=
  (pullback.snd (pullback.diagonal W.hom) (pullback.lift τ₁.left τ₂.left (agr_w τ₁ τ₂))).isClosedEmbedding.isClosed_range

end Agr

section Loc

end Loc

end RamanujanPetersson.EtPBC.EtTr

end

end

-- ===== S4.Def_RP_EtCompact_ParSuf =====
section

/-!
# S4-EtCompact, (c) T5a: `j_*` keeps an extension of `Λ_U` short exact when it is unramified at the boundary

* `map_shortExact_of_epi` (generic): a right adjoint keeps a short exact sequence short exact once the last map
  stays epi;
* `epi_push_stalk_range`: over `j u`, `j_* φ` is epi on stalks when `φ` is epi at `u` (`pushStkIso_natural`);
* `epi_push_stalk_bdry`: at a boundary point `s`, `(j_* g)_s̄` is epi once an `I_s`-fixed vector maps to `1`
  (`stalkEquivInert'`, `spHom'_natural`, every element of `(Λ_U)_η̄` is a multiple of `1`);
* **`epi_push`**: `j_* g` is epi when `g` is epi and every boundary point has an inertia-fixed lift of `1`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.ParSuf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

section Adj

/-- A right adjoint keeps a short exact sequence short exact once it keeps the last map epi. -/
theorem map_shortExact_of_epi {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms] {S : ShortComplex D} (hS : S.ShortExact)
    (hg : Epi (R.map S.g)) : (S.map R).ShortExact := by
  have : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
  have := hS.mono_f
  exact ShortComplex.ShortExact.mk' (hS.exact.map_of_mono_of_preservesKernel R hS.mono_f inferInstance)
    (R.map_mono S.f) hg

end Adj

section Range

end Range

section Bdry

end Bdry

end RamanujanPetersson.EtCompact.ParSuf

end

end

-- ===== S4.Def_RP_EtPBC_A_O2Sh1 =====
section

/-!
# S4-EtPBC-A, O2 M6 (O2Sh1): `π_*` is exact for a separated etale `π` of constant degree

* `shObj s`, `shι s`: a map `s : N ⟶ W` of etale `P`-schemes gives a sheet `N ⟶ N ×_P W` over `W`.
* `sheet_cover`: sheets that biject onto every geometric fibre cover `N ×_P W`; `sheet_sep`: distinct sheets
  do not meet; `shι_cancel`.
* **`push_epi`**: if `W` is quasi-compact separated etale over `P` with `n` points in every geometric fibre, then
  `push W.hom` preserves epimorphisms (stalk lifts on a splitting neighbourhood, glued over the sheets), and
  **`push_preservesFiniteColimits_of_deg`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtPBC.EtShap

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact.Cech RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.EtTr

universe u

variable {P : Scheme.{u}}

/-- Cones over finite wide cospans in a cofiltered category. -/
theorem exists_cone {C : Type*} [Category C] [IsCofiltered C] {ι : Type*} [Finite ι] (B : C) (N : ι → C)
    (g : ∀ i, N i ⟶ B) : ∃ (L : C) (c : L ⟶ B) (h : ∀ i, L ⟶ N i), ∀ i, h i ≫ g i = c := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨K⟩ := IsCofiltered.cone_nonempty (WidePullbackShape.wideCospan B N g)
  exact ⟨K.pt, K.π.app none, fun i => K.π.app (some i), fun i => K.w (WidePullbackShape.Hom.term i)⟩

section Sheet

variable {W N : P.Etale}

theorem sh_w (s : N ⟶ W) : s.left ≫ W.hom = N.hom := MorphismProperty.Over.w s

theorem sh_lift_w (s : N ⟶ W) : 𝟙 N.left ≫ N.hom = s.left ≫ W.hom := by
  rw [Category.id_comp, sh_w]

/-- The sheet given by `s : N ⟶ W`: `N`, etale over `W.left` through `s`. -/
def shObj (s : N ⟶ W) : W.left.Etale :=
  MorphismProperty.Over.mk ⊤ s.left
    (MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) s.left W.hom W.prop
      (by rw [sh_w]; exact N.prop))

end Sheet

section Lift

variable {W N : P.Etale}

theorem lift_comp_core {M : P.Etale} (c : M ⟶ N) (s : N ⟶ W) :
    c.left ≫ pullback.lift (𝟙 N.left) s.left (sh_lift_w s) =
      pullback.lift (𝟙 M.left) (c ≫ s).left (sh_lift_w (c ≫ s)) ≫
        pullback.lift (pullback.fst M.hom W.hom ≫ c.left) (pullback.snd M.hom W.hom)
          (by rw [Category.assoc, ← sh_w c, pullback.condition]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd]
    rfl

end Lift

end RamanujanPetersson.EtPBC.EtShap

end

end

-- ===== S4.Def_RP_EtArtinVan_FreeH =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b4): cohomology of `Λ^ι` from cohomology of `Λ`

* **`H_pi_eq_zero`**: on any scheme `Y`, `H^n(Y, Λ) = 0` gives `H^n(Y, (ι → Λ)_Y) = 0` for finite `ι`
  (`𝟙 = ∑ᵢ pᵢ ≫ jᵢ` on the constant sheaf and `Ext` is additive).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable {Y : Scheme.{0}} {Λ : Type} [CommRing Λ]

theorem sum_proj_single (ι : Type) [Fintype ι] [DecidableEq ι] :
    (∑ i : ι, ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => Λ) i) ≫
      ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i)) = 𝟙 (ModuleCat.of Λ (ι → Λ)) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun k => ?_)
  simp [ModuleCat.hom_sum, Pi.single_apply]

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Ind =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b), part 1: the norm epimorphism `F_{Ind V} ⟶ F_V`

`C` a finite Galois cover with group `G`, `ρ` a representation of `G` on `V`.

* `indRep`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)` (`Ind_1^G Res V`);
* `normMap`: `f ↦ ∑ τ, ρ τ (f τ)`, `G`-equivariant (`normMap_comm`), `normMap (Pi.single 1 v) = v`;
* **`epi_FVMap_norm`**: `FVMap (normMap) : F_{Ind V} ⟶ F_V` is an epimorphism (stalks at every geometric point are
  `normMap` up to `stalkFVAt`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]
  {V : Type} [AddCommGroup V] [Module Λ V]

/-- `Ind_1^G Res V`: `G` acting on `G → V` by `(σ f)(τ) = f(σ⁻¹ τ)`. -/
def indRep : Representation Λ C.G (C.G → V) where
  toFun σ := LinearMap.funLeft Λ V (fun τ => σ⁻¹ * τ)
  map_one' := by
    refine LinearMap.ext fun f => funext fun τ => ?_
    simp [LinearMap.funLeft]
  map_mul' σ μ := by
    refine LinearMap.ext fun f => funext fun τ => ?_
    simp [LinearMap.funLeft, mul_inv_rev, mul_assoc]

theorem indRep_apply (σ : C.G) (f : C.G → V) (τ : C.G) : indRep Λ σ f τ = f (σ⁻¹ * τ) := rfl

variable [Fintype C.G] (ρ : Representation Λ C.G V)

/-- The norm `f ↦ ∑ τ, ρ τ (f τ)`. -/
def normMap : (C.G → V) →ₗ[Λ] V where
  toFun f := ∑ τ, ρ τ (f τ)
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.smul_sum]

theorem normMap_apply (f : C.G → V) : normMap Λ ρ f = ∑ τ, ρ τ (f τ) := rfl

theorem normMap_single [DecidableEq C.G] (v : V) : normMap Λ ρ (Pi.single 1 v) = v := by
  rw [normMap_apply, Finset.sum_eq_single (1 : C.G)]
  · rw [Pi.single_eq_same, map_one, Module.End.one_apply]
  · intro τ _ hτ
    rw [Pi.single_eq_of_ne hτ, map_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem normMap_comm (σ : C.G) : normMap Λ ρ ∘ₗ indRep (C := C) (V := V) Λ σ = ρ σ ∘ₗ normMap Λ ρ := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, normMap_apply, normMap_apply, map_sum]
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [indRep_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul, Module.End.mul_apply]

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_IndIso =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b2): `F_{Ind V} ≅ SV`

`C` a Galois cover with group `G`, `V` a `Λ`-module, `indRep` the action of `G` on `G → V`.

* `bijective_proj`: an additive functor `E` of `Λ`-modules splits `E(ι → V)` as `ι → E V`;
* `cpt T τ`: the `τ`-component on sections of `(G → V)_X` over `T`; `cpt_bijective`, `cpt_map`, `cpt_th`;
* `tL_mul`, `tL_one`, `tE_mul`, `tE_one`: `1 × σ_Y` is an action;
* **`indIso : F_{Ind V} ≅ SV`** (the component at `1`), so `F_{Ind V} ≅ π_* π^* V_X`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Split

variable {Λ : Type} [CommRing Λ]

/-- An additive functor of `Λ`-modules takes `ι → V` to `ι → E V` (finite `ι`). -/
theorem bijective_proj (E : ModuleCat.{0} Λ ⥤ ModuleCat.{0} Λ) [E.Additive] (ι : Type) [Finite ι]
    (V : Type) [AddCommGroup V] [Module Λ V] :
    Function.Bijective (fun (s : E.obj (ModuleCat.of Λ (ι → V))) (i : ι) =>
      (E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i))).hom s) := by
  classical
  let f : ι → ModuleCat.{0} Λ := fun _ => ModuleCat.of Λ V
  let e : E.obj (ModuleCat.of Λ (ι → V)) ≅ ModuleCat.of Λ (ι → E.obj (ModuleCat.of Λ V)) :=
    E.mapIso (ModuleCat.biproductIsoPi f).symm ≪≫ E.mapBiproduct f ≪≫
      ModuleCat.biproductIsoPi (fun i => E.obj (f i))
  have hc : ∀ i, e.hom ≫ ModuleCat.ofHom (LinearMap.proj (R := Λ)
      (φ := fun _ : ι => E.obj (ModuleCat.of Λ V)) i) =
      E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i)) := by
    intro i
    have h1 : (ModuleCat.biproductIsoPi (fun i => E.obj (f i))).hom ≫
        ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => E.obj (ModuleCat.of Λ V)) i) =
        biproduct.π _ i := by
      rw [← ModuleCat.biproductIsoPi_inv_comp_π, Iso.hom_inv_id_assoc]
    simp only [e, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, h1,
      Functor.mapBiproduct_hom, biproduct.lift_π]
    rw [← E.map_comp, ModuleCat.biproductIsoPi_inv_comp_π]
  have hb : Function.Bijective e.hom.hom := (ConcreteCategory.isIso_iff_bijective e.hom).1 inferInstance
  have heq : (fun (s : E.obj (ModuleCat.of Λ (ι → V))) (i : ι) =>
      (E.map (ModuleCat.ofHom (LinearMap.proj (R := Λ) (φ := fun _ : ι => V) i))).hom s) = e.hom.hom := by
    funext s i
    rw [← hc i]
    rfl
  rw [heq]
  exact hb

end Split

end RamanujanPetersson.EtArtinVan.Lisse

end

end


