-- Prove2me | Definitions.hex_8f.hex_a2.Def_RPLib_FX_EtH2C_027
-- name    : RPLib_FX_EtH2C_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:23:40.581099+00:00
-- url     : https://prove2.me/theorems/8fa27be6-9948-5bd6-ab9b-654b55e353b9
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 027
-- statement:
--   File 027 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_f5.hex_e0.Def_RPLib_FX_EtH2C_013
import Definitions.hex_f6.hex_93.Def_RPLib_FX_EtH2C_015
import Definitions.hex_db.hex_4d.Def_RPLib_FX_EtH2C_023

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 027

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pres

end Pres

section HcSet

end HcSet

section SetExc

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- Extension by zero `H^n_c(S ∩ O) → H^n_c(S)`. -/
def extO (n : ℕ) : HcSet Λ (S ∩ (O : Set X)) F n →+ HcSet Λ S F n :=
  ((hcSetEquiv F (wvSet_cut hS) n).symm.toAddMonoidHom.comp (Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).f n)).comp
    (hcSetEquiv F (wvSet_U hS O) n).toAddMonoidHom

end SetExc

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

section Closed

end Closed

end General

section Point

variable {Y : Scheme.{u}} (y : Y)

variable (Λ : Type u) [CommRing Λ]

/-- **`H^(n+1)(Spec κ(y), G) = 0`** for algebraically closed `κ(y)`. -/
theorem H_ptOf_eq_zero [IsAlgClosed (Y.residueField y)] (G : EtSh Λ (Spec (Y.residueField y))) (n : ℕ)
    (e : H Λ G (n + 1)) : e = 0 :=
  have := gal_subsingleton (ptOf y)
  H_eq_zero_of_point (ptOf y) Λ G n e

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GmRoot =====
section

/-!
# S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m) = Gal(E/K)`.

* `LX.exists_root_X`: **`X^{1/N}` lies in `E`** (`N` invertible in `k`; `root_mem_maxUnram_of_dvd` with `M = K`,
  `X` a unit of `R`).
* `kchar_pow_left'`: `kchar (γ ^ j) = j • kchar γ`.
* **`LX.exists_kchar_eq_nsmul`**: for `k` algebraically closed, every Kummer character on `π₁(G_m)` is a multiple of
  the character of `X^{1/N}` (`α ^ N = c X^m b^N` by `dvd_ord_of_unram0` + units of `R`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Root

end Root

section KPow

end KPow

section Kum

variable {k : Type} [Field k] [IsAlgClosed k]

/-- **Kummer characters of `π₁(G_m)` are multiples of the character of `X^{1/N}`.** -/
theorem LX.exists_kchar_eq_nsmul {N : ℕ} [NeZero N] {ζ : maxUnram (LX k) (RatFunc k)} (hζ : IsPrimitiveRoot ζ N)
    (hζΓ : ∀ σ : Pi1 (LX k) (RatFunc k), σ ζ = ζ) {γ : (maxUnram (LX k) (RatFunc k))ˣ}
    (hγ : (γ : maxUnram (LX k) (RatFunc k)) ^ N = algebraMap (RatFunc k) _ RatFunc.X)
    {α : (maxUnram (LX k) (RatFunc k))ˣ} (hα : α ∈ rad (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) N) :
    ∃ m : ℕ, ∀ σ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), kchar hζ α σ = m • kchar hζ γ σ := by
  have hγr : γ ∈ rad (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) N := fun σ _ => by
    rw [hγ, AlgEquiv.commutes]
  obtain ⟨a, ha'⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := RatFunc k) (K := maxUnram (LX k) (RatFunc k))
    ((α : maxUnram (LX k) (RatFunc k)) ^ N)).2 (fun σ => hα σ (Subgroup.mem_top σ))
  have ha : algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) a = (α : maxUnram (LX k) (RatFunc k)) ^ N := ha'
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact α.ne_zero ((pow_eq_zero_iff (NeZero.ne N)).1 ha.symm)
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite (A := LX k) (K := RatFunc k)
    {((α : maxUnram (LX k) (RatFunc k)) : AlgebraicClosure (RatFunc k))}
    (fun x hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ (α : maxUnram (LX k) (RatFunc k)).2)
  have hαL : ((α : maxUnram (LX k) (RatFunc k)) : AlgebraicClosure (RatFunc k)) ∈ L :=
    hle (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  have haN : ((α : maxUnram (LX k) (RatFunc k)) : AlgebraicClosure (RatFunc k)) ^ N =
      algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) a := by
    rw [← IntermediateField.coe_pow, ← ha]
    rfl
  have hdvd := fun π hπ => dvd_ord_of_unram0 hL hαL haN ha0 π hπ
  obtain ⟨u, b, hab⟩ := exists_eq_unit_mul_pow (R := LX k) (RatFunc k) ha0 hdvd
  obtain ⟨c, m, hc, hu⟩ := LX.unit_eq k u
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos N)
  have hN0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne N)
  obtain ⟨m', hm'⟩ : ∃ m' : ℕ, (m' : ℤ) = m % N := ⟨(m % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg m hN0)⟩
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  -- `a = F ^ N * X ^ m'` with `F = d * b * X ^ (m / N)`
  have hXm : (RatFunc.X : RatFunc k) ^ m = RatFunc.X ^ m' * (RatFunc.X ^ (m / N)) ^ N := by
    rw [← zpow_natCast (RatFunc.X ^ (m / N)) N, ← zpow_mul, ← zpow_natCast RatFunc.X m', ← zpow_add₀ hX0, hm',
      Int.emod_add_ediv_mul]
  have haF : a = (RatFunc.C d * b * RatFunc.X ^ (m / N)) ^ N * RatFunc.X ^ m' := by
    rw [hab, hu, hXm, ← hd, map_pow]
    ring
  set F : RatFunc k := RatFunc.C d * b * RatFunc.X ^ (m / N) with hF
  have hF0 : F ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne N), zero_mul] at haF
    exact ha0 haF
  have hF0' : algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) F ≠ 0 := (_root_.map_ne_zero _).2 hF0
  have hG0 : algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) F * (γ : maxUnram (LX k) (RatFunc k)) ^ m' ≠ 0 :=
    mul_ne_zero hF0' (pow_ne_zero _ γ.ne_zero)
  have hXE : algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 hX0
  have hrat : ((α : maxUnram (LX k) (RatFunc k)) /
      (algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) F * (γ : maxUnram (LX k) (RatFunc k)) ^ m')) ^ N = 1 := by
    rw [div_pow, ← ha, haF, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_comm m' N, pow_mul, hγ,
      div_self (mul_ne_zero (pow_ne_zero _ hF0') (pow_ne_zero _ hXE))]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hrat
  -- the fixed factor
  have hf0 : ζ ^ i * algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) F ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hζ.ne_zero (NeZero.ne N))) hF0'
  have hfix : Units.mk0 _ hf0 ∈ fixUnits (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) := fun σ _ => by
    simp only [Units.val_mk0, map_mul, map_pow, hζΓ σ, AlgEquiv.commutes]
  have hαe : α = Units.mk0 _ hf0 * γ ^ m' := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val, hi, mul_assoc, div_mul_cancel₀ _ hG0]
  refine ⟨m', fun σ => ?_⟩
  rw [hαe, kchar_mul_left hζ (fixUnits_le_rad _ N hfix) ((rad _ N).pow_mem hγr m') σ, kchar_of_fix hζ hfix σ,
    zero_add, kchar_pow_left' hζ hγr σ m']

end Kum

end RamanujanPetersson.EtCompact

end

end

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

variable {k : Type} [Field k] [IsAlgClosed k]

variable {N : ℕ} [NeZero N] {ζ : maxUnram (LX k) (RatFunc k)} (hζ : IsPrimitiveRoot ζ N)
  (hζΓ : ∀ σ ∈ (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), σ ζ = ζ) {γ : (maxUnram (LX k) (RatFunc k))ˣ}
  (hγ : (γ : maxUnram (LX k) (RatFunc k)) ^ N = algebraMap (RatFunc k) _ RatFunc.X)
  {σ₁ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k)))} (h1 : kchar hζ γ σ₁ = 1)
include hζΓ hγ h1

/-- `ZMod N`-valued locally constant homomorphisms vanishing at `σ₁` vanish. -/
theorem LX.zmod_hom_eq_zero (c : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) → ZMod N) (hc : IsLocallyConstant c)
    (hadd : ∀ σ τ, c (σ * τ) = c σ + c τ) (hc1 : c σ₁ = 0) : c = 0 := by
  obtain ⟨α, hα, hαc⟩ := exists_kchar_eq hζ hζΓ c hc hadd
  obtain ⟨m, hm⟩ := LX.exists_kchar_eq_nsmul hζ (fun σ => hζΓ σ (Subgroup.mem_top σ)) hγ hα
  have hm0 : (m : ZMod N) = 0 := by
    have h := hm σ₁
    rw [hαc, hc1, h1, nsmul_eq_mul, mul_one] at h
    exact h.symm
  funext σ
  show c σ = 0
  rw [← hαc σ, hm σ, nsmul_eq_mul, hm0, zero_mul]

/-- Finite coefficients killed by `N`. -/
theorem LX.fin_hom_eq_zero {M : Type} [AddCommGroup M] [Finite M] (hM : ∀ x : M, N • x = 0)
    (c : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) → M) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) (hc1 : c σ₁ = 0) : c = 0 := by
  have hζC := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hpow : ∀ (ψ : AddChar M ℂ) (x : M), ψ x ^ N = 1 := fun ψ x => by
    rw [← AddChar.map_nsmul_eq_pow, hM, AddChar.map_zero_eq_one]
  funext g
  refine AddChar.forall_apply_eq_zero.1 fun ψ => ?_
  have h := LX.zmod_hom_eq_zero hζ hζΓ hγ h1 (fun γ => dlog hζC (ψ (c γ)))
    (hlc.comp fun x => dlog hζC (ψ x)) (fun γ δ => by
      rw [hadd, AddChar.map_add_eq_mul, dlog_mul' hζC (hpow ψ _) (hpow ψ _)])
    (by
      have e1 := dlog_epow hζC (0 : ZMod N)
      rw [epow_zero] at e1
      show dlog hζC (ψ (c σ₁)) = 0
      rw [hc1, AddChar.map_zero_eq_one, e1])
  have hg := congrFun h g
  simp only [Pi.zero_apply] at hg
  rw [← epow_dlog hζC (hpow ψ (c g)), hg]
  simp [epow]

/-- Coefficients killed by `N`. -/
theorem LX.tors_hom_eq_zero {V : Type} [AddCommGroup V] (hV : ∀ v : V, N • v = 0)
    (c : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) → V) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) (hc1 : c σ₁ = 0) : c = 0 := by
  have hc0 : c 1 = 0 := by
    have h := hadd 1 1
    rw [mul_one] at h
    exact left_eq_add.1 h
  have hcinv : ∀ σ, c σ⁻¹ = -c σ := fun σ => by
    have h := hadd σ⁻¹ σ
    rw [inv_mul_cancel, hc0] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have : CompactSpace (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) :=
    isCompact_iff_compactSpace.1 (by rw [Subgroup.coe_top]; exact isCompact_univ)
  let M : AddSubgroup V :=
    { carrier := Set.range c
      add_mem' := by
        rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
        exact ⟨σ * τ, hadd σ τ⟩
      zero_mem' := ⟨1, hc0⟩
      neg_mem' := by
        rintro _ ⟨σ, rfl⟩
        exact ⟨σ⁻¹, hcinv σ⟩ }
  have : Finite M := (hlc.range_finite).to_subtype
  let c' : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) → M := fun σ => ⟨c σ, σ, rfl⟩
  have hlc' : IsLocallyConstant c' := IsLocallyConstant.desc c' Subtype.val hlc Subtype.val_injective
  have h0 := LX.fin_hom_eq_zero hζ hζΓ hγ h1 (M := M) (fun x => Subtype.ext (hV x.1)) c' hlc'
    (fun g h => Subtype.ext (hadd g h)) (Subtype.ext hc1)
  funext σ
  exact congrArg Subtype.val (congrFun h0 σ)

/-- **Every locally constant homomorphism `π₁(G_m) → V` (`N • V = 0`) is `(kchar γ ·) • c σ₁`.** -/
theorem LX.hom_eq_kchar_smul {V : Type} [AddCommGroup V] (hV : ∀ v : V, N • v = 0)
    (c : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) → V) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) (σ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k)))) :
    c σ = (kchar hζ γ σ).val • c σ₁ := by
  have hγr : γ ∈ rad (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) N := fun σ _ => by
    rw [hγ, AlgEquiv.commutes]
  have hd := LX.tors_hom_eq_zero hζ hζΓ hγ h1 hV (fun τ => c τ - (kchar hζ γ τ).val • c σ₁)
    (hlc.sub ((isLocallyConstant_kchar hζ γ).comp fun a => a.val • c σ₁)) (fun g h => by
      simp only [hadd, kchar_mul hζ hζΓ hγr, val_add_nsmul (hV _)]
      abel) (by simp only [h1, val_one_nsmul (hV _), sub_self])
  exact sub_eq_zero.1 (congrFun hd σ)

end Kc

section H1Gen

end H1Gen

section GmH1

end GmH1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

/-- **Descent**: `ι⁻¹` maps `maxUnram AK FK` into `maxUnram A' F`. -/
theorem iotaK_symm_mem (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) {y : AlgebraicClosure FK}
    (hy : y ∈ maxUnram AK FK) : (iotaK F FK).symm y ∈ maxUnram A' F := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  rw [maxUnram_eq_tower A' AK FK] at hy
  obtain ⟨L, hL, hyL⟩ := (mem_maxUnram_iff_of_equiv A' FK
    (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).symm y).1 hy
  exact mem_maxUnram_of_unrIn_const p A' F FK hgen L hL hyL

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

variable (hρ : IsOpen (ρ.ker : Set G)) (hρ' : IsOpen ((ρ.comp φ).ker : Set G'))

/-- **Transport of `H2K`.** -/
def h2KTr : H2K (ρ.comp φ) Γ' I' hρ' ≃ₗ[k] H2K ρ Γ I hρ :=
  Submodule.Quotient.equiv _ _ (piTr ρ φ e he I I' hI) (by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨trP ρ φ e he p, (piTr_cx1 ρ φ e he I I' hI hρ hρ' p).symm⟩
    · rintro ⟨p, rfl⟩
      refine ⟨cx1 (ρ.comp φ) Γ' I' hρ' (trQ ρ φ e he p), ⟨_, rfl⟩, ?_⟩
      show piTr ρ φ e he I I' hI (cx1 (ρ.comp φ) Γ' I' hρ' (trQ ρ φ e he p)) = cx1 ρ Γ I hρ p
      rw [piTr_cx1 ρ φ e he I I' hI hρ hρ', trP_trQ])

end Tr

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

namespace HcFun

variable {Λ : Type} [CommRing Λ] (T : HcFun Λ)

variable (t : T.obj (ModuleCat.of Λ Λ))

section Free

end Free

variable (tr : T.obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ)

theorem iota_surj (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (y : T.obj M) :
    ∃ m, T.iota (tr.symm 1) M m = y := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  obtain ⟨y', rfl⟩ := T.surj π hπ y
  obtain ⟨v, rfl⟩ := T.iota_surj_free (Fin n) tr y'
  exact ⟨π v, (T.iota_natural (tr.symm 1) (ModuleCat.ofHom π) v).symm⟩

theorem iota_inj [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (m : M)
    (hm : T.iota (tr.symm 1) M m = 0) : m = 0 := by
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' Λ M
  obtain ⟨v, rfl⟩ := hπ m
  have h0 : T.map (ModuleCat.ofHom π) (T.iota (tr.symm 1) (ModuleCat.of Λ (Fin n → Λ)) v) = 0 := by
    rw [iota_natural]
    exact hm
  obtain ⟨z, hz⟩ := T.exact π hπ _ h0
  have : Module.Finite Λ (LinearMap.ker π) := Module.Finite.of_finite
  obtain ⟨w, rfl⟩ := T.iota_surj tr (ModuleCat.of Λ (LinearMap.ker π)) z
  rw [iota_natural] at hz
  have hz' : T.iota (tr.symm 1) (ModuleCat.of Λ (Fin n → Λ)) ((w : Fin n → Λ) - v) = 0 := by
    rw [← iotaL_apply, _root_.map_sub, iotaL_apply, iotaL_apply, sub_eq_zero]
    exact hz
  have hw := T.iota_inj_free (Fin n) tr _ hz'
  rw [sub_eq_zero] at hw
  rw [← hw]
  exact w.2

/-- **`ι_M : M ≃ₗ[Λ] T(M)`** for finite `M` (finite `Λ`). -/
def iotaEquiv [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] : M ≃ₗ[Λ] T.obj M :=
  LinearEquiv.ofBijective (T.iotaL (tr.symm 1) M)
    ⟨(injective_iff_map_eq_zero _).2 fun m hm => T.iota_inj tr M m hm, fun y => T.iota_surj tr M y⟩

theorem iotaEquiv_apply [Finite Λ] (M : ModuleCat.{0} Λ) [Module.Finite Λ M] (m : M) :
    T.iotaEquiv tr M m = T.iota (tr.symm 1) M m := rfl

end HcFun

end RamanujanPetersson.EtH2C

end

end


