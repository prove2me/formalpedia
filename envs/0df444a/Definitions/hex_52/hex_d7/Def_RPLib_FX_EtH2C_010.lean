-- Prove2me | Definitions.hex_52.hex_d7.Def_RPLib_FX_EtH2C_010
-- name    : RPLib_FX_EtH2C_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:05:20.646725+00:00
-- url     : https://prove2.me/theorems/52d74638-e132-5a93-a921-fedc8c6c7d6d
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 010
-- statement:
--   File 010 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_72.hex_32.Def_RPLib_FX_EtH2C_008

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 010

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1_Tr`: S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtH2C_TrQ`: S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1_Tr =====
section

/-!
# S4-EtPi1, O2: trivial inertia passes to intermediate fields and to larger base rings

* `inertia_eq_bot_of_tower`: `K ⊆ K' ⊆ L`, `A → R'` with `A → R' → L` and `R' → K' → L` compatible: if every inertia
  group of `Gal(L/K)` on `integralClosure A L` is trivial, then every inertia group of `Gal(L/K')` on
  `integralClosure R' L` is trivial (an inertia element of `Gal(L/K')` restricts to an inertia element of `Gal(L/K)` at
  the prime `Q' ∩ integralClosure A L`).
* `inertia_eq_bot_of_unramSet`: the same for `L ∈ unramSet A K` (input of `dvd_log_valuation_of_inertia`, `EtPi1_Ram`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1

section Tower

end Tower

section UnramSet

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]

/-- **Unramified subextensions have trivial inertia over intermediate fields and larger base rings**: for
`L ∈ unramSet A K`, any `K → K' → L` and any `A → R' → K'` (compatible), every inertia group of `Gal(L/K')` on
`integralClosure R' L` is trivial. -/
theorem inertia_eq_bot_of_unramSet {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K)
    {K' R' : Type} [Field K'] [CommRing R'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
    [Algebra A R'] [Algebra R' L] [IsScalarTower A R' L] [Algebra R' K'] [IsScalarTower R' K' L]
    (Q' : Ideal (integralClosure R' L)) (hQ' : Q'.IsPrime) : Q'.inertia (L ≃ₐ[K'] L) = ⊥ :=
  inertia_eq_bot_of_tower (A := A) (K := K) hL.2.2 Q' hQ'

end UnramSet

end EtPi1
end RamanujanPetersson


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

omit [IsAlgClosed k] in
/-- **`X^{1/lⁿ}` has a Kummer character of exact order `lⁿ`.** -/
theorem LX.exists_kchar_eq_one {l n : ℕ} [Fact l.Prime] (hn : 0 < n) [NeZero (l ^ n)]
    {ζ : maxUnram (LX k) (RatFunc k)} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hζΓ : ∀ σ ∈ (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), σ ζ = ζ) {γ : (maxUnram (LX k) (RatFunc k))ˣ}
    (hγ : (γ : maxUnram (LX k) (RatFunc k)) ^ (l ^ n) = algebraMap (RatFunc k) _ RatFunc.X) :
    ∃ σ₁ : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), kchar hζ γ σ₁ = 1 := by
  have hγr : γ ∈ rad (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) (l ^ n) := fun σ _ => by
    rw [hγ, AlgEquiv.commutes]
  by_cases h : ∃ τ0 : (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))), (l ^ (n - 1)) • kchar hζ γ τ0 ≠ 0
  · obtain ⟨τ0, h0⟩ := h
    exact exists_kchar_eq_one' hn hζ hζΓ hγr h0
  simp only [not_exists, ne_eq, not_not] at h
  exfalso
  have hfix : γ ^ (l ^ (n - 1)) ∈ fixUnits (⊤ : Subgroup (Pi1 (LX k) (RatFunc k))) :=
    (kchar_eq_zero_iff hζ ((rad _ _).pow_mem hγr _)).1 fun σ => by
      rw [kchar_pow_left' hζ hγr]
      exact h σ
  obtain ⟨g, hg⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := RatFunc k) (K := maxUnram (LX k) (RatFunc k))
    ((γ ^ (l ^ (n - 1)) : (maxUnram (LX k) (RatFunc k))ˣ) : maxUnram (LX k) (RatFunc k))).2
    (fun σ => hfix σ (Subgroup.mem_top σ))
  have hg' : algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) g =
      (γ : maxUnram (LX k) (RatFunc k)) ^ (l ^ (n - 1)) := by
    rw [← Units.val_pow_eq_pow_val]
    exact hg
  have hl : l.Prime := Fact.out
  have hgl : g ^ l = RatFunc.X := by
    apply (algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k))).injective
    rw [map_pow, hg', ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, hγ]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hgl
    exact RatFunc.X_ne_zero hgl.symm
  have hdeg : ∀ j : ℕ, RatFunc.intDegree (g ^ j) = j * RatFunc.intDegree g := by
    intro j
    induction j with
    | zero => rw [pow_zero, RatFunc.intDegree_one]; simp
    | succ j ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hg0) hg0, ih]
      push_cast
      ring
  have h1 := hdeg l
  rw [hgl, RatFunc.intDegree_X] at h1
  have hd : (l : ℤ) ∣ 1 := ⟨_, h1⟩
  have hl1 : (l : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg l) hd
  exact hl.ne_one (by exact_mod_cast hl1)

end Kc

section H1Gen

end H1Gen

section GmH1

end GmH1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

theorem map_invH (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    (invH ρ H).map (e : V →ₗ[Λ] W) = invH ρ' (H.map (θ : Γ →* Γ')) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩ τ ⟨σ, hσ, rfl⟩
    change ρ' (θ σ) (e v) = e v
    rw [← he, hv σ hσ]
  · intro hw
    refine ⟨e.symm w, fun σ hσ => e.injective ?_, e.apply_symm_apply w⟩
    rw [he, e.apply_symm_apply]
    exact hw (θ σ) ⟨σ, hσ, rfl⟩

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

omit [IsAlgClosed k] in
theorem invII_eq (s : P1 k) (F : EtSh Λ (A1 k)) :
    invII (Polynomial k) (p1Pt k s) F = invH (galRep Λ F (GenBr.genPt (Polynomial k))) (II (Polynomial k) (p1Pt k s)) :=
  rfl

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `τ ∈ Gal(Ω/E_κ)` as an element of `Gal(Ω/κ)`. -/
abbrev resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : Ω ≃ₐ[κ] Ω := τ.restrictScalars κ

theorem toPi1_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) : toPi1 A K Ω κ (resκ A K Ω κ h τ) = 1 :=
  (toPi1_eq_one_iff A K Ω κ _).2 fun x => by
    have hx : emb A K Ω x ∈ Eκ A K Ω κ h := ⟨x, rfl⟩
    exact τ.commutes ⟨emb A K Ω x, hx⟩

variable [IsGalois κ Ω]

attribute [local instance] topB

instance contB : ContinuousSMul (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (integralClosure R0 Ω) := by
  refine continuousSMul_iff_stabilizer_isOpen.2 fun b => ?_
  have e : (MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) b : Set (Ω ≃ₐ[Eκ A K Ω κ h] Ω)) =
      MulAction.stabilizer (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (b : Ω) := by
    ext τ
    exact ⟨fun hτ => congrArg Subtype.val hτ, fun hτ => Subtype.ext hτ⟩
  rw [e]
  exact stabilizer_isOpen_of_isIntegral (b : Ω)

end Lift

end RamanujanPetersson.EtCompact.InGal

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

end Gen

section Rep

variable {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

/-- Invariants under `H ≤ Gal(η̄)` are invariants of the fibre representation under its image in `π₁`. -/
theorem invH_genToPi1 (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
    (H : Subgroup (Gal (GenBr.genPt A))) :
    invH (galRep Λ G (GenBr.genPt A)) H = invH (EssSurj.fibRep A K G hG) (H.map (GenBr.genToPi1 A K)) := by
  ext v
  rw [mem_invH, mem_invH]
  constructor
  · rintro hv _ ⟨σ, hσ, rfl⟩
    rw [EssSurj.fibRep_genToPi1]
    exact hv σ hσ
  · intro hv σ hσ
    rw [← EssSurj.fibRep_genToPi1 A K G hG σ]
    exact hv _ ⟨σ, hσ, rfl⟩

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **`spHom' = θ ≫ spHom`.** -/
theorem spHom'_eq (G : EtSh Λ (Spec (CommRingCat.of A))) :
    spHom' j s hs G = (thetaIso j s G).hom ≫ SpNat.spHom j s hs G := by
  simp only [spHom', SpNat.spHom, thetaIso, stkBC, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_app_assoc]

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtH2C_TrQ =====
section

/-!
# S4-EtH2-C FL (e), Galois part: stabilisers of primes over `t` are conjugate

`A` a domain, `Ω = Ω_A`, `B = integralClosure A Ω`.
* `stabQ A Q ≤ Gal(η̄)`: the stabiliser of a prime `Q` of `B` (`mem_stabQ`; `II_eq_stabQ`: `II A t = stabQ A (PP A t)`);
* `isClosed_stabQ`;
* `isInvariant_Ω`: `B^{Gal(Ω/κ₀)} = A` for `A` integrally closed;
* **`exists_conj`**: two primes of `B` over the same prime of `A` are conjugate (profinite transitivity);
* `conjE`: `π ↦ g π g⁻¹ : stabQ A Q ≃* stabQ A P` when `conjK g • Q = P`, with continuous inverse.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.SpecLift

variable (A : Type) [CommRing A] [IsDomain A]

variable {A}

variable (A) [IsIntegrallyClosed A]

/-- **Conjugacy of primes over a prime of `A`** (profinite transitivity). -/
theorem exists_conj (P Q : Ideal (integralClosure A (GenPt.genS A).Ω)) [P.IsPrime] [Q.IsPrime]
    (h : Q.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω)) =
      P.comap (algebraMap A (integralClosure A (GenPt.genS A).Ω))) :
    ∃ g : Gal (GenBr.genPt A), AbsWild.conjK A g • Q = P := by
  let _ : TopologicalSpace (integralClosure A (GenPt.genS A).Ω) := ⊥
  have : DiscreteTopology (integralClosure A (GenPt.genS A).Ω) := ⟨rfl⟩
  have : ContinuousSMul ((GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω)
      (integralClosure A (GenPt.genS A).Ω) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    have hx : IsIntegral (GenFrac.κ0 A) (x : (GenPt.genS A).Ω) := Algebra.IsIntegral.isIntegral _
    have := IntermediateField.adjoin.finiteDimensional hx
    refine Subgroup.isOpen_mono
      (H₁ := (IntermediateField.adjoin (GenFrac.κ0 A) {(x : (GenPt.genS A).Ω)}).fixingSubgroup) ?_
      (IntermediateField.fixingSubgroup_isOpen _)
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact Subtype.ext (hσ _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)))
  have := isInvariant_Ω A
  obtain ⟨g', hg'⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := (GenPt.genS A).Ω ≃ₐ[GenFrac.κ0 A] (GenPt.genS A).Ω) Q P h
  refine ⟨(AbsWild.conjK A).symm g', ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact hg'.symm

end RamanujanPetersson.EtH2C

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

/-- The identification `F̄ ≃ F̄K`, `FK`-linear for `phiFK`. -/
def iotaK : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure FK :=
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).restrictScalars F

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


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

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

/-- Surjectivity of `genMap` for a composite through isomorphisms. -/
theorem genMap_surjective_of_stalk {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
    (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    (ρV : Representation Λ (coverOf A K L hL).G V) (ρW : Representation Λ (coverOf A K L hL).G W)
    (ψ : FV (coverOf A K L hL) Λ ρV ⟶ FV (coverOf A K L hL) Λ ρW)
    (hs : Function.Surjective (((geomPtAt (genPt A)).stalkF Λ).map ψ).hom) :
    Function.Surjective (genMap A K L hL Λ ρV ρW ψ) := by
  intro w
  obtain ⟨y, hy⟩ := hs ((stalkFVAt Λ ρW (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).inv.hom w)
  obtain ⟨v, rfl⟩ := iso_hom_surj (stalkFVAt Λ ρV (geomPtAt (genPt A)) (lGen A K L hL) (hlGen A K L hL)).symm y
  refine ⟨v, ?_⟩
  rw [genMap_apply, Iso.symm_hom] at *
  rw [hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id]
  rfl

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

/-- `H^n(X, -)` on morphisms, `Λ`-linearly. -/
def HmapL {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) : H Λ F n →ₗ[Λ] H Λ G n where
  toFun := Hmap Λ φ n
  map_add' := (Hmap Λ φ n).map_add
  map_smul' r x := Ext.smul_comp x _ (add_zero n) r

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtH2C_LerC =====
section

/-!
# S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), from the proof of `LerayG.H_push_two_eq_zero_of`:
* `delta2 adj N : Hom(A, R¹R N) →+ Ext²(A, R N)` (the two boundary maps), `delta2_comp_pi` (it kills sections that
  lift to `R (I/N)`), **`delta2_surjective`** when `Ext²(B, N) = 0`;
* **`card_ext_two_le`**: `Nat.card Ext²(A, R N) ≤ Nat.card (Hom(A, R¹R N) ⧸ im Hom(A, R (I/N)))` (finite quotient).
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
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

/-- `δ` kills the sections that lift to `R (I/N)`. -/
theorem delta2_comp_pi (N : D) (a : A ⟶ R.obj (Qt N)) :
    delta2.{w} adj N (a ≫ cokernel.π (pushπ R N)) = 0 := by
  have hc : (Ext.mk₀ (cokernel.π (pushπ R N))).comp (presB_shortExact R N).extClass (zero_add 1) = 0 :=
    (presB_shortExact R N).comp_extClass
  rw [delta2_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero, Ext.zero_comp]

include eAB in
/-- **`δ` is onto** when `Ext²(B, N) = 0`. -/
theorem delta2_surjective (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) : Function.Surjective (delta2.{w} (A := A) adj N) := by
  intro e
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_one_eq_zero adj eAB (Qt N) (H_Qt_one_eq_zero_of N h2) _) (show 0 + 1 = 1 from rfl)
  refine ⟨Ext.homEquiv₀ y, ?_⟩
  rw [delta2_apply, Ext.mk₀_homEquiv₀_apply]

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2C

end

end


