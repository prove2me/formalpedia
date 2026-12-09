-- Prove2me | Definitions.hex_81.hex_e3.Def_RPLib_FX_EtH2C_018
-- name    : RPLib_FX_EtH2C_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:15:23.19502+00:00
-- url     : https://prove2.me/theorems/81e38dd7-2d86-523c-88a0-6383eb399c84
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 018
-- statement:
--   File 018 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
--   * `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
--   * `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
--   * `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
--   * `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
--   * `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_95.hex_4d.Def_RPLib_FX_EtH2C_014

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 018

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Gm`: S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)
* `S4.Def_RP_EtPi1_Ram`: S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis
* `S4.Def_RP_EtCompact_Kappa`: S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle
* `S4.Def_RP_EtCompact_GmKc`: S4-EtCompact: `H^1(G_m, Λ) ≃ Λ` (O8c, files M4c + M4e)
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpOne`: S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_EtPi1_FunA`: S4-EtPi1, O8 (part 1): unramified extensions stay unramified under base change
* `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
* `S4.Def_RP_EtH2C_InfT`: S4-EtH2-C phase T (InfT): topology of `ψ∞ : Gal(η̄_∞) → π₁(A¹)` and of `II`
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Gm =====
section

/-!
# S4-EtCompact: the overlap of the two charts of `P^1` is `G_m` (O8c, file M3)

* `LX k = k[X]_X`: a domain, a principal ideal ring; `Algebra (LX k) k(X)` with `IsScalarTower` and
  `IsFractionRing`; **`LX.unit_eq`**: every unit of `k[X]_X` is `c X^m` in `k(X)`.
* `chartGm k : Spec k[X]_X ⟶ P^1_k` (open immersion), **`P1.opensRange_chartGm`**: its range is the overlap
  `range chartA1 ⊓ range chartA1'`.
* **`P1.h2EquivGm`**: `H^2(P^1, Λ) ≃ H^1(G_m, Λ)` when `H^1(A^1, Λ) = H^2(A^1, Λ) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Polynomial

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section LX

variable (k : Type u) [Field k]

instance LX.isFractionRing : IsFractionRing (LX k) (RatFunc k) :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers (X : k[X])) (LX k) (RatFunc k)

end LX

section Chart

end Chart

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1_Ram =====
section

/-!
# S4-EtPi1, O1: trivial inertia gives ramification index one, with no perfectness hypothesis

Mathlib's `Ideal.card_inertia_eq_ramificationIdxIn` needs a perfect residue field at the base prime. The residue fields
of `F[x₁, …, xₙ]` at height-one primes are not perfect for `n ≥ 2`, so here:

* `card_stabilizer_le`: `|D_P| ≤ |I_P| · f(P|p)` for any Galois `R → S` (`S/R` finite): the decomposition group modulo
  inertia is `Aut(κ(P)/κ(p))` (`IsFractionRing.stabilizerQuotientInertiaEquiv`, no separability needed), and
  `|Aut| ≤ [κ(P) : κ(p)]` (`AlgEquiv.card_le`).
* `ramificationIdxIn_eq_one_of_inertia_eq_bot`: if `I_P = ⊥` then `e(p) = 1` (fundamental identity
  `#primes · e · f = |G|` and orbit-stabilizer `#primes · |D_P| = |G|` give `e f = |D_P| ≤ f`).
* `dvd_log_valuation_of_inertia`: over a Dedekind `R` with fraction field `K`, for `L/K` finite Galois whose inertia
  groups on `integralClosure R L` are all trivial: `α ∈ L`, `α ^ N = a ∈ K` ⟹ `N ∣ v(a)` at every place `v` of `R`.
-/

set_option autoImplicit false

open IsDedekindDomain

namespace RamanujanPetersson
namespace EtPi1

open scoped Pointwise

section Ram

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]

/-- **Trivial inertia gives ramification index one** (no perfectness of residue fields). -/
theorem ramificationIdxIn_eq_one_of_inertia_eq_bot [IsDomain R] [IsDomain S] [Module.Finite R S]
    [Module.Flat R S] [FaithfulSMul R S] (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] (h : P.inertia G = ⊥) : p.ramificationIdxIn S = 1 := by
  have hfund := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G
  have horb : (p.primesOver S).ncard * Nat.card (MulAction.stabilizer G P) = Nat.card G := by
    rw [← Algebra.IsInvariant.orbit_eq_primesOver R S G p P]
    simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)
  have hle := card_stabilizer_le (G := G) p P
  rw [h, Subgroup.card_bot, one_mul, ← Ideal.inertiaDegIn_eq_inertiaDeg p P G] at hle
  have hG : 0 < Nat.card G := Nat.card_pos
  have hn : (p.primesOver S).ncard ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at horb
    omega
  have hf : p.inertiaDegIn S ≠ 0 := Ideal.inertiaDegIn_ne_zero (G := G)
  have he : p.ramificationIdxIn S ≠ 0 := Ideal.ramificationIdxIn_ne_zero (G := G)
  have hst : Nat.card (MulAction.stabilizer G P) = p.ramificationIdxIn S * p.inertiaDegIn S :=
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (horb.trans hfund.symm)
  rw [hst] at hle
  have h1 : p.ramificationIdxIn S ≤ 1 :=
    (Nat.mul_le_mul_right_iff (Nat.pos_of_ne_zero hf)).1 (by simpa using hle)
  omega

end Ram

section Val

end Val

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_Kappa =====
section

/-!
# S4-EtCompact, O9b part 5: the extension class `κ(c) ∈ H¹(Spec A, G)` of a `π₁`-cocycle

`A` noetherian integrally closed domain, `G` lisse on `Spec A` with fibre representation `ρ = fibRep G` of
`π₁ = Pi1 A K` on `M = G_η̄`, `c` a continuous (locally constant) 1-cocycle.
* `nonempty_realExt`: there is a short exact `0 → G → P → Λ_X → 0` with lisse `P` realizing `c` (`P = F_V` for the
  extension representation `V = M × Λ` of `extRep ρ c` over one Galois cover, `G ≅ F_M`, `Λ_X ≅ F_Λ`);
* `kappa`: its class; **`kappa_eq`**: every short exact sequence realizing `c` has class `κ(c)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

variable {A K}
variable (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)

section SIso

end SIso

/-- `Λ_X ≅ F_Λ` (trivial representation), with stalk map `1 ↦ 1`. -/
theorem exists_iso_unitSh_FV :
    ∃ E : unitSh Λ (Spec (CommRingCat.of A)) ≅ FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G Λ),
      gs A E.hom (oneStalk Λ (genPt A)) = (sIso L hL (Representation.trivial Λ (coverOf A K L hL).G Λ)).inv.hom (1 : Λ) := by
  obtain ⟨E, hE⟩ := exists_iso_of_stalk A isLisse_unitSh (isLisse_FV Λ _) (cIso A ≪≫ (sIso L hL (Representation.trivial Λ (coverOf A K L hL).G Λ)).symm)
    (fun σ v => by rw [galRep_unitSh, LinearMap.id_apply, galRep_FV_trivial])
  refine ⟨E, ?_⟩
  rw [hE, oneStalk_eq]
  exact trans_symm_inv_apply _ _ _

/-- `G ≅ F_M` over a cover through which the fibre representation factors, with stalk map `sIso⁻¹`. -/
theorem exists_iso_FV {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)
    (ρM : Representation Λ (coverOf A K L hL).G (stalk Λ G (genPt A)))
    (hρM : ∀ τ, ρM (resL A K L hL τ) = EssSurj.fibRep A K G hG τ) :
    ∃ E : G ≅ FV (coverOf A K L hL) Λ ρM, ∀ m, gs A E.hom m = (sIso L hL ρM).inv.hom m := by
  have : Module.Finite Λ (stalk Λ G (genPt A)) := hG.finite_stalkF _
  have he : ∀ (σ : Gal (genPt A)) (v : stalk Λ G (genPt A)),
      (sIso L hL ρM).symm.hom.hom (galRep Λ G (genPt A) σ v) =
        galRep Λ (FV (coverOf A K L hL) Λ ρM) (genPt A) σ ((sIso L hL ρM).symm.hom.hom v) := by
    intro σ v
    rw [Iso.symm_hom]
    have h := sIso_galRep L hL ρM σ ((sIso L hL ρM).inv.hom v)
    rw [iso_inv_hom_apply Λ (sIso L hL ρM), hρM, EssSurj.fibRep_genToPi1] at h
    rw [← h, iso_hom_inv_apply Λ (sIso L hL ρM)]
  obtain ⟨E, hE⟩ := exists_iso_of_stalk A hG (isLisse_FV Λ ρM) (sIso L hL ρM).symm he
  refine ⟨E, fun m => ?_⟩
  rw [hE, Iso.symm_hom]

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

end Kc

section H1Gen

end H1Gen

section GmH1

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem LX.fibRep_unitSh {Λ : Type} [CommRing Λ] (τ : Pi1 (LX k) (RatFunc k)) :
    EssSurj.fibRep (LX k) (RatFunc k) (unitSh Λ (Spec (CommRingCat.of (LX k)))) isLisse_unitSh τ =
      LinearMap.id := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective (LX k) (RatFunc k) τ
  rw [EssSurj.fibRep_genToPi1, galRep_unitSh]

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

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- **(b3b) on `P¹`**: `(j_* G)_s̄ ≃ (G_η̄)^{θ_s(II)}` for `s` closed and `G` lisse on `Spec A`. -/
def stalkEquivGen (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) (s : P1 k)
    (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (galRep Λ G (GenBr.genPt A))
      ((II (Polynomial k) (p1Pt k s)).map (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  (stalkEquivP1 j G hG s hs).trans
    (invEquiv _ _ _ (genIso (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G).toLinearEquiv
      (fun σ m => genIso_galRep (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ G σ m)
      (II (Polynomial k) (p1Pt k s)))

end P1

end RamanujanPetersson.EtCompact.GenTr

end

end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`.** -/
theorem thetaP1_conj (σ : Gal (GenBr.genPt (Polynomial k))) (y : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ y = phiP1 j s (conj (Polynomial k) σ ((phiP1 j s).symm y)) := by
  rw [thetaP1_apply]
  show _ = sepP1 j s ((sepE (Polynomial k)).symm (sepE (Polynomial k) (σ ((sepE (Polynomial k)).symm
    (sepE (Polynomial k) ((sepP1 j s).symm y))))))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

end P1

end RamanujanPetersson.EtCompact.GenFld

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

/-- `toPi1` on the pro-chart: `embC (toPi1 σ • c) = σ • embC c`. -/
theorem embC_toPi1 (σ : Ω ≃ₐ[κ] Ω) (c : proChart A K R0) :
    embC A K Ω R0 (toPi1 A K Ω κ σ • c) = σ • embC A K Ω R0 c :=
  Subtype.ext (emb_toPi1 A K Ω κ σ (c : maxUnram A K))

section Lift

variable (h : Function.Surjective (algebraMap K κ))

/-- `C = proChart` as an algebra over which `B` lives, through `embC`. -/
abbrev algCB : Algebra (proChart A K R0) (integralClosure R0 Ω) := (embC A K Ω R0).toAlgebra

attribute [local instance high] algCB

/-- The scalar action of `C` on `B` (high priority: the generic `SMul` search on subalgebras times out). -/
abbrev smulCB : SMul (proChart A K R0) (integralClosure R0 Ω) := @Algebra.toSMul _ _ _ _ (algCB A K Ω R0)

attribute [local instance high] smulCB

theorem algebraMap_CB (c : proChart A K R0) :
    algebraMap (proChart A K R0) (integralClosure R0 Ω) c = embC A K Ω R0 c := rfl

instance smulCommCB : SMulCommClass (Ω ≃ₐ[Eκ A K Ω κ h] Ω) (proChart A K R0) (integralClosure R0 Ω) where
  smul_comm τ c b := by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def]
    show τ ((embC A K Ω R0 c : Ω) * (b : Ω)) = (embC A K Ω R0 c : Ω) * τ (b : Ω)
    rw [map_mul, embC_coe]
    have hx : emb A K Ω (c : maxUnram A K) ∈ Eκ A K Ω κ h := ⟨_, rfl⟩
    exact congrArg (· * τ (b : Ω)) (τ.commutes ⟨_, hx⟩)

variable [IsGalois κ Ω]

/-- **`B^{Gal(Ω/E_κ)} = C`**: infinite Galois theory (`InfiniteGalois.fixedField_fixingSubgroup`). -/
theorem isInvariant_CB : Algebra.IsInvariant (proChart A K R0) (integralClosure R0 Ω) (Ω ≃ₐ[Eκ A K Ω κ h] Ω) := by
  refine ⟨fun b hb => ?_⟩
  have hmem : (b : Ω) ∈ IntermediateField.fixedField (Eκ A K Ω κ h).fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact congrArg Subtype.val (hb ((Eκ A K Ω κ h).fixingSubgroupEquiv ⟨σ, hσ⟩))
  rw [InfiniteGalois.fixedField_fixingSubgroup] at hmem
  obtain ⟨e, he⟩ := hmem
  have hint : IsIntegral R0 e := by
    have hb' : IsIntegral R0 (embR0 A K Ω R0 e) := he ▸ b.2
    exact (isIntegral_algHom_iff (embR0 A K Ω R0) (emb A K Ω).toRingHom.injective).1 hb'
  exact ⟨⟨e, hint⟩, Subtype.ext he⟩

attribute [local instance] isInvariant_CB

attribute [local instance] topB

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

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

/-- `Φ` on the integral closures of `k[X]`. -/
def phiB : integralClosure (Polynomial k) (genS (Polynomial k)).Ω ≃ₐ[Polynomial k]
    integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
  (phiA j s hΦ).mapIntegralClosure

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpOne =====
section

/-!
# S4-EtCompact, (c) T1 SpOne: the specialization map on global germs, and `1 ↦ 1`

* `toId`, `restr_eq`, `restr1`-`restr3`: restrictions of a global section `z` only depend on the source object;
* section formulas `unit_sec`, `counit_sec`, `pushResBC_sec` (all `rfl`);
* `chainIso_gg`, `trIso_gg`, `genIso_gg`: the generic-stalk transport on global germs;
* **`spHom'_gg`**: `κ_F (gg s F z) = gg (j η) F z` for `κ_F = unit_s ≫ spHom' ≫ resTrIso j η` and global `z`;
* `oneStalk_gg`, **`spOne`**: `κ` sends `1_s̄` to `1_{j η̄}` for the constant sheaf `Λ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpOne

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.GGerm RamanujanPetersson.EtCompact.SpPr

section Restr

end Restr

section Sec

end Sec

section Chain

variable {Λ : Type u} [CommRing Λ] {X Y Z U' : Scheme.{u}} (j' : U' ⟶ X) [IsOpenImmersion j'] (i : U' ⟶ Y)
  [IsOpenImmersion i] (j : Y ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z))) (η : U')

/-- **`chainIso` on global germs** (of restrictions of a global section `z` on `Z`). -/
theorem chainIso_gg (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId X))) ⟶ etId Z)
    (m' : (etComp j).obj (etId Y) ⟶ etId Z) :
    (chainIso j' i Λ ((res j Λ).obj F) η).hom.hom
        (gg (geomPtAt (j' η)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (i η)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  have e1 := resTrIso_inv_gg j' η ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F)))
    (toId ((etComp j').obj (etId U'))) ((F.obj.map m.op).hom z)
  have e2 := map_gg (geomPtAt η) ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))
    ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
      ((F.obj.map m.op).hom z))
  have e3 : ((((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F))).hom.app (op (etId U'))).hom
      ((((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))).obj.map (toId ((etComp j').obj (etId U'))).op).hom
        ((F.obj.map m.op).hom z))) =
      (((res j Λ).obj F).obj.map (toId ((etComp i).obj (etId U'))).op).hom ((F.obj.map m'.op).hom z) :=
    (restr2 F z ((etComp j).map ((etComp i).map ((etCompAdj j').unit.app (etId U'))))
      ((etComp j).map ((etComp i).map ((etPull j').map (toId ((etComp j').obj (etId U')))))) m (toId _)).trans
      (restr1 F z ((etComp j).map (toId ((etComp i).obj (etId U')))) m' (toId _)).symm
  have e4 := resTrIso_gg i η ((res j Λ).obj F) (toId ((etComp i).obj (etId U'))) ((F.obj.map m'.op).hom z)
  rw [chainIso_hom]
  exact (congrArg (resTrIso i η Λ ((res j Λ).obj F)).hom.hom
    ((congrArg (((geomPtAt η).stalkF Λ).map ((resAdj j' Λ).counit.app ((res i Λ).obj ((res j Λ).obj F)))).hom
      e1).trans (e2.trans (congrArg (gg (geomPtAt η) ((res i Λ).obj ((res j Λ).obj F))) e3)))).trans e4

end Chain

section Gen

variable {Λ : Type} [CommRing Λ] (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]
  {Z : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ Z) [IsOpenImmersion j] (F : EtSh Λ Z) (z : F.obj.obj (op (etId Z)))

omit [IsDomain A0] [IsDomain A] in
theorem trIso_gg (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (trIso A0 A j' i Λ ((res j Λ).obj F) η h0 h1).hom.hom
        (gg (geomPtAt x0) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt x1) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) := by
  subst h0 h1
  exact chainIso_gg j' i j F z η m m'

/-- **`genIso` on global germs.** -/
theorem genIso_gg [Nonempty U']
    (m : (etComp j).obj ((etComp i).obj ((etPull j').obj (etId (Spec (CommRingCat.of A0))))) ⟶ etId Z)
    (m' : (etComp j).obj (etId (Spec (CommRingCat.of A))) ⟶ etId Z) :
    (genIso A0 A j' i Λ ((res j Λ).obj F)).hom.hom
        (gg (geomPtAt (GenBr.genPt A0)) ((push j' Λ).obj ((res i Λ).obj ((res j Λ).obj F))) ((F.obj.map m.op).hom z)) =
      gg (geomPtAt (GenBr.genPt A)) ((res j Λ).obj F) ((F.obj.map m'.op).hom z) :=
  trIso_gg A0 A j' i j F z _ _ _ m m'

end Gen

section P1

end P1

end RamanujanPetersson.EtCompact.SpOne

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h12 h0 hk in
/-- **Inertia groups lift along `L1 ≤ L2`**, read through `Gal(Ω/K)`. -/
theorem exists_rst_inertia {τ : L1 ≃ₐ[K] L1} (hτ : τ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1)) :
    ∃ σ : Ω ≃ₐ[K] Ω, rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2) ∧ rst L1 σ = τ := by
  obtain ⟨σ1, hσ1⟩ := rst_surjective L1 τ
  obtain ⟨h, hh, hst⟩ := exists_fixH_stab h12 (Q := Q) (g1 := rst L2 σ1) (fun x hx => by
    have hxL1 := mem_L1_of_fixH h12 (x := (x : L2)) (fun g hg => congrArg Subtype.val (hx g hg))
    have hint : IsIntegral A (⟨((x : L2) : Ω), hxL1⟩ : L1) :=
      (isIntegral_algHom_iff ((IntermediateField.inclusion h12).restrictScalars A)
        (IntermediateField.inclusion h12).toRingHom.injective).1 x.2
    obtain ⟨s, rfl⟩ : ∃ s : integralClosure A L1, inclS h12 s = x := ⟨⟨_, hint⟩, rfl⟩
    have e : iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) = iota L1 (τ⁻¹ • s) := by
      rw [← map_inv, iota_rst_smul, iota_inclS, ← hσ1, ← map_inv, iota_rst_smul]
    show iota L2 ((rst L2 σ1)⁻¹ • inclS h12 s) ∈ Q ↔ iota L2 (inclS h12 s) ∈ Q
    rw [e, iota_inclS]
    exact smul_mem_iff_of_mem_inertia (QL Q L1) (inv_mem hτ) s)
  obtain ⟨σh, hσh⟩ := rst_surjective L2 h
  refine ⟨σh * σ1, ?_, ?_⟩
  · rw [map_mul, hσh]
    exact mem_inertia_of_forall k h0 hk L2 _ hst
  · rw [map_mul, hσ1, rst_eq_one_of_fixH h12 (by rw [hσh]; exact hh), one_mul]

end Tow

end RamanujanPetersson.AbsWild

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

theorem icMap_coe (L : IntermediateField K (AlgebraicClosure K)) (L' : IntermediateField K' (AlgebraicClosure K'))
    (h : ∀ y : L, ι y ∈ L') (b : integralClosure A L) :
    (((icMap (A' := A') ι L L' h b : integralClosure A' L') : L') : AlgebraicClosure K') =
      ι ((b : L) : AlgebraicClosure K) := rfl

/-- **Base change preserves unramifiedness.** -/
theorem bcField_unram {L : IntermediateField K (AlgebraicClosure K)} (hL : L ∈ unramSet A K) (f : K[X])
    [f.IsSplittingField K L] (Q' : Ideal (integralClosure A' (bcField (K' := K') f))) (hQ' : Q'.IsPrime) :
    Q'.inertia (bcField (K' := K') f ≃ₐ[K'] bcField (K' := K') f) = ⊥ := by
  have := hL.2.1
  let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K' := IsAlgClosed.lift
  rw [eq_bot_iff]
  intro τ hτ
  rw [Subgroup.mem_bot]
  let τ' : AlgebraicClosure K' ≃ₐ[K'] AlgebraicClosure K' := τ.liftNormal (AlgebraicClosure K')
  have hτ' : ∀ y : bcField (K' := K') f, τ' (y : AlgebraicClosure K') = ((τ y : bcField (K' := K') f) :
      AlgebraicClosure K') := fun y => τ.liftNormal_commutes (AlgebraicClosure K') y
  letI : Algebra L (AlgebraicClosure K') := (ι.comp L.val).toRingHom.toAlgebra
  haveI : IsScalarTower K L (AlgebraicClosure K') := IsScalarTower.of_algHom (ι.comp L.val)
  let ρ : L ≃ₐ[K] L := (τ'.restrictScalars K).restrictNormal L
  have hρ : ∀ y : L, ι ((ρ y : L) : AlgebraicClosure K) = τ' (ι (y : AlgebraicClosure K)) := fun y =>
    AlgEquiv.restrictNormal_commutes (τ'.restrictScalars K) L y
  have hmap : ∀ y : L, ι y ∈ bcField (K' := K') f := map_mem_bcField ι f
  have e : ∀ b : integralClosure A L, icMap (A' := A') ι L _ hmap (ρ • b) = τ • icMap ι L _ hmap b := fun b => by
    refine Subtype.ext (Subtype.ext ?_)
    show ι ((ρ (b : L) : L) : AlgebraicClosure K) = ((τ ⟨ι b, hmap b⟩ : bcField (K' := K') f) : AlgebraicClosure K')
    rw [hρ, ← hτ']
  have hin : ρ ∈ (Q'.comap (icMap (A := A) (A' := A') ι L _ hmap)).inertia (L ≃ₐ[K] L) := fun b =>
    Ideal.mem_comap.2 (by rw [RingHom.map_sub, e b]; exact hτ _)
  rw [hL.2.2 _ (Ideal.comap_isPrime _ _), Subgroup.mem_bot] at hin
  have hfixL : ∀ y : L, τ' (ι y) = ι y := fun y => by rw [← hρ, hin, AlgEquiv.one_apply]
  have hfix : ∀ w ∈ bcField (K' := K') f, τ' w = w := fun w hw => by
    have hw' : w ∈ IntermediateField.adjoin K' ((f.map (algebraMap K K')).rootSet (AlgebraicClosure K')) := hw
    clear hw
    induction hw' using IntermediateField.adjoin_induction with
    | mem x hx =>
      rw [rootSet_bc ι f] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hrL : r ∈ L := by
        have h3 := Algebra.subset_adjoin (R := K) hr
        rwa [adjoin_rootSet_eq L f] at h3
      exact hfixL ⟨r, hrL⟩
    | algebraMap x => exact τ'.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext y
  rw [AlgEquiv.one_apply]
  exact (hτ' y).symm.trans (hfix y y.2)

end FunA

end

end EtPi1
end RamanujanPetersson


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

end Gen

section II

end II

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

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

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}

theorem z1Pull_apply (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a) (c : Z1 ρ₂ A₂)
    (a : A₁) : (z1Pull ρ₁ ρ₂ f hf hρf c : A₁ → M) a = (c : A₂ → M) (f a) := rfl

end Pull

section Tr

end Tr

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

end Gen

section Pull

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}
  (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a)

/-- `H¹(A₂) → H¹(A₁)` along `f`. -/
def h1Pull : H1 ρ₂ A₂ →ₗ[k] H1 ρ₁ A₁ :=
  ((B1 ρ₂ A₂).comap (Z1 ρ₂ A₂).subtype).liftQ (H1.mk ρ₁ A₁ ∘ₗ z1Pull ρ₁ ρ₂ f hf hρf) (by
    intro c hc
    rw [Submodule.mem_comap, mem_B1] at hc
    obtain ⟨-, m, hm⟩ := hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    show Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_B1]
    refine ⟨(z1Pull ρ₁ ρ₂ f hf hρf c).2, m, fun a => ?_⟩
    show (c : A₂ → M) (f a) = ρ₁ a m - m
    rw [← hρf]
    exact hm (f a))

end Pull

section A1

end A1

end RamanujanPetersson.EtH2C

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

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **Étale Leray count**: `|H²(X, g_* N)| ≤ |Γ(X, R¹g_* N) / im Γ(X, g_*(I/N))|` when `H²(Y, N) = 0`. -/
theorem card_H_push_two_le (N : EtSh Λ Y) (h2 : ∀ e : H Λ N 2, e = 0)
    [Finite ((unitSh Λ X ⟶ LerayG.R1 (push g Λ) N) ⧸
      (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push g Λ) N))).range)] :
    Nat.card (H Λ ((push g Λ).obj N) 2) ≤ Nat.card ((unitSh Λ X ⟶ LerayG.R1 (push g Λ) N) ⧸
      (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push g Λ) N))).range) := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.card_ext_two_le (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) N h2

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

theorem gs_smul_apply' {F G : EtSh Λ (Spec (CommRingCat.of A))} (r : Λ) (φ : F ⟶ G)
    (v : stalk Λ F (genPt A)) : gs A (r • φ) v = r • gs A φ v := by
  show (((geomPtAt (genPt A)).stalkF Λ).map (r • φ)).hom v = _
  rw [Functor.map_smul, ModuleCat.hom_smul, LinearMap.smul_apply]

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end


