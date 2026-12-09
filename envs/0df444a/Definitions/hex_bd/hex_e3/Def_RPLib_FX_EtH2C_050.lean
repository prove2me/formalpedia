-- Prove2me | Definitions.hex_bd.hex_e3.Def_RPLib_FX_EtH2C_050
-- name    : RPLib_FX_EtH2C_050
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:43:15.673218+00:00
-- url     : https://prove2.me/theorems/bde35e74-3065-59f3-b0fb-74b4b618b1bf
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 050
-- statement:
--   File 050 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
--   * `S4.Def_RP_EtCompact_P1H2`: S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_19.hex_34.Def_RPLib_FX_EtH2C_045
import Definitions.hex_b7.hex_8c.Def_RPLib_FX_EtH2C_046
import Definitions.hex_17.hex_c8.Def_RPLib_FX_EtH2C_047
import Definitions.hex_68.hex_ca.Def_RPLib_FX_EtH2C_049

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 050

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H1`: S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`
* `S4.Def_RP_EtCompact_P1H2`: S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H1 =====
section

/-!
# S4-EtCompact, O9b part 7: `H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)` for lisse `G`

* `isRepExt_fibRep`: the generic stalk of `0 → G → P → Λ_X → 0` (`G`, `P` lisse) is an extension of
  `π₁`-representations;
* **`exists_kappa_eq`**: `κ` is surjective (write `e` as the class of a short exact sequence, its middle term is lisse
  by `isLisse_of_ext`, its generic stalk gives the cocycle);
* `kappaZ : Z¹ →+ H¹`, with kernel the coboundaries;
* **`h1Equiv A K hG : H Λ G 1 ≃+ CurveCoh.H1 (fibRep G) ⊤`**, with `h1Equiv_symm_mk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

section Z1

end Z1

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

/-- **`H¹(Spec A, G) ≃ H¹_cont(π₁, G_η̄)`** for lisse `G`. -/
def h1Equiv : H Λ G 1 ≃+ CurveCoh.H1 (EssSurj.fibRep A K G hG) ⊤ :=
  (AddEquiv.ofBijective (h1ToH A K hG) (h1ToH_bijective A K hG)).symm

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_P1H2 =====
section

/-!
# S4-EtCompact: `H^2(P^1, Λ) ≃ Λ` and `H^2_c(A^1, Λ) ≃ Λ` (O8c, file M6)

`k` algebraically closed, `l` prime invertible in `k`, `lⁿ • Λ = 0` (`n > 0`).

* `A1.subsingleton_h2`: `H^2(A^1, Λ) = 0` (`H2Pid.H_A1_two_eq_zero`);
* **`P1.nonempty_h2Equiv`**: `H^2(P^1, Λ) ≃+ Λ` (Mayer-Vietoris `P1.h2EquivGm` + `Gm.nonempty_h1Equiv`);
* **`A1.nonempty_hc2Equiv`**: `H^2_c(A^1, Λ) ≃+ Λ` (`A1.hcEquivP1`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {l n : ℕ} [Fact l.Prime]

/-- `H^2(A^1_k, Λ) = 0`. -/
theorem A1.subsingleton_h2 (hl : (l : k) ≠ 0) (hΛ : ((l ^ n : ℕ) : Λ) = 0) :
    Subsingleton (H Λ (unitSh Λ (A1 k)) 2) :=
  ⟨fun a b => by rw [H2Pid.H_A1_two_eq_zero k l hl n hΛ a, H2Pid.H_A1_two_eq_zero k l hl n hΛ b]⟩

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

theorem coe_iota_symm (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (x : maxUnram A' F) :
    (((iota p A' F FK AK hgen).symm x : maxUnram AK FK) : AlgebraicClosure FK) = iotaK F FK x := rfl

theorem coe_iota (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (y : maxUnram AK FK) :
    ((iota p A' F FK AK hgen y : maxUnram A' F) : AlgebraicClosure F) = (iotaK F FK).symm y := by
  rw [AlgEquiv.eq_symm_apply, ← coe_iota_symm p A' F FK AK hgen, AlgEquiv.symm_apply_apply]

/-- `ι` is `phiFK` on `FK` (it fixes `F`, sends the constants of `FK` to constants of `F̄`). -/
theorem iota_algebraMap (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (c : FK) :
    ((iota p A' F FK AK hgen (algebraMap FK (maxUnram AK FK) c) : maxUnram A' F) : AlgebraicClosure F) =
      phiFK F FK c := by
  rw [coe_iota p A' F FK AK hgen, AlgEquiv.symm_apply_eq]
  exact (iotaK_phiFK F FK c).symm

variable (q : ℕ)

/-- The preimage of `τ ∈ π₁^geo(A')`: `jι τ jι⁻¹`, `FK`-linear. -/
def conjPi1 (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (τ : pi1geo A' F q) : Pi1 AK FK :=
  AlgEquiv.ofRingEquiv (f := (conjAlg p A' F FK AK hgen τ).toRingEquiv) (conjAlg_fix p A' F FK AK q hgen τ hq)

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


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

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
/-- **F7**: `H1K` of `A¹` at `∞` is finite. -/
theorem finite_H1K_A1 [Finite M] (ρ : Representation Λ (Pi1 k[X] FK) M)
    (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK))) {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Finite (H1K ρ ⊤ (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ) := by
  have hρ' : IsOpen ((ρ.comp (psiInf k FK)).ker : Set (Gal (GenBr.genPt k[X]))) :=
    hρ.preimage (continuous_psiInf k FK)
  have := (finite_H1II k (ρ.comp (psiInf k FK)) (p := p) hρ' hl hlp hΛ).1
  refine finite_H1K_of ρ ⊤ _ hρ fun b => ?_
  exact finite_H1_of_pull (ρ.comp (psiInf k FK)) ρ (psiIIb k FK b) (continuous_psiIIb k FK b)
    (fun _ => rfl) (psiIIb_surjective k FK b)

end A1

end RamanujanPetersson.EtH2C

end

end


