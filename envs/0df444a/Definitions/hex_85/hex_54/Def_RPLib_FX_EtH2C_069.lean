-- Prove2me | Definitions.hex_85.hex_54.Def_RPLib_FX_EtH2C_069
-- name    : RPLib_FX_EtH2C_069
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:23:37.878158+00:00
-- url     : https://prove2.me/theorems/8554ebba-d23e-5cca-bf66-257c39645c2e
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 069
-- statement:
--   File 069 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_H2KA1`: S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_19.hex_18.Def_RPLib_F2_050
import Definitions.hex_8e.hex_fa.Def_RPLib_F2_067
import Definitions.hex_29.hex_f9.Def_RPLib_FX_EtH2C_068

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 069

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_H2KA1`: S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh
  Places

section GenConj

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

set_option synthInstance.maxHeartbeats 400000 in
/-- **`hI` for `A¹`**: `g ∈ inertP1 FK (chartA1 k) b ↔ φ g ∈ I(primeA1)`. -/
theorem hI_A1 (b : Bd (chartA1 k)) (g : (⊤ : Subgroup (Pi1 k[X] FK))) :
    (g : Pi1 k[X] FK) ∈ inertP1 FK (chartA1 k) b.1 ↔
      phiG p Fq k FK g ∈ (fun _ => inertiaP (primeA1 p Fq k FK)) (bdA1 p Fq k FK b) := by
  rw [bd_eq_inf k b, phiG_apply]
  exact mem_inertP1_A1_iff p Fq k FK g

end Asm2

end RamanujanPetersson.EtPi1Geo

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

variable (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

variable (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k]

include p Fq in
/-- **Inflation step**: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`). -/
theorem exists_inj_inf {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∃ F : H1 (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k)) →
      H1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)), Function.Injective F :=
  exists_inj_H1 _ _ _ _ (psiII k FK) (LinearEquiv.refl Λ M) (fun _ _ => rfl) fun c hc => by
    obtain ⟨cb, hcb, h⟩ := inf_desc p Fq k FK ρ hρ hl hlp hΛ hc
    exact ⟨cb, hcb, fun σ => (h σ).symm⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KA1 =====
section

/-!
# S4-EtH2-C (K3): the `K`-model cone `H²` at `∞` of `A¹` is bounded by the coinvariants

For `ρ` a representation of `π₁(R_fin, 𝔽_q(T))` on a finite `Λ`-module (`l ^ n = 0` in `Λ`, `l ∤ q`), with open
kernel: **`card_h2K_A1_le`**: `#H2K(ρ ∘ φ, ⊤, I∞) ≤ #H2c(ρ ∘ φ, ⊤)` (`= #M_(π₁geo)`), i.e. the cokernel of
`H¹(π₁(A¹_K), M) → H¹(I∞, M)` is at most the coinvariants. Chain: `h2KTr` along `eTop` (`hI_A1`), `h2KCnj`
by `gamInf` (`hJ_A1`), `h2KRe` along `bdA1`, `PerfectCx.h2Equiv_lisse` (`picDivU`, `picDivX`), `h2cA1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.Lefschetz
  RamanujanPetersson.CP4a RamanujanPetersson.PerfectCx Polynomial CurveCoh Places

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- **The `K`-model cone `H²` at `∞` is at most the coinvariants.** -/
theorem card_h2K_A1_le {Λ : Type} [CommRing Λ] [Finite Λ] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M]
    (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)
    (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq))))
    (hρ' : IsOpen ((ρ.comp (phiG p Fq k FK)).ker : Set (Pi1 k[X] FK)))
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq) (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) :
    Nat.card (H2K (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))
      (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1) hρ') ≤
      Nat.card (H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))) := by
  classical
  have : CharP (RatFunc Fq) p := charP_RF Fq p
  obtain ⟨e', -, hq⟩ := FiniteField.card Fq p
  have he : 0 < (e' : ℕ) := e'.pos
  have hl0 : (l : RatFunc Fq) ≠ 0 := by
    have h1 := cast_ne_zero_of_not_dvd (F := RatFunc Fq) hq he hlq 1
    rwa [pow_one] at h1
  have : Finite (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    finite_bdryS hq he
  letI : Fintype (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    Fintype.ofFinite _
  have : Nonempty (BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :=
    nonempty_bdry (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl)
  obtain ⟨E4, -⟩ := h2Equiv_lisse hq he hl0 n (picDivU Fq (RatFunc Fq) l hlq) (picDivX Fq (RatFunc Fq) l hlq n)
    (bdryInf Fq (RatFunc Fq)) (fun _ => Iff.rfl) hΛ ρ hρ
  have : Finite (H2c (ρ.comp (phiG p Fq k FK)) (⊤ : Subgroup (Pi1 k[X] FK))) :=
    Finite.of_surjective _ (Representation.Coinvariants.mk_surjective _)
  let E1 := h2KTr ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK)
    (fun _ : Bd (chartA1 k) => inertiaP (primeA1 p Fq k FK)) (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)
    (hI_A1 p Fq k FK) hρ hρ'
  let C2 := h2KCnj ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (fun b => gamInf p Fq k FK (bdA1 p Fq k FK b)) (fun _ : Bd (chartA1 k) => inertiaP (primeA1 p Fq k FK))
    (fun b => (bdryInf Fq (RatFunc Fq)).inertia (bdA1 p Fq k FK b)) (fun b g => hJ_A1 p Fq k FK (bdA1 p Fq k FK b) g)
    hρ
  have hC2 : Function.Injective C2 := h2KCnj_injective _ _ _ _ _ _ hρ
  let E3 := h2KRe ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) (bdA1 p Fq k FK)
    (bdryInf Fq (RatFunc Fq)).inertia hρ
  let E5 := (h2cA1 p Fq k FK ρ).symm
  exact Nat.card_le_card_of_injective (fun x => E5 (E4 (E3 (C2 (E1 x)))))
    (E5.injective.comp (E4.injective.comp (E3.injective.comp (hC2.comp E1.injective))))

end RamanujanPetersson.EtH2C

end

end


