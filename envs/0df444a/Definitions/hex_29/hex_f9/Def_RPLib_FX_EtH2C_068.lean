-- Prove2me | Definitions.hex_29.hex_f9.Def_RPLib_FX_EtH2C_068
-- name    : RPLib_FX_EtH2C_068
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:19:29.041311+00:00
-- url     : https://prove2.me/theorems/29f90e16-e4a4-5dc0-9eb8-a88e07d35d13
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 068
-- statement:
--   File 068 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_InfC3`: S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_ed.hex_3c.Def_RPLib_FX_EtH2C_067

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 068

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_InfC3`: S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`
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

/-- **The boundary bijection** `Bd (chartA1 k) ≃ BdryS` (both are the single point `∞`). -/
def bdA1 : Bd (chartA1 k) ≃
    BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) where
  toFun _ := sInf p Fq k FK
  invFun _ := ⟨P1.infPt k, infPt_notMem k⟩
  left_inv b := Subtype.ext (bd_eq_inf k b).symm
  right_inv s := (bdryS_subsingleton_A1 p Fq).elim _ _

/-- The conjugating elements `γ_s ∈ π₁^geo` with `primeA1 = γ_s⁻¹ • P_s`. -/
def gamInf (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :
    pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
  (exists_gamInf p Fq k FK s).choose

set_option synthInstance.maxHeartbeats 400000 in
/-- **`hJ` for `A¹`**: the inertia family of `bdryInf` is `I(primeA1)` conjugated by `gamInf`. -/
theorem hJ_A1 (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)))
    (g : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) :
    (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) ∈ (bdryInf Fq (RatFunc Fq)).inertia s ↔
      (((gamInf p Fq k FK s)⁻¹ * g * gamInf p Fq k FK s : pi1geo _ _ _) : Pi1 _ _) ∈
        (fun _ => inertiaP (primeA1 p Fq k FK)) s :=
  hJ_of _ (bdryInf Fq (RatFunc Fq)).P (primeA1 p Fq k FK) (gamInf p Fq k FK)
    (fun s => (exists_gamInf p Fq k FK s).choose_spec) s g

end Asm2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_InfC3 =====
section

/-!
# S4-EtH2-C phase T (InfC3): inflation from `I∞` onto `H¹(II, M)`

* **`inf_desc`**: for a representation `ρ` of `π₁(A¹)` with open kernel on a `Λ`-module (`l ^ m = 0` in `Λ`,
  `l ≠ p`), every locally constant 1-cocycle `c` of `II` (acting through `ψ∞`) is inflated from a locally constant
  1-cocycle `c̄` of `I∞`: `c σ = c̄ (ψ∞ σ)`. (Tame vanishing `z1_eq_zero_of_tame` on `ker ψ∞ ∩ II` with `P = Pw`,
  `hT_inf`; descent `exists_desc` along `ψ∞` with `II` closed.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

include p Fq in
/-- **Inflation `H¹(I∞, M) ↠ H¹(II, M)` (cocycle level).** -/
theorem inf_desc {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK)))
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k))) :
    ∃ cb ∈ Z1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)), ∀ σ, c σ = cb (psiII k FK σ) := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  have hcc : ∀ g h : GenPt.II k[X] (tInf k), c (g * h) = c g + ρ (psiInf k FK g) (c h) := hc.2
  have hρ' : IsOpen (((ρ.comp (psiInf k FK)).ker : Subgroup (Gal (GenBr.genPt k[X]))) :
      Set (Gal (GenBr.genPt k[X]))) := by
    rw [← MonoidHom.comap_ker]
    exact hρ.preimage (continuous_psiInf k FK)
  have hker : ∀ n : GenPt.II k[X] (tInf k), psiInf k FK n = 1 → c n = 0 := fun n hn =>
    z1_eq_zero_of_tame (ρ.comp (psiInf k FK)) (GenPt.II k[X] (tInf k)) hc hρ'
      (AbsWild.Pw k[X] k (h0I k) (hkI k)) (pw_le_II k)
      (AbsWild.proUnit_pw k[X] k (h0I k) (hkI k) (p := p) Λ hl hlp hΛ)
      (by rw [MonoidHom.comp_apply, hn, map_one])
      (fun V hV _ => hT_inf p Fq k FK hl hlp hΛ hn V hV)
  have hfib : ∀ σ τ : GenPt.II k[X] (tInf k), psiInf k FK σ = psiInf k FK τ → c σ = c τ := by
    intro σ τ h
    have hn : psiInf k FK ((τ⁻¹ * σ : GenPt.II k[X] (tInf k)) : Gal (GenBr.genPt k[X])) = 1 := by
      show psiInf k FK ((τ : Gal (GenBr.genPt k[X]))⁻¹ * σ) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    rw [← mul_inv_cancel_left τ σ, hcc, hker _ hn, map_zero, add_zero]
  obtain ⟨cb0, hcb0, hcb0e⟩ := exists_desc (GenPt.II k[X] (tInf k)) (isClosed_II k[X] (tInf k))
    (psiInf k FK) (continuous_psiInf k FK) hc.1 hfib
  have hmem : ∀ τ : inertP1 FK (chartA1 k) (P1.infPt k),
      (τ : Pi1 k[X] FK) ∈ (GenPt.II k[X] (tInf k)).map (psiInf k FK) := fun τ => by
    rw [map_II_psiInf k FK]
    exact τ.2
  let cb : inertP1 FK (chartA1 k) (P1.infPt k) → M := fun τ => cb0 ⟨τ, hmem τ⟩
  have hcbe : ∀ σ, cb (psiII k FK σ) = c σ := fun σ => hcb0e σ
  refine ⟨cb, ⟨hcb0.comp_continuous (continuous_subtype_val.subtype_mk _), fun a b => ?_⟩, fun σ => (hcbe σ).symm⟩
  obtain ⟨σ, rfl⟩ := psiII_surjective k FK a
  obtain ⟨τ, rfl⟩ := psiII_surjective k FK b
  rw [← map_mul, hcbe, hcbe, hcbe, hcc, coe_psiII]

end RamanujanPetersson.EtH2C

end

end


