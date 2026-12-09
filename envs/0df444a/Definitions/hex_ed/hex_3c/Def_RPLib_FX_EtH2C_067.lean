-- Prove2me | Definitions.hex_ed.hex_3c.Def_RPLib_FX_EtH2C_067
-- name    : RPLib_FX_EtH2C_067
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:17:42.685215+00:00
-- url     : https://prove2.me/theorems/ed3c8a6f-c37c-543f-93fc-0073755f93d6
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 067
-- statement:
--   File 067 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_af.hex_38.Def_RPLib_FX_EtH2C_048
import Definitions.hex_af.hex_f1.Def_RPLib_FX_EtH2C_066

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 067

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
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

/-- The boundary point of `𝔽_q(T)` over `∞` (the class of `primeA1`). -/
def sInf : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) :=
  Quotient.mk _ ⟨primeA1 p Fq k FK, isBdryPrime_primeA1 p Fq k FK⟩

theorem exists_gamInf (s : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq))) :
    ∃ γ : pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq),
      primeA1 p Fq k FK = ((γ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))⁻¹ • (bdryInf Fq (RatFunc Fq)).P s := by
  obtain ⟨s0, g, hg, h⟩ := (bdryInf Fq (RatFunc Fq)).cover _ (isBdryPrime_primeA1 p Fq k FK)
  obtain rfl : s0 = s := (bdryS_subsingleton_A1 p Fq).elim _ _
  exact ⟨⟨g, hg⟩⁻¹, by rw [Subgroup.coe_inv, inv_inv]; exact h⟩

end Asm2

end RamanujanPetersson.EtPi1Geo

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

include p Fq in
/-- **The tame step at `∞`.** -/
theorem hT_inf {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) {Λ : Type} [CommRing Λ] {m : ℕ}
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) {n : GenPt.II k[X] (tInf k)} (hn : psiInf k FK n = 1)
    (V : Subgroup (Gal (GenBr.genPt k[X]))) (hV : IsOpen (V : Set (Gal (GenBr.genPt k[X])))) :
    ∃ u : ℕ, IsUnit (u : Λ) ∧ ∃ v ∈ V, ∃ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k),
      (n : Gal (GenBr.genPt k[X])) ^ u = v * π := by
  have : CharP k p := charP_of_injective_algebraMap (algebraMap Fq k).injective p
  obtain ⟨L, hL⟩ := exists_level k V hV
  have hc0 : Nat.card (DL k L) ≠ 0 := Nat.card_pos.ne'
  have : NeZero (l ^ (Nat.card (DL k L)).factorization l) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨θ, hθs, hθc⟩ := exists_tameChar_inertP1 p Fq k FK
    (cast_pow_ne_zero_RF p Fq hl hlp ((Nat.card (DL k L)).factorization l))
  let χ := θ.comp (psiII k FK)
  obtain ⟨L'', hL''⟩ := exists_level_of_isLocallyConstant k χ (hθc.comp_continuous (continuous_psiII k FK))
  have := isCyclic_KL k (L ⊔ L'')
  have hχn : χ n = 1 := by
    show θ (psiII k FK n) = 1
    have : psiII k FK n = 1 := Subtype.ext hn
    rw [this, map_one]
  have hW := tame_pow_mem (phiL k L) (WL k L) (KL k (L ⊔ L''))
    ((KL_mono k (p := p) le_sup_left).trans (KL_le_comap k L)) χ (hθs.comp (psiII_surjective k FK))
    (KL_le_ker_chi p k hl hlp χ hL'' le_sup_right) hχn (u := ordCompl[l] (Nat.card (DL k L)))
    (dvd_of_eq (Nat.ordProj_mul_ordCompl_eq_self _ l).symm)
  have hW' : fL k L ((n : Gal (GenBr.genPt k[X])) ^ ordCompl[l] (Nat.card (DL k L))) ∈
      AbsWild.W k (h0I k) (hkI k) L :=
    (AbsWild.mem_W_iff k (h0I k) (hkI k) L _).2 hW
  obtain ⟨π, hπ, hfπ⟩ := exists_pw_of_mem_W k (p := p) L hW'
  refine ⟨ordCompl[l] (Nat.card (DL k L)), AbsWild.isUnit_natCast_of_not_dvd hl hΛ (Nat.not_dvd_ordCompl hl hc0),
    (n : Gal (GenBr.genPt k[X])) ^ ordCompl[l] (Nat.card (DL k L)) * π⁻¹, hL _ ?_, π, hπ,
    (inv_mul_cancel_right _ _).symm⟩
  rw [map_mul, map_inv, hfπ, mul_inv_cancel]

end Tame

end RamanujanPetersson.EtH2C

end

end


