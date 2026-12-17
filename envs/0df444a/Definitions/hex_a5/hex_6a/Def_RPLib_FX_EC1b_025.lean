-- Prove2me | Definitions.hex_a5.hex_6a.Def_RPLib_FX_EC1b_025
-- name    : RPLib_FX_EC1b_025
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:29:49.775488+00:00
-- url     : https://prove2.me/theorems/a56a2c0d-223d-571e-a07c-774ff4956841
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 025
-- statement:
--   File 025 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_Frob`: S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))
--   * `S4.Def_RP_EtArith_C1b_Main`: S4-Degeneration, C1G 7/15: **`bdAllA1_of_frobSpec`** (the C1b-general headline)
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
import Definitions.hex_d0.hex_10.Def_RPLib_FX_EC1b_017
import Definitions.hex_cc.hex_c9.Def_RPLib_FX_EC1b_018
import Definitions.hex_de.hex_3b.Def_RPLib_FX_EC1b_020

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 025

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_Frob`: S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))
* `S4.Def_RP_EtArith_C1b_Main`: S4-Degeneration, C1G 7/15: **`bdAllA1_of_frobSpec`** (the C1b-general headline)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_Frob =====
section

/-!
# S4-Degeneration, C1G 2/15: **`FrobSpec` on `A¹` as a stabiliser condition at `∞`** (task steps (1), (5))

Read through `eTop`/`gamInf` (`hA1 = hConj .. (hTr eTop bdA1 hB)`, `primeA1 = γ_s⁻¹ • P_s`):
* **`c1g_frobSpec_iff`**: `FrobSpec bdryInf Ψ (tauA1 τB) (hA1 Ψ τB hB) ↔ ∀ s, (Ψ · φ(hB (bdA1⁻¹ s))) • 𝔓∞ = 𝔓∞`
  (`𝔓∞ = primeA1`, `φ = phiG`); `c1g_frobSpec_const`, `c1g_stab_of_frobSpec`;
* **`c1g_inert_of_stab`**: two elements `h, h'` with `Ψ φ(h)`, `Ψ φ(h')` stabilising `𝔓∞` satisfy
  `h⁻¹ h' ∈ I_∞ = inertP1 FK (chartA1 k) ∞` (geometric stabilisers of a boundary prime are inertia,
  `stab_mem_inertia_K`, then `mem_inertP1_A1_iff`);
* `c1g_hB_inert`: two `FrobSpec` data have `hB` agreeing up to `I_∞` (task step (1); this replaces
  `frobSpec_unique` + `hstabD`, which give the same conclusion on the `BdryS` side).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean` (only `p Fq k FK` are used here)
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- **`FrobSpec` for `(τB, hB)` is the stabiliser condition `(Ψ · φ(hB b)) • 𝔓∞ = 𝔓∞`.** -/
theorem c1g_frobSpec_iff (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK) :
    Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) Ψ (EtArithC1.tauA1 p Fq k FK τB)
        (EtArithC1.hA1 p Fq k FK Ψ τB hB) ↔
      ∀ s, (Ψ * EtPi1Geo.phiG p Fq k FK (hB ((EtPi1Geo.bdA1 p Fq k FK).symm s))) • EtPi1Geo.primeA1 p Fq k FK =
        EtPi1Geo.primeA1 p Fq k FK := by
  -- from Def_RP_Lefschetz_FrobSpec.lean (`FrobSpec`), Def_RP_EtPi1Geo_Asm2.lean (`exists_gamInf`, `gamInf`,
  -- `phiG`, `bdA1`, `primeA1`), Def_RP_EtArith_C1_FrA1.lean (`tauA1`, `hA1`)
  unfold Lefschetz.FrobSpec
  refine forall_congr' fun s => ?_
  have hval : ((EtArithC1.hA1 p Fq k FK Ψ τB hB s : _) : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) =
      Ψ⁻¹ * ((EtPi1Geo.gamInf p Fq k FK s : _) : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) * Ψ *
        EtPi1Geo.phiG p Fq k FK (hB ((EtPi1Geo.bdA1 p Fq k FK).symm s)) *
        ((EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB s) : _) :
          Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))⁻¹ := by
    simp only [EtArithC1.hA1, EtArithC1.hConj, EtArithC1.hTr, Subgroup.coe_mul, Subgroup.coe_inv,
      CurveCoh.conjΓ_val, EtPi1Geo.he_A1] <;> rfl
  rw [hval]
  exact c1g_frob_iff Ψ ((EtPi1Geo.gamInf p Fq k FK s : _) : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    ((EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB s) : _) :
      Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (EtPi1Geo.phiG p Fq k FK (hB ((EtPi1Geo.bdA1 p Fq k FK).symm s))) _ _ _
    (EtPi1Geo.exists_gamInf p Fq k FK s).choose_spec
    (EtPi1Geo.exists_gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB s)).choose_spec
-- real mathematics assumed here: none

-- real mathematics assumed here: none

/-- **`FrobSpec` gives the stabiliser condition at every boundary point.** -/
theorem c1g_stab_of_frobSpec (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hS : Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) Ψ (EtArithC1.tauA1 p Fq k FK τB)
      (EtArithC1.hA1 p Fq k FK Ψ τB hB)) (b : Bd (chartA1 k)) :
    (Ψ * EtPi1Geo.phiG p Fq k FK (hB b)) • EtPi1Geo.primeA1 p Fq k FK = EtPi1Geo.primeA1 p Fq k FK := by
  have h1 := (c1g_frobSpec_iff p Fq k FK Ψ τB hB).1 hS (EtPi1Geo.bdA1 p Fq k FK b)
  rwa [Equiv.symm_apply_apply] at h1
-- real mathematics assumed here: none

-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Gen

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_Main =====
section

/-!
# S4-Degeneration, C1G 7/15: **`bdAllA1_of_frobSpec`** (the C1b-general headline)

For **any** lisse Weil sheaf `W` on `A¹` (no hypothesis on `I_∞`-invariants) and **any** boundary datum
`(τB, hB)` satisfying `FrobSpec`, `BdAllA1 τB hB` holds, given the OPEN core `C1gInfTw` (O1):

0. for the given extension `X₂` of `Λ` by `j_! W.G`, (O1) applied to `X₂` gives `h₀` (with `Ψ φ(h₀)` stabilising
   `𝔓∞`) and a lift `σI` of `σ` at `∞̄` (v3: both may depend on `X₂`);
1. (`c1g_stab_of_frobSpec`, `c1g_inert_of_stab`) `FrobSpec` makes `Ψ φ(hB b)` stabilise `𝔓∞`; so
   `h₀⁻¹ hB b ∈ I_∞` (task step (5): `hB` is fixed by `hspec` up to `I_∞`);
2. (`c1g_bdSigE_congr`) it suffices to prove `BdSigE` for the constant datum `b ↦ h₀`;
3. (`c1g_wbOf_tw`, `c1g_eps_tr`) at the only boundary point `b = ∞` this is (O1) for `X₂`, with the **same** lift
   `σI` of `σ` at `∞̄` on both sides (trap R13; the generic side is `Θ`, fixed by `sigTA1 φ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2
  RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP
  RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean`
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)
  (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **C1b-general**: `FrobSpec` for `(τB, hB)` gives `BdAllA1 τB hB` (given the OPEN core (O1)). -/
theorem bdAllA1_of_frobSpec (hcore : C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU)
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hspec : Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ)
      (EtArithC1.tauA1 p Fq k FK τB) (hA1 p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB)) :
    BdAllA1 p Fq k FK φ τ τA τK hs hτ Λ hU W hG τB hB := by
  -- from Def_RP_Degeneration_K8E.lean (`BdAllA1`)
  intro X₂ f g zero hS0
  -- (O1) for the one sheaf `X₂` of the extension (from Def_RP_EtArith_C1_RelE.lean: `RExt.hP`)
  obtain ⟨h0, σI, hσI, hstab, htw⟩ := hcore X₂ ((cE (chartA1 k) f g zero hS0).hP hG)
  -- step 1 (from Def_RP_EtArith_C1b_Frob.lean)
  have hinert : ∀ b : Bd (chartA1 k), ((fun _ => h0) b)⁻¹ * hB b ∈ Inert.inertP1 FK (chartA1 k) (τB b).1 :=
    fun b => c1g_inert_of_stab p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) h0 (hB b) (τB b) hstab
      (c1g_stab_of_frobSpec p Fq k FK (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ) τB hB hspec b)
  -- step 2 (from Def_RP_EtArith_C1b_Inv.lean)
  refine c1g_bdSigE_congr τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
    (hS1A1 k τ τA Λ hU W f g zero hS0) hG τB (fun _ => h0) hB ?_ hinert
  -- step 3 (from Def_RP_EtArith_C1b_Eps.lean); the only boundary point is `∞`
  intro b
  -- from Def_RP_EtPi1Geo_Asm2.lean (`bd_eq_inf`), Def_RP_EtArith_C1_AsmS.lean (`bInf`)
  obtain rfl : b = EtArithC1.bInf k := Subtype.ext (EtPi1Geo.bd_eq_inf k b)
  rw [show τB (EtArithC1.bInf k) = EtArithC1.bInf k from Subtype.ext (EtPi1Geo.bd_eq_inf k _)]
  -- CHECK: `g1A1 k τ τA Λ hU g` is `(pull (sigP1 τ).hom Λ).map g ≫ (pullUnit Λ (sigP1 τ).hom).inv` by `rfl`
  --   (`P1.cptOfSig_eP` is a structure projection of a `where`-definition); fallback: `by rw [g1A1]; rfl`
  exact c1g_wbOf_tw τ k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) hU W f g zero hS0
    (hS1A1 k τ τA Λ hU W f g zero hS0) hG rfl (EtArithC1.bInf k) h0 σI hσI htw
-- real mathematics assumed here: `hcore` = the OPEN lemma (O1) `C1gInfTw` (twisted specialization at `∞`,
-- independent of `W`, `τB`, `hB`; NOT equivalent to the conclusion). Nothing else: `hspec` is the task's own
-- hypothesis, and no hypothesis on `I_∞`-invariants of `W.G` is used.

-- real mathematics assumed here: `hcore` = OPEN (O1) `C1gInfTw` (as for `bdAllA1_of_frobSpec`)

end Gen

end RamanujanPetersson.Degeneration

end


end


