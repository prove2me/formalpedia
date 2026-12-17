-- Prove2me | Definitions.hex_cc.hex_c9.Def_RPLib_FX_EC1b_018
-- name    : RPLib_FX_EC1b_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:57:03.159547+00:00
-- url     : https://prove2.me/theorems/ccc9c332-c395-538e-9179-63c6182e3300
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 018
-- statement:
--   File 018 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
--   * `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
--   * `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_b7.hex_54.Def_RPLib_FX_EC1b_007

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 018

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1b_SpPullS`: S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)
* `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
* `S4.Def_RP_EtArith_C1b_WBd`: S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1b_SpPullS =====
section

/-!
# S4-Degeneration, C1G 12/15: **twisted specialization of `σ^*G` for an arbitrary lift `S`** (v3)

`c1g_sp_pull_tw` (part 2 of v2) with `eG⁻¹` (built from the chosen `sLift`) replaced by
`c1gEinv S G = pullStalkIso⁻¹ ∘ stalkMor (Spec S) : G_η̄ ⟶ (σ^*G)_η̄` for any `S` with `S ∘ ι = ι ∘ τA`:

**`c1g_sp_pull_twS`**: one `g ∈ Gal(η)` such that for every sheaf `G` on `Spec A` and `x ∈ G_{t̄₁}`
  `sp_{t₂}^{σ^*G} (tr_θ x) = c1gEinv S G (g · sp_{t₁}^G x)`.
For `S = sLift A K s τK hs`, `c1gEinv S G = (eG A K τA s τK hs hτ Λ G).inv` (`c1g_einv_sLift`, by `eG_inv_apply`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithB1

section Einv

variable (A : Type) [CommRing A] [IsDomain A] (τA : A ≃+* A)
  (S : SeparableClosure (genField A) ≃+* SeparableClosure (genField A))
  (hS : ∀ a : A, S (iotaG A a) = iotaG A (τA a)) (Λ : Type) [CommRing Λ]

/-- Germs under `c1gEinv S ∘ g`. -/
theorem c1g_einv_galRep_germ (G : EtSh Λ (Spec (CommRingCat.of A))) (g : Gal (genPt A))
    (W : (Spec (CommRingCat.of A)).Etale) (b : (geomPtAt (genPt A)).point.fiber.obj W) (z : G.obj.obj (op W)) :
    (c1gEinv A τA S hS Λ G).hom
        (galRep Λ G (genPt A) g (((geomPtAt (genPt A)).point.toPresheafFiber W b G.obj).hom z)) =
      ((geomPtAt (genPt A)).point.toPresheafFiber ((etPull (EtArithA.specAut τA).hom).obj W)
        ((fiberMapIso (EtArithA.specAut τA).hom (geomPtAt (genPt A))).hom.app W
          ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S)
            (c1g_sigSp_comp A τA S hS)).hom.app W ((EtSheaves.galAct (genPt A) g).app W b)))
        ((pull (EtArithA.specAut τA).hom Λ).obj G).obj).hom
        (EtPBC.EtMV.pbSec (EtArithA.specAut τA).hom z) := by
  -- from Def_RP_EtSheaves_SpecEq.lean (`galRep_germ`)
  have h0 := EtSheaves.galRep_germ (Λ := Λ) (F := G) (x := genPt A) (σ := g) (U := W) (a := b) (z := z)
  -- from Def_RP_EtPBC_C1_StkTr.lean (`stalkMor_germ`)
  have h1 := EtPBC.C1.stalkMor_germ (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S)
    (c1g_sigSp_comp A τA S hS) Λ G W ((EtSheaves.galAct (genPt A) g).app W b) z
  -- from Def_RP_EtArith_P_H0Sq.lean (`pullStalkIso_inv_germ`)
  have h2 := EtArithP.pullStalkIso_inv_germ (EtArithA.specAut τA).hom (geomPtAt (genPt A)) G W
    ((EtPBC.C1.ptMor (geomPtAt (genPt A)) (sigPt A τA) (c1gSigSp A S)
      (c1g_sigSp_comp A τA S hS)).hom.app W ((EtSheaves.galAct (genPt A) g).app W b)) z
  rw [c1gEinv, ModuleCat.hom_comp, LinearMap.comp_apply, ← h0, h1]
  exact h2
-- real mathematics assumed here: none

-- real mathematics assumed here: none

end Einv

section Tw

-- the variables of `Def_RP_EtArith_B1_SpTwB.lean`, with `S, hS` in place of `K, s, τK, hs, hτ`

-- real mathematics assumed here: none (`c1g_fib_twS`, proved in C1G_FibS)

end Tw

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1_FrA1 =====
section

/-!
# S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`

For any representation `ρ` of `π₁(R_fin, 𝔽_q(T))`, `Ψ ∈ π₁(R_fin, 𝔽_q(T))` and `α` on `π₁(k[X])` with
`cmpR (α x) = Ψ⁻¹ (cmpR x) Ψ` (`hα`), and boundary data `(τ_B, h_B)` on `Bd (chartA1 k)` compatible with the
inertia (`hBc : h_B⁻¹ α(I_t) h_B ⊆ I_{τ_B t}`):
* `tauA1`, `hA1`: the transported boundary data, `compatA1`: `BdryCompat` for `bdryInf`;
* **`h1cA1_twP`**: `h1cA1 [twP α (ρ Ψ) (ρ ∘ φ) τ_B h_B p] = frobH1c ρ Ψ (tauA1, hA1) (h1cA1 [p])`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.CP4a
  RamanujanPetersson.CurveCoh Polynomial Places

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) M)
  (Ψ : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (α : Pi1 k[X] FK → Pi1 k[X] FK)
  (hα : ∀ x : (⊤ : Subgroup (Pi1 k[X] FK)), eTop p Fq k FK ⟨α x, trivial⟩ =
    conjΓ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ (eTop p Fq k FK x))
  (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
  (hBc : ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ inertP1 FK (chartA1 k) t.1 →
    (hB t)⁻¹ * α y * hB t ∈ inertP1 FK (chartA1 k) (τB t).1)

/-- The boundary elements of `bdryInf` induced by `h_B`. -/
abbrev hA1 : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) →
    pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) :=
  hConj (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ (gamInf p Fq k FK)
    (tauA1 p Fq k FK τB) (hTr (eTop p Fq k FK) (bdA1 p Fq k FK) hB)

include hα hBc in
theorem compatA1 : BdryCompat (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (bdryInf Fq (RatFunc Fq)).inertia Ψ (tauA1 p Fq k FK τB) (hA1 p Fq k FK Ψ τB hB) :=
  compat_conj _ _ (compat_tr (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK) (bdA1 p Fq k FK)
    (fun _ => inertiaP (primeA1 p Fq k FK)) (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)
    (hI_A1 p Fq k FK) Ψ α hα τB hB hBc) (gamInf p Fq k FK) _ (hJ_A1 p Fq k FK)

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1b_WBd =====
section

/-!
# S4-Degeneration, C1W 2/11: **the boundary datum on `A¹`** (task part (a))

`BdryS` of `A¹_{𝔽_q} ⊆ P¹` is the single point `∞` (`bdryS_subsingleton_A1`), so the true boundary permutation
`trueTau` is `tauA1 τB` for every `τB`. We take `τB := id` and solve `hA1 Ψ id hB = trueH` for `hB`:
* `hBofH Ψ τB h0`: the `hB` with `hA1 Ψ τB (hBofH Ψ τB h0) = h0` (`hA1_hBofH`);
* `tauA1_eq_trueTau`; **`frobSpec_A1`**: `FrobSpec bdryInf Ψ (tauA1 id) (hA1 Ψ id (hBA1 Ψ))`;
* **`hBc_A1`**: any `FrobSpec` datum satisfies the source compatibility `hBc` (C1's `compat_conj ∘ compat_tr`
  read backwards, `frobSpec_compat`);
* **`exists_bdryDatum_A1`**: one `(τB, hB)` with `hBc` (for `α = (adPi ..).symm`) and `FrobSpec`.
Nothing here depends on the sheaf: the same `(τB, hB)` serves every Weil sheaf (task trap 1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean`
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k) (W : WeilSh Λ (P1.cptOfSig τ (chartA1 k) (specAut τA) hU).eX) (hG : IsLisse Λ W.G)

/-- **The `hB` solving `hA1 Ψ τB hB = h0`**: `hB b = eTop⁻¹ ((Ψ⁻¹ γ_s Ψ)⁻¹ · h0_s · γ_{τ s})`, `s = bdA1 b`. -/
def hBofH (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (τB : Bd (chartA1 k) → Bd (chartA1 k))
    (h0 : CP4a.BdryS (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Places.Rinf Fq (RatFunc Fq)) →
      CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (b : Bd (chartA1 k)) : Pi1 k[X] FK :=
  -- from Def_RP_EtPi1Geo_Asm2.lean (`eTop`, `gamInf`, `bdA1`), Def_RP_EtArith_C1_FrA1.lean (`tauA1`)
  (((EtPi1Geo.eTop p Fq k FK).symm
    ((CurveCoh.conjΓ (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ
        (EtPi1Geo.gamInf p Fq k FK (EtPi1Geo.bdA1 p Fq k FK b)))⁻¹ * h0 (EtPi1Geo.bdA1 p Fq k FK b) *
      EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB (EtPi1Geo.bdA1 p Fq k FK b))) :
    (⊤ : Subgroup (Pi1 k[X] FK))) : Pi1 k[X] FK)

/-- `eTop` of `hBofH`. -/
theorem eTop_hBofH (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (τB : Bd (chartA1 k) → Bd (chartA1 k))
    (h0 : CP4a.BdryS (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Places.Rinf Fq (RatFunc Fq)) →
      CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
    (b : Bd (chartA1 k)) :
    EtPi1Geo.eTop p Fq k FK ⟨hBofH p Fq k FK Ψ τB h0 b, trivial⟩ =
      (CurveCoh.conjΓ (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ
        (EtPi1Geo.gamInf p Fq k FK (EtPi1Geo.bdA1 p Fq k FK b)))⁻¹ * h0 (EtPi1Geo.bdA1 p Fq k FK b) *
      EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB (EtPi1Geo.bdA1 p Fq k FK b)) := by
  -- `⟨↑x, trivial⟩ = x` for `x : ⊤` is `Subtype.ext rfl` (both coercions are the same term)
  have e1 : (⟨hBofH p Fq k FK Ψ τB h0 b, trivial⟩ : (⊤ : Subgroup (Pi1 k[X] FK))) =
      (EtPi1Geo.eTop p Fq k FK).symm
        ((CurveCoh.conjΓ (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ
          (EtPi1Geo.gamInf p Fq k FK (EtPi1Geo.bdA1 p Fq k FK b)))⁻¹ * h0 (EtPi1Geo.bdA1 p Fq k FK b) *
        EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB (EtPi1Geo.bdA1 p Fq k FK b))) :=
    Subtype.ext rfl
  rw [e1, ContinuousMulEquiv.apply_symm_apply]
-- real mathematics assumed here: none

/-- **`hA1 Ψ τB (hBofH Ψ τB h0) = h0`.** -/
theorem hA1_hBofH (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (τB : Bd (chartA1 k) → Bd (chartA1 k))
    (h0 : CP4a.BdryS (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Places.Rinf Fq (RatFunc Fq)) →
      CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) :
    hA1 p Fq k FK Ψ τB (hBofH p Fq k FK Ψ τB h0) = h0 := by
  -- from Def_RP_EtArith_C1_FrA1.lean (`hA1` = `hConj .. (hTr ..)`), Def_RP_EtArith_C1_TwC.lean (`hConj`, `hTr`)
  funext s
  have h1 := eTop_hBofH p Fq k FK Ψ τB h0 ((EtPi1Geo.bdA1 p Fq k FK).symm s)
  rw [Equiv.apply_symm_apply] at h1
  show CurveCoh.conjΓ (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ
      (EtPi1Geo.gamInf p Fq k FK s) *
      EtPi1Geo.eTop p Fq k FK ⟨hBofH p Fq k FK Ψ τB h0 ((EtPi1Geo.bdA1 p Fq k FK).symm s), trivial⟩ *
      (EtPi1Geo.gamInf p Fq k FK (EtArithC1.tauA1 p Fq k FK τB s))⁻¹ = h0 s
  rw [h1]
  -- CHECK: `group` in the subgroup `pi1geo` (a `Group`); fallback
  --   `simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]`
  group
-- real mathematics assumed here: none

-- real mathematics assumed here: none (`bdryS_subsingleton_A1`, Asm2)

/-- **The boundary elements of the datum**: `hBA1 Ψ = hBofH Ψ id (trueH bdryInf Ψ)`. -/
def hBA1 (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) : Bd (chartA1 k) → Pi1 k[X] FK :=
  hBofH p Fq k FK Ψ id (CP4a.trueH (CP4a.bdryInf Fq (RatFunc Fq)) Ψ)

-- real mathematics assumed here: none (`frobSpec_true`, FrobSpec)

/-- **`FrobSpec` gives the source compatibility `hBc`** for any `α` with `cmpR (α x) = Ψ⁻¹ (cmpR x) Ψ`. -/
theorem hBc_A1 (Ψ : Pi1 (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq)) (α : Pi1 k[X] FK → Pi1 k[X] FK)
    (hα : ∀ x : (⊤ : Subgroup (Pi1 k[X] FK)), EtPi1Geo.eTop p Fq k FK ⟨α x, trivial⟩ =
      CurveCoh.conjΓ (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq)) Ψ
        (EtPi1Geo.eTop p Fq k FK x))
    (τB : Bd (chartA1 k) → Bd (chartA1 k)) (hB : Bd (chartA1 k) → Pi1 k[X] FK)
    (hS : Lefschetz.FrobSpec (CP4a.bdryInf Fq (RatFunc Fq)) Ψ (EtArithC1.tauA1 p Fq k FK τB)
      (hA1 p Fq k FK Ψ τB hB)) :
    ∀ (t : Bd (chartA1 k)) (y : Pi1 k[X] FK), y ∈ Inert.inertP1 FK (chartA1 k) t.1 →
      (hB t)⁻¹ * α y * hB t ∈ Inert.inertP1 FK (chartA1 k) (τB t).1 :=
  -- from Def_RP_EtPi1Geo_Asm2.lean (`phiG`, `he_A1`, `hI_A1`, `hJ_A1`, `inertiaP`, `primeA1`),
  -- Def_RP_Lefschetz_FrobSpec.lean (`frobSpec_compat`); the argument lists are those of `compatA1` (FrA1)
  c1w_hBc_of_compat (EtPi1Geo.phiG p Fq k FK) (EtPi1Geo.eTop p Fq k FK) (EtPi1Geo.he_A1 p Fq k FK)
    (EtPi1Geo.bdA1 p Fq k FK) (fun _ => EtPi1Geo.inertiaP (EtPi1Geo.primeA1 p Fq k FK))
    (fun b : Bd (chartA1 k) => Inert.inertP1 FK (chartA1 k) b.1) (EtPi1Geo.hI_A1 p Fq k FK) Ψ α hα τB hB
    (c1w_compat_unconj (CurveCoh.pi1geo (Places.Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
      (fun _ => EtPi1Geo.inertiaP (EtPi1Geo.primeA1 p Fq k FK)) (ψ := Ψ)
      (τ := EtArithC1.tauA1 p Fq k FK τB) (h := hTr (EtPi1Geo.eTop p Fq k FK) (EtPi1Geo.bdA1 p Fq k FK) hB)
      (EtPi1Geo.gamInf p Fq k FK) (CP4a.bdryInf Fq (RatFunc Fq)).inertia (EtPi1Geo.hJ_A1 p Fq k FK)
      -- `hA1 Ψ τB hB` is the abbrev `hConj .. (gamInf ..) (tauA1 τB) (hTr ..)` (FrA1), so this is `hc`
      (Lefschetz.frobSpec_compat (CP4a.bdryInf Fq (RatFunc Fq)) hS))
-- real mathematics assumed here: none; `hS : FrobSpec ..` and `hα` are inputs (`hS` is the boundary Frobenius condition, `hBc` its
--   consequence through `frobSpec_compat`; not equivalent)

-- real mathematics assumed here: none (`frobSpec_true`, `frobSpec_compat`, `bdryS_subsingleton_A1`, `hα_A1`: finished library
--   theorems)

end Gen

end RamanujanPetersson.Degeneration

end


end


