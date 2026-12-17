-- Prove2me | Definitions.hex_3c.hex_da.Def_RPLib_FX_EC1b_030
-- name    : RPLib_FX_EC1b_030
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:25:23.887484+00:00
-- url     : https://prove2.me/theorems/3cda3e38-c0b7-5aab-bfdf-07be863b76df
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 030
-- statement:
--   File 030 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
--   * `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f9.hex_8c.Def_RPLib_FX_EC1b_013
import Definitions.hex_7d.hex_79.Def_RPLib_FX_EC1b_014
import Definitions.hex_cc.hex_c9.Def_RPLib_FX_EC1b_018
import Definitions.hex_60.hex_69.Def_RPLib_FX_EC1b_019
import Definitions.hex_de.hex_3b.Def_RPLib_FX_EC1b_020

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 030

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
* `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_SigR =====
section

/-!
# S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)

`c = P1.cptOf j`, `d = P1.cptOfSig τ j σ hU` (`σ = specAut τA`), `W` a Weil sheaf on `(U, σ)`, `X₁ = c.ext (cut univ W.G)`.
For `S₀ : 0 → X₁ → X₂ → Λ → 0` and `S₁ : 0 → X₁ → eP^* X₂ → Λ → 0` with first map `trW⁻¹ ≫ eP^* f`:
* `psiM`/`psiW`: `ψ = a ∘ (res trW) ∘ Θ_{X₁}⁻¹ ∘ a⁻¹` on `G_η̄`;
* `sigR_hi` (`Θ_{X₂}⁻¹ ∘ i₀ = i₁ ∘ ψ`), `sigR_hρ` (`Θ_{X₂}⁻¹ (ρ₀ (adPi⁻¹ g) v) = ρ₁ g (Θ_{X₂}⁻¹ v)`);
* **`relE_sig`**: under `BdSig` (`w'₁ b = Θ_{X₂}⁻¹ (ρ₀ (h_b) w'₀ (τ_b))`), `relE (cE S₁)` is the class of
  `twP adPi⁻¹ ψ ρ τ_B h_B (relPair of cE S₀)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k)
  (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (hU : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) (W : WeilSh Λ (P1.cptOfSig τ j (specAut τA) hU).eX)

variable {X₂ : EtSh Λ (CurveHn.P1.cptOf j).P}
  (f : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ X₂) (g : X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P)
  (zero : f ≫ g = 0) (hS0 : (ShortComplex.mk f g zero).ShortExact)
  {f1 : ((CurveHn.P1.cptOf j).ext Λ).obj (cut Λ Set.univ W.G) ⟶ (pull (sigP1 τ).hom Λ).obj X₂}
  {g1 : (pull (sigP1 τ).hom Λ).obj X₂ ⟶ unitSh Λ (CurveHn.P1.cptOf j).P} {zero1 : f1 ≫ g1 = 0}
  (hS1 : (ShortComplex.mk f1 g1 zero1).ShortExact)

/-- **`relE (cE S₁)` is the class of the `(adPi⁻¹, ψ)`-twist of the relative pair of `cE S₀`** under `BdSig`
(`w'₁ b = Θ_{X₂}⁻¹ (ρ₀ (h_b) w'₀ (τ_B b))`) and a boundary point `b₀`. -/
theorem relE_sig [IsIntegrallyClosed A] [IsNoetherianRing A] (hG : IsLisse Λ W.G)
    (hf1 : f1 = (trW (P1.cptOfSig τ j (specAut τA) hU) W).inv ≫ (pull (sigP1 τ).hom Λ).map f)
    (τB : Bd j → Bd j) (hB : Bd j → Pi1 A K)
    (hBd : ∀ b, (cE j f1 g1 zero1 hS1).wbOf (fun b => (cE j f1 g1 zero1 hS1).eps b.1) b =
      (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (EssSurj.fibRep A K _ ((cE j f g zero hS0).hP hG) (hB b)
        ((cE j f g zero hS0).wbOf (fun b => (cE j f g zero hS0).eps b.1) (τB b))))
    (b₀ : Bd j) :
    ∃ hmem, (cE j f1 g1 zero1 hS1).relE K hG =
      CurveCoh.H1c.mk (EssSurj.fibRep A K W.G hG) ⊤ (fun b : Bd j => Inert.inertP1 K j b.1)
        ⟨twP (EtArithB1.adPi A K s τK hs).symm (psiW τ A K τA s τK hs hτ Λ j hU W) (EssSurj.fibRep A K W.G hG)
          τB hB (relPair ((cE j f g zero hS0).hR K hG) (cE j f g zero hS0).lift
            ((cE j f g zero hS0).wbOf (fun b => (cE j f g zero hS0).eps b.1))
            ((cE j f g zero hS0).wb_p (fun b => (cE j f g zero hS0).eps b.1)
              (fun b => (cE j f g zero hS0).eps_spec b.1) _ (cE j f g zero hS0).lift_spec)), hmem⟩ :=
  relClass_twP ((cE j f g zero hS0).hR K hG) ((cE j f1 g1 zero1 hS1).hR K hG) (EtArithB1.adPi A K s τK hs).symm
    (Th A K τA s τK hs hτ Λ j (sigP1 τ) hU X₂).inv.hom (psiW τ A K τA s τK hs hτ Λ j hU W)
    (sigR_hi τ A K τA s τK hs hτ Λ j hU W f g zero hS0 hS1 hf1)
    (sigR_hρ τ A K τA s τK hs hτ Λ j hU W f g zero hS0 hS1 hG) _ _ _ τB hB _ _ _
    ((cE j f1 g1 zero1 hS1).wb_p (fun b => (cE j f1 g1 zero1 hS1).eps b.1)
      (fun b => (cE j f1 g1 zero1 hS1).eps_spec b.1) _ (cE j f1 g1 zero1 hS1).lift_spec)
    ((cE j f1 g1 zero1 hS1).wbOf_fix K hG _) ((cE j f1 g1 zero1 hS1).hcl K hG _)
    ((cE j f1 g1 zero1 hS1).hcl K hG _) hBd b₀ (EtArithB1.adPi A K s τK hs (hB b₀))
    ((EtArithB1.adPi A K s τK hs).symm_apply_apply _)

end RamanujanPetersson.EtArithC1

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

/-- **The twisted pair through `h1cA1` is CurveCoh's `frobH1c`.** -/
theorem h1cA1_twP (pr : ((⊤ : Subgroup (Pi1 k[X] FK)) → M) × (Bd (chartA1 k) → M))
    (hp : pr ∈ Z1c (ρ.comp (phiG p Fq k FK)) ⊤ (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1))
    (hp' : twP α (ρ Ψ) (ρ.comp (phiG p Fq k FK)) τB hB pr ∈
      Z1c (ρ.comp (phiG p Fq k FK)) ⊤ (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)) :
    h1cA1 p Fq k FK ρ (H1c.mk (ρ.comp (phiG p Fq k FK)) ⊤
      (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1) ⟨twP α (ρ Ψ) (ρ.comp (phiG p Fq k FK)) τB hB pr, hp'⟩) =
      frobH1c ρ (pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq))
        (bdryInf Fq (RatFunc Fq)).inertia Ψ (tauA1 p Fq k FK τB) (hA1 p Fq k FK Ψ τB hB)
        (compatA1 p Fq k FK Ψ α hα τB hB hBc) (h1cA1 p Fq k FK ρ
          (H1c.mk (ρ.comp (phiG p Fq k FK)) ⊤ (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1) ⟨pr, hp⟩)) :=
  trConj_twP ρ (phiG p Fq k FK) (eTop p Fq k FK) (he_A1 p Fq k FK) (bdA1 p Fq k FK)
    (fun _ => inertiaP (primeA1 p Fq k FK)) (fun b : Bd (chartA1 k) => inertP1 FK (chartA1 k) b.1)
    (hI_A1 p Fq k FK) Ψ α hα τB hB hBc (gamInf p Fq k FK) _ (hJ_A1 p Fq k FK) pr hp hp'

end A1

end RamanujanPetersson.EtArithC1

end


end


