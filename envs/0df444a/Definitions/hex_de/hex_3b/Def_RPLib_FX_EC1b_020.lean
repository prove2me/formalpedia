-- Prove2me | Definitions.hex_de.hex_3b.Def_RPLib_FX_EC1b_020
-- name    : RPLib_FX_EC1b_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:00:57.969588+00:00
-- url     : https://prove2.me/theorems/de3b40dc-b8e4-5c14-b81b-16866e6d704e
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 020
-- statement:
--   File 020 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_TrCj`: S4-EtArith-C1, R5b (TrCj): the twisted pair through `h1cTr ≫ h1cConj` is `frobH1c` (generic)
--   * `S4.Def_RP_EtArith_C1b_Core`: S4-Degeneration, C1G 6/15: **the OPEN core (O1): twisted specialization at `∞`** (v3: weakened)
--   * `S4.Def_RP_EtArith_C1b_RedA`: S4-EtArith-C1b: generic forms of (O1) and of its specialization input
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_51.hex_8a.Def_RPLib_FX_EtCupB_003
import Definitions.hex_45.hex_b0.Def_RPLib_FX_EC1b_002
import Definitions.hex_b7.hex_54.Def_RPLib_FX_EC1b_007
import Definitions.hex_6c.hex_8f.Def_RPLib_FX_EC1b_008
import Definitions.hex_56.hex_21.Def_RPLib_FX_EC1b_011

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 020

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_TrCj`: S4-EtArith-C1, R5b (TrCj): the twisted pair through `h1cTr ≫ h1cConj` is `frobH1c` (generic)
* `S4.Def_RP_EtArith_C1b_Core`: S4-Degeneration, C1G 6/15: **the OPEN core (O1): twisted specialization at `∞`** (v3: weakened)
* `S4.Def_RP_EtArith_C1b_RedA`: S4-EtArith-C1b: generic forms of (O1) and of its specialization input
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_TrCj =====
section

/-!
# S4-EtArith-C1, R5b (TrCj): the twisted pair through `h1cTr ≫ h1cConj` is `frobH1c` (generic)

For a representation `ρ` of `G`, `φ : P →* G` onto an open normal `Γ` (`e`, `he`), boundary transport `σ`, the
inertia families `I`, `I'`, `J`, and `α` on `P` with `e (α x) = Ψ⁻¹ (e x) Ψ` (`hα`) and boundary data `(τ_B, h_B)`
compatible with the inertia (`hBc`):
* **`trConj_twP`**: `(h1cTr ≫ h1cConj) [twP α (ρ Ψ) (ρ ∘ φ) τ_B h_B p] = frobH1c ρ Ψ (..) ((h1cTr ≫ h1cConj) [p])`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.CurveCoh RamanujanPetersson.EtPi1Geo

section Gen

variable {k : Type} [CommRing k] {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : P →* G)
  {Γ : Subgroup G} [Γ.Normal] (e : (⊤ : Subgroup P) ≃ₜ* Γ) (he : ∀ g, ((e g : Γ) : G) = φ g)
  {S S' : Type} (σ : S' ≃ S) (I : S → Subgroup G) (I' : S' → Subgroup P)
  (hI : ∀ (s' : S') (g : (⊤ : Subgroup P)), (g : P) ∈ I' s' ↔ φ g ∈ I (σ s'))
  (Ψ : G) (α : P → P) (hα : ∀ x : (⊤ : Subgroup P), e ⟨α x, trivial⟩ = conjΓ Γ Ψ (e x))
  (τB : S' → S') (hB : S' → P)
  (hBc : ∀ (t : S') (y : P), y ∈ I' t → (hB t)⁻¹ * α y * hB t ∈ I' (τB t))
  (γ : S → Γ) (J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

/-- Generic: `(h1cTr ≫ h1cConj) [twP p] = frobH1c Ψ ((h1cTr ≫ h1cConj) [p])`. -/
theorem trConj_twP (pr : ((⊤ : Subgroup P) → M) × (S' → M)) (hp : pr ∈ Z1c (ρ.comp φ) ⊤ I')
    (hp' : twP α (ρ Ψ) (ρ.comp φ) τB hB pr ∈ Z1c (ρ.comp φ) ⊤ I') :
    ((h1cTr ρ φ e he σ I I' hI).trans (h1cConj ρ Γ γ I J hJ))
        (H1c.mk (ρ.comp φ) ⊤ I' ⟨twP α (ρ Ψ) (ρ.comp φ) τB hB pr, hp'⟩) =
      frobH1c ρ Γ J Ψ (tauTr σ τB) (hConj Γ Ψ γ (tauTr σ τB) (hTr e σ hB))
        (compat_conj Γ I (compat_tr φ e he σ I I' hI Ψ α hα τB hB hBc) γ J hJ)
        (((h1cTr ρ φ e he σ I I' hI).trans (h1cConj ρ Γ γ I J hJ)) (H1c.mk (ρ.comp φ) ⊤ I' ⟨pr, hp⟩)) := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    h1cTr_twP ρ φ e he σ I I' hI Ψ α hα τB hB hBc pr hp hp']
  exact h1cConj_frob ρ Γ I _ γ J hJ _

end Gen

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1b_Core =====
section

/-!
# S4-Degeneration, C1G 6/15: **the OPEN core (O1): twisted specialization at `∞`** (v3: weakened)

`C1gInfTw` (a `Prop`, carried openly by the headline `bdAllA1_of_frobSpec`): for **every** sheaf `X` on `P¹` with
`j^*X` lisse there are `h₀ ∈ π₁(A¹_k)` with `Ψ · φ(h₀)` stabilising `𝔓∞ = primeA1` (`Ψ = pi1Congr hU φ`) and a lift
`σ∞ : Spec Ω∞ ⟶ Spec Ω∞` of `σ_{P¹}` at `∞̄` such that for every `x ∈ X_∞̄`
  Θ_X ( sp'_∞ ( tr_{σ∞} x ) ) = ρ_X(h₀) ( sp'_∞ x )         in (j^*X)_η̄,
where `tr_{σ∞} : X_∞̄ → (σ^*X)_∞̄` is the stalk transport along `σ∞` and `Θ_X : (j^*σ^*X)_η̄ ≅ (j^*X)_η̄` is the
generic identification built from `sigTA1 φ` (through its chosen lift `sLift`).

v3 change: `h₀` and `σ∞` may depend on `X` (v2 fixed one `h₀` for all `X` and the lift `sigInf τ`). The v2
statement implies this one (take `σ∞ = sigInf τ`), so this is strictly weaker, and it is exactly what the proof
of `bdAllA1_of_frobSpec` uses (it needs (O1) only for the one sheaf `X₂` of the given extension).

This is the classical compatibility "specialization commutes with Frobenius up to a decomposition-group
element" (SGA 4½ [Rapport] 1.6; Deligne, Weil II 1.1.10), for the open immersion `A¹ ⊂ P¹` at `∞`.
It does **not** mention `W`, `τB`, `hB` or any extension class, and it is **not** equivalent to the
conclusion `BdAllA1` (that is quantified over extensions of `Λ` by `j_! W.G` and over the given `(τB, hB)`).
Proved pieces towards it (v3): C1G 9, 11-15/15; what is still missing: part 3, section "OPEN (O1)".
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

-- the `Gen` variables of `Def_RP_Degeneration_K8E.lean` (`W`, `hG` are not used here)
variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]
  (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k)

-- OPEN: (O1) twisted specialization at ∞ for A¹ ⊂ P¹ (attempt, proved pieces, missing pieces: part 3,
-- section "OPEN (O1)")
/-- **(O1) Twisted specialization at `∞`** (see the module docstring). -/
def C1gInfTw : Prop :=
  ∀ (X : EtSh Λ (P1 k)) (hX : IsLisse Λ ((res (chartA1 k) Λ).obj X)),
    ∃ (h0 : Pi1 k[X] FK)
      (σ : Spec (CommRingCat.of (geomPtAt (P1.infPt k)).Ω) ⟶ Spec (CommRingCat.of (geomPtAt (P1.infPt k)).Ω))
      (hσ : (geomPtAt (P1.infPt k)).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt (P1.infPt k)).pt),
      (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK h0) • EtPi1Geo.primeA1 p Fq k FK =
          EtPi1Geo.primeA1 p Fq k FK ∧
        ∀ x : stalk Λ X (P1.infPt k),
          (EtArithC1.Th k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ (chartA1 k) (sigP1 τ) hU X).hom.hom
              (c1gBsp (chartA1 k) ((pull (sigP1 τ).hom Λ).obj X) (EtArithC1.bInf k)
                (((c1gSq τ (P1.infPt k) σ hσ).stalkTr X).hom x)) =
            EssSurj.fibRep k[X] FK _ hX h0 (c1gBsp (chartA1 k) X (EtArithC1.bInf k) x)

-- real mathematics assumed here: none (the v2 statement is the hypothesis)

end Gen

end RamanujanPetersson.Degeneration

end


end

-- ===== S4.Def_RP_EtArith_C1b_RedA =====
section

/-!
# S4-EtArith-C1b: generic forms of (O1) and of its specialization input

`C1gSpTwG j b hUj` (twisted specialization for `j_* G` at a boundary point `b` of a chart `j : Spec k[X] ⟶ P¹`) and
`C1gInfTwG j b hUj` (the (O1) statement for `j`, `b`), both with the `Etale j` instance as a binder (keeps the
kernel off abstracted instance proofs); `c1g_infTwG_iff`: at `chartA1 k`, `bInf k` it is `C1gInfTw`
(`Def_RP_EtArith_C1b_Core.lean`). `c1gBsp_eqG`: unfolding of `c1gBsp` for a variable chart.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.EtArithA RamanujanPetersson.EtArithB2T RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithP RamanujanPetersson.EtLeray RamanujanPetersson.EtArithB1 RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (τ : k ≃+* k) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ]

/-- generic twisted specialization for `j_* G` (Prop, `Etale` instance as a binder). -/
def C1gSpTwG (j : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion j] [_hE : Etale j] (b : Bd j)
    (hUj : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) : Prop :=
  ∀ (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G),
      ∃ (h0 : Pi1 k[X] FK)
        (σ : Spec (CommRingCat.of (geomPtAt b.1).Ω) ⟶ Spec (CommRingCat.of (geomPtAt b.1).Ω))
        (hσ : (geomPtAt b.1).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt b.1).pt),
        (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK h0) • EtPi1Geo.primeA1 p Fq k FK =
            EtPi1Geo.primeA1 p Fq k FK ∧
          ∀ y : stalk Λ ((push j Λ).obj G) b.1,
            (EtArithB1.eG k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G).hom.hom
                ((SpPr.spHom' j b.1 (bd_closed j b) ((pull (specAut τA).hom Λ).obj G)).hom
                  ((((geomPtAt b.1).stalkF Λ).map
                    ((bcCell Λ (specAut τA).hom (sigP1 τ).hom j j hUj).app G)).hom
                    (((c1gSq τ b.1 σ hσ).stalkTr ((push j Λ).obj G)).hom y))) =
              EssSurj.fibRep k[X] FK G hG h0 ((SpPr.spHom' j b.1 (bd_closed j b) G).hom y)

/-- generic (O1) (Prop, `Etale` instance as a binder). -/
def C1gInfTwG (j : Spec (CommRingCat.of k[X]) ⟶ P1 k) [IsOpenImmersion j] [_hE : Etale j] (b : Bd j)
    (hUj : j ≫ (sigP1 τ).hom = (specAut τA).hom ≫ j) : Prop :=
    ∀ (X : EtSh Λ (P1 k)) (hX : IsLisse Λ ((res j Λ).obj X)),
      ∃ (h0 : Pi1 k[X] FK)
        (σ : Spec (CommRingCat.of (geomPtAt b.1).Ω) ⟶ Spec (CommRingCat.of (geomPtAt b.1).Ω))
        (hσ : (geomPtAt b.1).pt ≫ (sigP1 τ).hom = σ ≫ (geomPtAt b.1).pt),
        (Lefschetz.pi1Congr (EtPi1Geo.hU Fq) φ * EtPi1Geo.phiG p Fq k FK h0) • EtPi1Geo.primeA1 p Fq k FK =
            EtPi1Geo.primeA1 p Fq k FK ∧
          ∀ x : stalk Λ X b.1,
            (EtArithC1.Th k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ j (sigP1 τ) hUj X).hom.hom
                (c1gBsp j ((pull (sigP1 τ).hom Λ).obj X) b (((c1gSq τ b.1 σ hσ).stalkTr X).hom x)) =
              EssSurj.fibRep k[X] FK _ hX h0 (c1gBsp j X b x)

theorem c1g_infTwG_iff (hU : chartA1 k ≫ (sigP1 τ).hom = (specAut τA).hom ≫ chartA1 k) :
    C1gInfTwG p Fq k FK φ τ τA τK hs hτ Λ (chartA1 k) (EtArithC1.bInf k) hU ↔ C1gInfTw p Fq k FK φ τ τA τK hs hτ Λ hU := Iff.rfl

end RamanujanPetersson.Degeneration

end

end


