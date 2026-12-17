-- Prove2me | Definitions.hex_8f.hex_d3.Def_RPLib_FX_EC1b_006
-- name    : RPLib_FX_EC1b_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:21:00.641086+00:00
-- url     : https://prove2.me/theorems/8fd3de8c-185c-5e65-8654-33a4d43b1ce5
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 006
-- statement:
--   File 006 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
--   * `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
--   * `S4.Def_RP_EtArith_C1_TwC`: S4-EtArith-C1, R5a (TwC): the twisted pair under `h1cTr` / `h1cConj` is CurveCoh's `frobH1c` (pure algebra)
--   * `S4.Def_RP_EtArith_C1_AsmA1`: S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)
--   * `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b9.hex_3e.Def_RPLib_FX_Lisse2D_019

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 006

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_ChainG`: S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`
* `S4.Def_RP_EtArith_C1_SigR`: S4-EtArith-C1, R3b-2 (SigR): the relative class of `σ^* S` is the `(adPi⁻¹, ψ)`-twist (boundary as `BdSig`)
* `S4.Def_RP_EtArith_C1_TwC`: S4-EtArith-C1, R5a (TwC): the twisted pair under `h1cTr` / `h1cConj` is CurveCoh's `frobH1c` (pure algebra)
* `S4.Def_RP_EtArith_C1_AsmA1`: S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)
* `S4.Def_RP_Degeneration_C1R`: S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_ChainG =====
section

/-!
# S4-EtArith-C1, R2 (ChainG): generic `Ext`-class chains and the wrapper `clsH`

Generic lemmas (abstract abelian categories, every `HasExt` instance an implicit binder, so a concrete
instantiation carries exactly the instance terms of its concrete statement; kb `kernel_tax_raw_hasext`):
* `pull3_extClass`: `extPullEquiv`, then two `extIsoRight`s, on `[S]` is `[L S]` with modified ends;
* `cls2_gen`: an equivalence acting as `∘ a`, then `extIsoRight`, on `[S]` is `[S ∘ β]`;
* `cls3_gen`: `extIsoRight e`, then `ofBijective P`, on `[S]` is `P [S ∘ e]`;
* `comp_id_eq_iso`.
`clsH hS : H¹(X, X₁)` is the class of a short exact `0 → X₁ → X₂ → Λ_X → 0`; statements written with `clsH`
carry no `HasExt` instance term (the instance change is checked once, here).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C2

universe w u

section Gen

end Gen

/-- **The class of `0 → X₁ → X₂ → Λ_X → 0` in `H¹(X, X₁)`** (`ShortExact.extClass`, typed in `H`). -/
def clsH {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} {X₁ X₂ : EtSh Λ X} {f : X₁ ⟶ X₂} {g : X₂ ⟶ unitSh Λ X}
    {zero : f ≫ g = 0} (hS : (ShortComplex.mk f g zero).ShortExact) : H Λ X₁ 1 :=
  hS.extClass

end RamanujanPetersson.EtArithC1

end

end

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

variable {k : Type} [Field k] [IsAlgClosed k] (τ : k ≃+* k) (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K) (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c)) (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]

/-- Generic: `(a⁻¹ ≫ F) ≫ Θ₂⁻¹ = (a⁻¹ ≫ Θ₁⁻¹ ≫ T ≫ a) ≫ (a⁻¹ ≫ T⁻¹ ≫ F')` from `Θ₁⁻¹ ≫ F' = F ≫ Θ₂⁻¹`. -/
theorem gen_hi {C : Type*} [Category C] {G' Y1 Y1' Y2 Y2' : C} (ainv : G' ⟶ Y1) (ahom : Y1 ⟶ G')
    (ha : ahom ≫ ainv = 𝟙 Y1) (F : Y1 ⟶ Y2) (F' : Y1' ⟶ Y2') (T : Y1' ⟶ Y1) (Tinv : Y1 ⟶ Y1')
    (hT : T ≫ Tinv = 𝟙 Y1') (Θ1i : Y1 ⟶ Y1') (Θ2i : Y2 ⟶ Y2') (hn : Θ1i ≫ F' = F ≫ Θ2i) (FE0 : G' ⟶ Y2)
    (hFE0 : FE0 = ainv ≫ F) (FE1 : G' ⟶ Y2') (F1 : Y1 ⟶ Y2') (hFE1 : FE1 = ainv ≫ F1) (hF1 : F1 = Tinv ≫ F') :
    FE0 ≫ Θ2i = (ainv ≫ Θ1i ≫ T ≫ ahom) ≫ FE1 := by
  subst hFE0 hFE1 hF1
  simp only [Category.assoc]
  rw [reassoc_of% ha, reassoc_of% hT, hn]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_TwC =====
section

/-!
# S4-EtArith-C1, R5a (TwC): the twisted pair under `h1cTr` / `h1cConj` is CurveCoh's `frobH1c` (pure algebra)

* `frobH1c_mk'`: `frobH1c` on a class is the class of `twistc`;
* `ambTr_twP`: transporting `twP α (ρ Ψ) (ρ ∘ φ) τ_B h_B` along `e : ⊤ ≃ Γ`, `σ : S' ≃ S` gives
  `twistc ρ Γ Ψ (σ τ_B σ⁻¹) (e h_B σ⁻¹)` of the transported pair, when `e (α x) = Ψ⁻¹ (e x) Ψ`;
* `compat_tr`: the source compatibility `h_B⁻¹ α(I'_t) h_B ⊆ I'_{τ_B t}` gives `BdryCompat` on the target;
* **`h1cTr_twP`**: `h1cTr [twP p] = frobH1c Ψ (h1cTr [p])`;
* `ambConj_twistc`, `compat_conj`, **`h1cConj_frob`**: `h1cConj ∘ frobH1c (τ, h) = frobH1c (τ, h') ∘ h1cConj`
  with `h'_s = (Ψ⁻¹ γ_s Ψ) h_s γ_{τ s}⁻¹`;
* `h1cCast`: `H¹_c(ρ₁) ≃ H¹_c(ρ₂)` for `ρ₁ = ρ₂`, with `h1cCast_mk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.CurveCoh RamanujanPetersson.EtPi1Geo

section Frob

end Frob

section Tr

end Tr

section Cast

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

/-- `H¹_c(ρ₁) ≃ H¹_c(ρ₂)` for `ρ₁ = ρ₂`. -/
def h1cCast {ρ₁ ρ₂ : Representation k G M} (h : ρ₁ = ρ₂) : H1c ρ₁ Γ I ≃ₗ[k] H1c ρ₂ Γ I := by
  subst h
  exact LinearEquiv.refl k _

theorem h1cCast_mk {ρ₁ ρ₂ : Representation k G M} (h : ρ₁ = ρ₂) (p : (Γ → M) × (S → M))
    (hp : p ∈ Z1c ρ₁ Γ I) (hp' : p ∈ Z1c ρ₂ Γ I) :
    h1cCast Γ I h (H1c.mk ρ₁ Γ I ⟨p, hp⟩) = H1c.mk ρ₂ Γ I ⟨p, hp'⟩ := by
  subst h
  rfl

end Cast

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_AsmA1 =====
section

/-!
# S4-EtArith-C1a, R6 (AsmA1): Frobenius compatibility of the curve bridge on `A¹` (boundary as `BdSigE`)

**`frob_cls_A1`**: for every extension class `x = [0 → X₁ → X₂ → Λ → 0]` whose boundary lifts satisfy `BdSigE`
(`hBd`, for the transported sequence `hS1A1`) for boundary data `(τ_B, h_B)` compatible with the inertia (`hBc`),
`eA1f (arA1 x) = frobH1c (rhoR ..) Ψ (tauA1, hA1) (eA1f x)` with `Ψ = pi1Congr φ` (CurveCoh's Frobenius);
`eA1f = eA1` and `arA1 = arithHc .. W 1` definitionally (AsmW).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtArithA Polynomial

section Gen

variable {Λ Y P M S : Type} [CommRing Λ] [AddCommGroup Y] [Module Λ Y] [Group P] [TopologicalSpace P]
  [AddCommGroup M] [Module Λ M]

/-- Generic assembly on `H¹_c` classes: `r₁ = [T p₀]`, `r₀ = [p₀]` and `E₂ [T' p] = F (E₂ [p])` with `T = T'`. -/
theorem asm_gen2 (I : S → Subgroup P) {ρ₀ ρ₁ : Representation Λ P M} (hρ : ρ₀ = ρ₁)
    (E₂ : CurveCoh.H1c ρ₁ ⊤ I ≃ₗ[Λ] Y) (F : Y →ₗ[Λ] Y)
    (T T' : ((⊤ : Subgroup P) → M) × (S → M) → ((⊤ : Subgroup P) → M) × (S → M)) (hT : T = T')
    (hE₂ : ∀ (q : ((⊤ : Subgroup P) → M) × (S → M)) (hq : q ∈ CurveCoh.Z1c ρ₁ ⊤ I)
      (hq' : T' q ∈ CurveCoh.Z1c ρ₁ ⊤ I),
      E₂ (CurveCoh.H1c.mk ρ₁ ⊤ I ⟨T' q, hq'⟩) = F (E₂ (CurveCoh.H1c.mk ρ₁ ⊤ I ⟨q, hq⟩)))
    (r₀ r₁ : CurveCoh.H1c ρ₀ ⊤ I) (p₀ : ((⊤ : Subgroup P) → M) × (S → M)) (h₀ : p₀ ∈ CurveCoh.Z1c ρ₀ ⊤ I)
    (h₁ : T p₀ ∈ CurveCoh.Z1c ρ₀ ⊤ I)
    (hr₁ : r₁ = CurveCoh.H1c.mk ρ₀ ⊤ I ⟨T p₀, h₁⟩) (hr₀ : r₀ = CurveCoh.H1c.mk ρ₀ ⊤ I ⟨p₀, h₀⟩) :
    E₂ (h1cCast ⊤ I hρ r₁) = F (E₂ (h1cCast ⊤ I hρ r₀)) := by
  subst hρ hT hr₀ hr₁
  rw [h1cCast_mk ⊤ I rfl p₀ h₀ h₀, h1cCast_mk ⊤ I rfl _ h₁ h₁]
  exact hE₂ p₀ h₀ h₁

end Gen

section A1

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_Degeneration_C1R =====
section

/-!
# S4-Degeneration, K8a G4a: the Frobenius-compatible curve bridge on `A¹` for every class

* **`frobA1`**: the pi1-model Frobenius `frobH1c (rhoR ..) .. (compatA1 .. hBc)` of S4-EtArith-C1's `frob_cls_A1`;
* **`frobBr_of_bd`**: if the boundary lifts of EVERY extension `0 → j_!G → X₂ → Λ → 0` satisfy `BdSigE`
  (the boundary sigma-transport, still a hypothesis: C1b), then `eA1f (arA1 y) = frobA1 (eA1f y)` for every
  `y ∈ H¹_c(A¹, G)` (every class is an extension class: `exists_ses_extClass`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA RamanujanPetersson.EtArithC1 RamanujanPetersson.EtCompact.RelAlg RamanujanPetersson.EtCompact.RelDat Polynomial

section Gen

universe u

/-- Every class in `H¹(X, X₁)` is `clsH` of an extension `0 → X₁ → X₂ → Λ → 0`. -/
theorem forall_clsH {Λ : Type u} [CommRing Λ] {X : Scheme.{u}} {X₁ : EtSh Λ X} (P : H Λ X₁ 1 → Prop)
    (h : ∀ {X₂ : EtSh Λ X} (f : X₁ ⟶ X₂) (g : X₂ ⟶ unitSh Λ X) (zero : f ≫ g = 0)
      (hS : (ShortComplex.mk f g zero).ShortExact), P (clsH hS)) (y : H Λ X₁ 1) : P y := by
  obtain ⟨E, a, b, w, hS, rfl⟩ := EtPBC.T3d.exists_ses_extClass y
  exact h a b w hS

end Gen

section A1

end A1

end RamanujanPetersson.Degeneration

end

end


