-- Prove2me | Definitions.hex_b7.hex_54.Def_RPLib_FX_EC1b_007
-- name    : RPLib_FX_EC1b_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:24:11.431327+00:00
-- url     : https://prove2.me/theorems/b75462fc-80b6-53cf-bff4-2cfc87d76c3b
-- title:
--   Frobenius-compatible H^1_c curve bridge on A^1, library file 007
-- statement:
--   File 007 of the library for the Frobenius-compatible $H^1_c$ curve bridge on $\mathbb A^1$: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtArith_C1_RelTw`: S4-EtArith-C1, R3a (RelTw): relative cochains under a semilinear map of extensions
--   * `S4.Def_RP_EtArith_C1_TwP`: S4-EtArith-C1, R3b-2a (TwP): the twisted relative pair and its class (pure algebra)
--   * `S4.Def_RP_EtArith_C1_TwC`: S4-EtArith-C1, R5a (TwC): the twisted pair under `h1cTr` / `h1cConj` is CurveCoh's `frobH1c` (pure algebra)
--   * `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
--   * `S4.Def_RP_EtArith_C1b_WGrp`: S4-Degeneration, C1b-wild (C1W) 1/11: pure group and representation algebra
--
--   **Formalization note.** One file of a library formalizing the Frobenius compatibility of the $H^1_c$ curve bridge on $\mathbb A^1$ over $\overline{\mathbb F}_q$ (`frobBr_A1_uncond`): for a lisse Weil sheaf $\mathcal G$ on $\mathbb A^1$, the identification of $H^1_c(\mathbb A^1, \mathcal G)$ with the compactly supported $H^1$ of the $\pi_1$-representation (boundary inertia at $\infty$) carries the arithmetic Frobenius to the $\pi_1$-model Frobenius, once the boundary datum at $\infty$ is transported by the twisted specialization at infinity (`c1g_infTw`, Weil II 1.1.10 / SGA 4 1/2 Rapport 1.6). It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtArith*`, `RPLib_FX_MoA_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980), 1.1.10; P. Deligne, Cohomologie etale (SGA 4 1/2), Rapport, 1.6 (Frobenius and the trace formula on a curve); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_d4.hex_7f.Def_RPLib_FX_EtArithC2_006
import Definitions.hex_16.hex_e6.Def_RPLib_FX_Lisse2D_087

/-!
# Frobenius-compatible H^1_c curve bridge on A^1, library file 007

Declarations of the formalization of the boundary sigma-transport on A^1 (Weil II 1.1.10, SGA 4 1/2 Rapport
1.6, in the pi1 model): the twisted specialization at infinity holds, so the curve bridge
H^1_c(A^1, G) = H^1_c of the pi1 representation intertwines the arithmetic Frobenius with the pi1-model Frobenius,
re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_EtArith*_*, RPLib_FX_MoA_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtArith_C1_RelTw`: S4-EtArith-C1, R3a (RelTw): relative cochains under a semilinear map of extensions
* `S4.Def_RP_EtArith_C1_TwP`: S4-EtArith-C1, R3b-2a (TwP): the twisted relative pair and its class (pure algebra)
* `S4.Def_RP_EtArith_C1_TwC`: S4-EtArith-C1, R5a (TwC): the twisted pair under `h1cTr` / `h1cConj` is CurveCoh's `frobH1c` (pure algebra)
* `S4.Def_RP_EtArith_C1_FrA1`: S4-EtArith-C1, R5b (FrA1): the twisted pair through `h1cA1` is `frobH1c` on the curve `H¹_c` of `A¹`
* `S4.Def_RP_EtArith_C1b_WGrp`: S4-Degeneration, C1b-wild (C1W) 1/11: pure group and representation algebra
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

end Gen

section A1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (hG : IsLisse Λ G)

include p hφ in
theorem degA1 (M : ℕ) (n : ℤ) (hM : 0 < M) (h : φ ^ n ∈ ExtF.OM Fq[X] (RatFunc Fq) Fq M) :
    (M : ℤ) ∣ n := by
  obtain ⟨e, -, he⟩ := FiniteField.card Fq p
  have : CharP (RatFunc Fq) p := charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p
  exact ExtF.deg_dvd Fq[X] (RatFunc Fq) Fq p e.pos he hφ M n hM h

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C1_RelTw =====
section

/-!
# S4-EtArith-C1, R3a (RelTw): relative cochains under a semilinear map of extensions

Two extensions `0 → Mᵢ → Eᵢ → Λ → 0` of representations of `P`, a linear `Ψ : E₀ → E₁` over
`ψ : M₀ → M₁` with `Ψ (ρE₀ (α g) v) = ρE₁ g (Ψ v)`:
* `extCocycle_twist`: `c_{Ψ w}(g) = ψ (c_w (α g))`;
* `relB_twist`: `b_{Ψ w, Ψ ∘ w''} = ψ ∘ b_{w, w''}`;
* `relB_move`: boundary lifts moved by `h_s` and `τ`: `b_{w, ρE(h_s) w'_{τ s}} = ρ(h_s) b_{w,w'}(τ s) - c_w(h_s)`;
* **`relPair_twist`**: the relative cochain of `(Ψ w, Ψ (ρE₀ (h_s) w'_{τ s}))` is the twist
  `(g ↦ ψ (c_w (α g)), s ↦ ψ (ρ₀ (h_s) b_{w,w'}(τ s) - c_w (h_s)))`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M₀ : Type} [AddCommGroup M₀] [Module Λ M₀] {ρ₀ : Representation Λ P M₀}
  {E₀ : Type} [AddCommGroup E₀] [Module Λ E₀] {ρE₀ : Representation Λ P E₀} {i₀ : M₀ →ₗ[Λ] E₀}
  {p₀ : E₀ →ₗ[Λ] Λ}
  {M₁ : Type} [AddCommGroup M₁] [Module Λ M₁] {ρ₁ : Representation Λ P M₁}
  {E₁ : Type} [AddCommGroup E₁] [Module Λ E₁] {ρE₁ : Representation Λ P E₁} {i₁ : M₁ →ₗ[Λ] E₁}
  {p₁ : E₁ →ₗ[Λ] Λ} {S : Type}
  (h₀ : IsRepExt ρ₀ ρE₀ i₀ p₀) (h₁ : IsRepExt ρ₁ ρE₁ i₁ p₁)
  (α : P → P) (Ψ : E₀ →ₗ[Λ] E₁) (ψ : M₀ →ₗ[Λ] M₁) (hi : ∀ m, Ψ (i₀ m) = i₁ (ψ m))
  (hρ : ∀ g v, Ψ (ρE₀ (α g) v) = ρE₁ g (Ψ v))

include hi hρ in
omit [TopologicalSpace P] in
/-- `c_{Ψ w}(g) = ψ (c_w (α g))`. -/
theorem extCocycle_twist (w : E₀) (g : P) :
    extCocycle h₁ (Ψ w) g = ψ (extCocycle h₀ w (α g)) := by
  apply h₁.inj
  rw [i_extCocycle, ← hi, i_extCocycle, map_sub, hρ]

include hi in
omit [TopologicalSpace P] in
/-- `b_{Ψ w, Ψ ∘ w''} = ψ ∘ b_{w, w''}`. -/
theorem relB_twist (w : E₀) (w'' : S → E₀) (hp₀ : ∀ s, p₀ (w'' s) = p₀ w)
    (hp₁ : ∀ s, p₁ (Ψ (w'' s)) = p₁ (Ψ w)) (s : S) :
    relB h₁ (Ψ w) (fun s => Ψ (w'' s)) hp₁ s = ψ (relB h₀ w w'' hp₀ s) := by
  apply h₁.inj
  rw [i_relB, ← hi, i_relB, map_sub]

omit [TopologicalSpace P] in
/-- Boundary lifts moved by `h_s` and `τ`. -/
theorem relB_move (w : E₀) (w' : S → E₀) (τ : S → S) (hs : S → P) (hp₀ : ∀ s, p₀ (w' s) = p₀ w)
    (hp₀' : ∀ s, p₀ (ρE₀ (hs s) (w' (τ s))) = p₀ w) (s : S) :
    relB h₀ w (fun s => ρE₀ (hs s) (w' (τ s))) hp₀' s =
      ρ₀ (hs s) (relB h₀ w w' hp₀ (τ s)) - extCocycle h₀ w (hs s) := by
  apply h₀.inj
  have e1 : i₀ (ρ₀ (hs s) (relB h₀ w w' hp₀ (τ s))) = ρE₀ (hs s) (i₀ (relB h₀ w w' hp₀ (τ s))) := by
    rw [← LinearMap.comp_apply i₀ (ρ₀ (hs s)), h₀.equiv_i (hs s), LinearMap.comp_apply]
  rw [i_relB, map_sub, e1, i_relB, i_extCocycle, map_sub]
  abel

include hi hρ in
omit [TopologicalSpace P] in
/-- **The relative cochain of `(Ψ w, Ψ (ρE₀ (h_s) w'_{τ s}))` is the twist of that of `(w, w')`.** -/
theorem relPair_twist (w : E₀) (w' : S → E₀) (τ : S → S) (hs : S → P) (hp₀ : ∀ s, p₀ (w' s) = p₀ w)
    (hp₀' : ∀ s, p₀ (ρE₀ (hs s) (w' (τ s))) = p₀ w)
    (hp₁ : ∀ s, p₁ (Ψ (ρE₀ (hs s) (w' (τ s)))) = p₁ (Ψ w)) :
    relPair h₁ (Ψ w) (fun s => Ψ (ρE₀ (hs s) (w' (τ s)))) hp₁ =
      (fun g => ψ (extCocycle h₀ w (α g.1)),
        fun s => ψ (ρ₀ (hs s) (relB h₀ w w' hp₀ (τ s)) - extCocycle h₀ w (hs s))) := by
  refine Prod.ext (funext fun g => extCocycle_twist h₀ h₁ α Ψ ψ hi hρ w g.1) (funext fun s => ?_)
  show relB h₁ (Ψ w) (fun s => Ψ (ρE₀ (hs s) (w' (τ s)))) hp₁ s = _
  rw [relB_twist h₀ h₁ Ψ ψ hi w _ hp₀' hp₁ s, relB_move h₀ w w' τ hs hp₀ hp₀' s]

end RamanujanPetersson.EtArithC1

end

end

-- ===== S4.Def_RP_EtArith_C1_TwP =====
section

/-!
# S4-EtArith-C1, R3b-2a (TwP): the twisted relative pair and its class (pure algebra)

For `Ψ : E₀ → E₁` over `ψ : M₀ → M₁` with `Ψ (ρE₀ (α g) v) = ρE₁ g (Ψ v)` (RelTw's setting):
* `twP α ψ ρ₀ τ hs`: the pair map `(c, b) ↦ (g ↦ ψ (c (α g)), s ↦ ψ (ρ₀ (h_s) b_{τ s} - c (h_s)))`;
* `relPair_twP`: RelTw's `relPair_twist` in the form `relPair h₁ (Ψ w) (Ψ ∘ ρE₀(h) ∘ w' ∘ τ) = twP (relPair h₀ w w')`;
* `p_twist_eq`: `p₁ (Ψ w) = p₁ w₁` once some boundary lift `w'₁ s₀ = Ψ (ρE₀ (h_{s₀}) w'_{τ s₀})` lifts `p₁ w₁`;
* **`relClass_twP`**: the class of `(w₁, w'₁)` with `w'₁ = Ψ ∘ ρE₀(h) ∘ w' ∘ τ` is the class of the twisted pair.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.RelAlg

variable {Λ : Type} [CommRing Λ] {P : Type} [Group P] [TopologicalSpace P]
  {M₀ : Type} [AddCommGroup M₀] [Module Λ M₀] {ρ₀ : Representation Λ P M₀}
  {E₀ : Type} [AddCommGroup E₀] [Module Λ E₀] {ρE₀ : Representation Λ P E₀} {i₀ : M₀ →ₗ[Λ] E₀}
  {p₀ : E₀ →ₗ[Λ] Λ}
  {M₁ : Type} [AddCommGroup M₁] [Module Λ M₁] {ρ₁ : Representation Λ P M₁}
  {E₁ : Type} [AddCommGroup E₁] [Module Λ E₁] {ρE₁ : Representation Λ P E₁} {i₁ : M₁ →ₗ[Λ] E₁}
  {p₁ : E₁ →ₗ[Λ] Λ} {S : Type}

omit [TopologicalSpace P] in
/-- The twisted pair `(c, b) ↦ (g ↦ ψ (c (α g)), s ↦ ψ (ρ₀ (h_s) b_{τ s} - c (h_s)))`. -/
def twP (α : P → P) (ψ : M₀ →ₗ[Λ] M₁) (ρ₀ : Representation Λ P M₀) (τ : S → S) (hs : S → P)
    (p : ((⊤ : Subgroup P) → M₀) × (S → M₀)) : ((⊤ : Subgroup P) → M₁) × (S → M₁) :=
  (fun g => ψ (p.1 ⟨α g.1, trivial⟩), fun s => ψ (ρ₀ (hs s) (p.2 (τ s)) - p.1 ⟨hs s, trivial⟩))

variable (h₀ : IsRepExt ρ₀ ρE₀ i₀ p₀) (h₁ : IsRepExt ρ₁ ρE₁ i₁ p₁)
  (α : P → P) (Ψ : E₀ →ₗ[Λ] E₁) (ψ : M₀ →ₗ[Λ] M₁) (hi : ∀ m, Ψ (i₀ m) = i₁ (ψ m))
  (hρ : ∀ g v, Ψ (ρE₀ (α g) v) = ρE₁ g (Ψ v))

include hi hρ in
omit [TopologicalSpace P] in
/-- `relPair_twist` as `twP` of the original pair. -/
theorem relPair_twP (w : E₀) (w' : S → E₀) (τ : S → S) (hs : S → P) (hp₀ : ∀ s, p₀ (w' s) = p₀ w)
    (hp₀' : ∀ s, p₀ (ρE₀ (hs s) (w' (τ s))) = p₀ w)
    (hp₁ : ∀ s, p₁ (Ψ (ρE₀ (hs s) (w' (τ s)))) = p₁ (Ψ w)) :
    relPair h₁ (Ψ w) (fun s => Ψ (ρE₀ (hs s) (w' (τ s)))) hp₁ = twP α ψ ρ₀ τ hs (relPair h₀ w w' hp₀) :=
  relPair_twist h₀ h₁ α Ψ ψ hi hρ w w' τ hs hp₀ hp₀' hp₁

include h₀ h₁ hi hρ in
omit [TopologicalSpace P] in
/-- `p₁ (Ψ w) = p₁ w₁` when one boundary lift `w'₁ s₀ = Ψ (ρE₀ (h_{s₀}) w'_{τ s₀})` lifts `p₁ w₁`. -/
theorem p_twist_eq (w : E₀) (w' : S → E₀) (τ : S → S) (hs : S → P) (hp₀ : ∀ s, p₀ (w' s) = p₀ w)
    (w₁ : E₁) (w'₁ : S → E₁) (hp₁ : ∀ s, p₁ (w'₁ s) = p₁ w₁)
    (hw' : ∀ s, w'₁ s = Ψ (ρE₀ (hs s) (w' (τ s)))) (s₀ : S) (g₀ : P) (hg₀ : α g₀ = hs s₀) :
    p₁ (Ψ w) = p₁ w₁ := by
  have hk : w' (τ s₀) - w ∈ LinearMap.range i₀ := by
    rw [h₀.exact, LinearMap.mem_ker, map_sub, hp₀, sub_self]
  obtain ⟨m, hm⟩ := hk
  have e1 : ρE₀ (hs s₀) (w' (τ s₀)) = ρE₀ (α g₀) w + i₀ (ρ₀ (hs s₀) m) := by
    rw [← LinearMap.comp_apply i₀ (ρ₀ (hs s₀)), h₀.equiv_i (hs s₀), LinearMap.comp_apply, hm, map_sub, hg₀]
    abel
  have e2 : p₁ (i₁ (ψ (ρ₀ (hs s₀) m))) = 0 := by
    rw [← LinearMap.mem_ker, ← h₁.exact]
    exact LinearMap.mem_range_self _ _
  rw [← hp₁ s₀, hw' s₀, e1, map_add, hρ, hi, map_add, e2, add_zero, ← LinearMap.comp_apply p₁ (ρE₁ g₀),
    h₁.equiv_p g₀]

variable {S' : Type} (I : S' → Subgroup P)

include hi hρ in
/-- **The class of `(w₁, w'₁)` with `w'₁ = Ψ ∘ ρE₀(h) ∘ w' ∘ τ` is the class of the twisted pair.** -/
theorem relClass_twP (w : E₀) (w' : S' → E₀) (τ : S' → S') (hs : S' → P) (hp₀ : ∀ s, p₀ (w' s) = p₀ w)
    (w₁ : E₁) (w'₁ : S' → E₁) (hp₁ : ∀ s, p₁ (w'₁ s) = p₁ w₁) (hfix₁ : ∀ s, ∀ τ ∈ I s, ρE₁ τ (w'₁ s) = w'₁ s)
    (hcl₁ : IsLocallyConstant (extCocycle h₁ w₁)) (hcl : IsLocallyConstant (extCocycle h₁ (Ψ w)))
    (hw' : ∀ s, w'₁ s = Ψ (ρE₀ (hs s) (w' (τ s)))) (s₀ : S') (g₀ : P) (hg₀ : α g₀ = hs s₀) :
    ∃ hmem, relClass I h₁ w₁ w'₁ hp₁ hfix₁ hcl₁ =
      CurveCoh.H1c.mk ρ₁ ⊤ I ⟨twP α ψ ρ₀ τ hs (relPair h₀ w w' hp₀), hmem⟩ := by
  have hpe := p_twist_eq h₀ h₁ α Ψ ψ hi hρ w w' τ hs hp₀ w₁ w'₁ hp₁ hw' s₀ g₀ hg₀
  have hp₂ : ∀ s, p₁ (w'₁ s) = p₁ (Ψ w) := fun s => (hp₁ s).trans hpe.symm
  have e1 := relClass_congr I h₁ w₁ (Ψ w) w'₁ hpe.symm hp₁ hp₂ hfix₁ hcl₁ hcl
  obtain rfl : w'₁ = fun s => Ψ (ρE₀ (hs s) (w' (τ s))) := funext hw'
  have hp₀' : ∀ s, p₀ (ρE₀ (hs s) (w' (τ s))) = p₀ w := fun s => by
    rw [← LinearMap.comp_apply p₀ (ρE₀ (hs s)), h₀.equiv_p, hp₀]
  have e2 := relPair_twP h₀ h₁ α Ψ ψ hi hρ w w' τ hs hp₀ hp₀' hp₂
  exact ⟨e2 ▸ relPair_mem I h₁ (Ψ w) _ hp₂ hfix₁ hcl, e1.trans (congrArg _ (Subtype.ext e2))⟩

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

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) [Γ.Normal]
  {S : Type} (I : S → Subgroup G)

/-- `frobH1c` on a class. -/
theorem frobH1c_mk' (ψ : G) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ τ h) (q : Z1c ρ Γ I) :
    frobH1c ρ Γ I ψ τ h hI (H1c.mk ρ Γ I q) =
      H1c.mk ρ Γ I ⟨twistc ρ Γ ψ τ h q, twistc_mem_Z1c ρ Γ I ψ τ h hI q.2⟩ := rfl

/-- The conjugated boundary elements `h'_s = (Ψ⁻¹ γ_s Ψ) h_s γ_{τ s}⁻¹`. -/
def hConj (ψ : G) (γ : S → Γ) (τ : S → S) (h : S → Γ) (s : S) : Γ :=
  conjΓ Γ ψ (γ s) * h s * (γ (τ s))⁻¹

theorem ambConj_twistc (ψ : G) (γ : S → Γ) (τ : S → S) (h : S → Γ) (c : Γ → M) (b : S → M)
    (hc : c ∈ Z1 ρ Γ) :
    ambConj ρ Γ γ (twistc ρ Γ ψ τ h (c, b)) = twistc ρ Γ ψ τ (hConj Γ ψ γ τ h) (ambConj ρ Γ γ (c, b)) := by
  refine Prod.ext rfl (funext fun s => ?_)
  rw [ambConj_snd, twistc_snd, twistc_snd, twistc_fst, twist_apply, ambConj_snd, ambConj_fst]
  dsimp only
  -- both sides are `ρ ψ (ρ (g0 h) b_{τ s} - c (g0 h))`, `g0 = Ψ⁻¹ γ_s Ψ`
  have eL : ρ (γ s) (ρ ψ (ρ (h s) (b (τ s)) - c (h s))) - ρ ψ (c (conjΓ Γ ψ (γ s))) =
      ρ ψ (ρ ((conjΓ Γ ψ (γ s) * h s : Γ) : G) (b (τ s)) - c (conjΓ Γ ψ (γ s) * h s)) := by
    rw [← rho_conj ρ Γ ψ (γ s), hc.2 (conjΓ Γ ψ (γ s)) (h s)]
    simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub, map_add]
    abel
  have eR : ρ ψ (ρ (hConj Γ ψ γ τ h s : G) (ρ (γ (τ s)) (b (τ s)) - c (γ (τ s))) -
      c (hConj Γ ψ γ τ h s)) =
      ρ ψ (ρ ((conjΓ Γ ψ (γ s) * h s : Γ) : G) (b (τ s)) - c (conjΓ Γ ψ (γ s) * h s)) := by
    congr 1
    have hg : hConj Γ ψ γ τ h s = conjΓ Γ ψ (γ s) * h s * (γ (τ s))⁻¹ := rfl
    rw [hg, hc.2 (conjΓ Γ ψ (γ s) * h s) (γ (τ s))⁻¹, Z1_inv ρ Γ hc (γ (τ s))]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, Module.End.mul_apply, map_sub, map_neg,
      Representation.inv_self_apply]
    abel
  rw [eL, eR]

theorem compat_conj {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (γ : S → Γ)
    (J : S → Subgroup G) (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s) :
    BdryCompat Γ J ψ τ (hConj Γ ψ γ τ h) := by
  intro s g hg
  have h1 := hI s ((γ s)⁻¹ * g * γ s) ((hJ s g).1 hg)
  have hx := (hJ (τ s) ((hConj Γ ψ γ τ h s)⁻¹ * conjΓ Γ ψ g * hConj Γ ψ γ τ h s)).2 (by
    convert h1 using 1
    simp only [hConj, conjΓ, Subgroup.coe_mul, Subgroup.coe_inv]
    group)
  exact hx

theorem h1cConj_frob {ψ : G} {τ : S → S} {h : S → Γ} (hI : BdryCompat Γ I ψ τ h) (γ : S → Γ)
    (J : S → Subgroup G) (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)
    (x : H1c ρ Γ I) :
    h1cConj ρ Γ γ I J hJ (frobH1c ρ Γ I ψ τ h hI x) =
      frobH1c ρ Γ J ψ τ (hConj Γ ψ γ τ h) (compat_conj Γ I hI γ J hJ) (h1cConj ρ Γ γ I J hJ x) := by
  induction x using Submodule.Quotient.induction_on with
  | H q =>
    change h1cConj ρ Γ γ I J hJ (frobH1c ρ Γ I ψ τ h hI (H1c.mk ρ Γ I q)) =
      frobH1c ρ Γ J ψ τ _ _ (h1cConj ρ Γ γ I J hJ (H1c.mk ρ Γ I q))
    rw [frobH1c_mk', h1cConj_mk, h1cConj_mk, frobH1c_mk']
    exact congrArg (H1c.mk ρ Γ J) (Subtype.ext (ambConj_twistc ρ Γ ψ γ τ h q.1.1 q.1.2 q.2.1))

end Frob

section Tr

variable {k : Type} [CommRing k] {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group P] [TopologicalSpace P]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : P →* G)
  {Γ : Subgroup G} [Γ.Normal] (e : (⊤ : Subgroup P) ≃ₜ* Γ) (he : ∀ g, ((e g : Γ) : G) = φ g)
  {S S' : Type} (σ : S' ≃ S) (I : S → Subgroup G) (I' : S' → Subgroup P)
  (hI : ∀ (s' : S') (g : (⊤ : Subgroup P)), (g : P) ∈ I' s' ↔ φ g ∈ I (σ s'))
  (Ψ : G) (α : P → P) (hα : ∀ x : (⊤ : Subgroup P), e ⟨α x, trivial⟩ = conjΓ Γ Ψ (e x))
  (τB : S' → S') (hB : S' → P)

/-- The transported boundary permutation `σ τ_B σ⁻¹`. -/
def tauTr (s : S) : S := σ (τB (σ.symm s))

/-- The transported boundary elements `e (h_B (σ⁻¹ s))`. -/
def hTr (s : S) : Γ := e ⟨hB (σ.symm s), trivial⟩

include he hα in
theorem ambTr_twP (p : ((⊤ : Subgroup P) → M) × (S' → M)) :
    ambTr k M e σ (twP α (ρ Ψ) (ρ.comp φ) τB hB p) =
      twistc ρ Γ Ψ (tauTr σ τB) (hTr e σ hB) (ambTr k M e σ p) := by
  refine Prod.ext (funext fun g => ?_) (funext fun s => ?_)
  · rw [ambTr_fst, twistc_fst, twist_apply, ambTr_fst]
    have h1 := congrArg e.symm (hα (e.symm g))
    rw [e.symm_apply_apply, e.apply_symm_apply] at h1
    exact congrArg (ρ Ψ) (congrArg p.1 h1)
  · rw [ambTr_snd, twistc_snd, ambTr_snd, ambTr_fst]
    have h2 : ((hTr e σ hB s : Γ) : G) = φ (hB (σ.symm s)) := he _
    have h3 : e.symm (hTr e σ hB s) = ⟨hB (σ.symm s), trivial⟩ := e.symm_apply_apply _
    rw [h2, h3, tauTr, Equiv.symm_apply_apply]
    rfl

include he hI hα in
theorem compat_tr (hBc : ∀ (t : S') (y : P), y ∈ I' t → (hB t)⁻¹ * α y * hB t ∈ I' (τB t)) :
    BdryCompat Γ I Ψ (tauTr σ τB) (hTr e σ hB) := by
  intro s g hg
  have hy : ((e.symm g : (⊤ : Subgroup P)) : P) ∈ I' (σ.symm s) := by
    rw [hI (σ.symm s) (e.symm g), ← he, e.apply_symm_apply, Equiv.apply_symm_apply]
    exact hg
  have h1 := (hI (τB (σ.symm s)) ⟨(hB (σ.symm s))⁻¹ * α (e.symm g) * hB (σ.symm s), trivial⟩).1
    (hBc (σ.symm s) _ hy)
  rw [← he] at h1
  have e1 : (⟨(hB (σ.symm s))⁻¹ * α (e.symm g) * hB (σ.symm s), trivial⟩ : (⊤ : Subgroup P)) =
      (⟨hB (σ.symm s), trivial⟩ : (⊤ : Subgroup P))⁻¹ * ⟨α (e.symm g), trivial⟩ *
        ⟨hB (σ.symm s), trivial⟩ := rfl
  rw [e1, map_mul, map_mul, map_inv, hα, e.apply_symm_apply] at h1
  exact h1

include he in
theorem h1cTr_twP (hBc : ∀ (t : S') (y : P), y ∈ I' t → (hB t)⁻¹ * α y * hB t ∈ I' (τB t))
    (p : ((⊤ : Subgroup P) → M) × (S' → M)) (hp : p ∈ Z1c (ρ.comp φ) ⊤ I')
    (hp' : twP α (ρ Ψ) (ρ.comp φ) τB hB p ∈ Z1c (ρ.comp φ) ⊤ I') :
    h1cTr ρ φ e he σ I I' hI (H1c.mk (ρ.comp φ) ⊤ I' ⟨twP α (ρ Ψ) (ρ.comp φ) τB hB p, hp'⟩) =
      frobH1c ρ Γ I Ψ (tauTr σ τB) (hTr e σ hB) (compat_tr φ e he σ I I' hI Ψ α hα τB hB hBc)
        (h1cTr ρ φ e he σ I I' hI (H1c.mk (ρ.comp φ) ⊤ I' ⟨p, hp⟩)) := by
  rw [h1cTr_mk, h1cTr_mk, frobH1c_mk']
  exact congrArg (H1c.mk ρ Γ I) (Subtype.ext (ambTr_twP ρ φ e he σ Ψ α hα τB hB p))

end Tr

section Cast

end Cast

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

/-- The boundary permutation of `bdryInf` induced by `τ_B`. -/
abbrev tauA1 : BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) →
    BdryS (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) (Rinf Fq (RatFunc Fq)) :=
  tauTr (bdA1 p Fq k FK) τB

end A1

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1b_WGrp =====
section

/-!
# S4-Degeneration, C1b-wild (C1W) 1/11: pure group and representation algebra

* `c1w_compat_unconj`: undo C1's conjugation `hConj` (`compat_conj` read backwards);
* `c1w_hBc_of_compat`: undo C1's transport `hTr` (`compat_tr` read backwards), giving the source condition
  `h_B⁻¹ α(I'_t) h_B ⊆ I'_{τ_B t}`;
* `c1w_rep_fix_conj`: `ρ(h⁻¹ a h) v = v ⇒ ρ a (ρ h v) = ρ h v`;
* `c1w_eq_of_repExt_fix`: in an extension `0 → M → E → Λ → 0`, two `I`-fixed vectors with the same image
  in `Λ` agree when `M^I = 0`;
* `c1w_zero_of_bdryInv_bot`: `bdryInv ρ Γ I = ⊥` kills every vector fixed by a conjugate `γ_s⁻¹ I_s γ_s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.Degeneration

open RamanujanPetersson.CurveCoh RamanujanPetersson.EtCompact RamanujanPetersson.EtArithC1

section Frob

-- the `Frob` section of `Def_RP_EtArith_C1_TwC.lean` without `k`, `M`, `ρ`
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G) [Γ.Normal]
  {S : Type} (I : S → Subgroup G)

/-- **Undo the conjugation**: compatibility for `(J, hConj γ h)` gives compatibility for `(I, h)`
when `J_s = γ_s I_s γ_s⁻¹`. -/
theorem c1w_compat_unconj {ψ : G} {τ : S → S} {h : S → Γ} (γ : S → Γ) (J : S → Subgroup G)
    (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)
    (hc : BdryCompat Γ J ψ τ (hConj Γ ψ γ τ h)) : BdryCompat Γ I ψ τ h := by
  -- from Def_RP_CurveCoh_Pair.lean (`BdryCompat`, `conjΓ`), Def_RP_EtArith_C1_TwC.lean (`hConj`)
  intro s g hg
  have hg' : ((γ s * g * (γ s)⁻¹ : Γ) : G) ∈ J s := by
    refine (hJ s _).2 ?_
    have e1 : (γ s)⁻¹ * (γ s * g * (γ s)⁻¹) * γ s = g := by group
    rw [e1]
    exact hg
  -- `bdryCompat_mem` (CurveCoh_Pair) restates `hc` in the `Γ`-product form
  have hX := bdryCompat_mem Γ J hc s _ hg'
  have h1 := (hJ (τ s) _).1 hX
  convert h1 using 1
  simp only [hConj, conjΓ_val, Subgroup.coe_mul, Subgroup.coe_inv]
  group
-- real mathematics assumed here: none (pure group algebra; `bdryCompat_mem` from CurveCoh_Pair)

end Frob

section Tr

-- the `Tr` section of `Def_RP_EtArith_C1_TwC.lean` without `k`, `M`, `ρ`
variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group P] [TopologicalSpace P] (φ : P →* G)
  {Γ : Subgroup G} [Γ.Normal] (e : (⊤ : Subgroup P) ≃ₜ* Γ) (he : ∀ g, ((e g : Γ) : G) = φ g)
  {S S' : Type} (σ : S' ≃ S) (I : S → Subgroup G) (I' : S' → Subgroup P)
  (hI : ∀ (s' : S') (g : (⊤ : Subgroup P)), (g : P) ∈ I' s' ↔ φ g ∈ I (σ s'))
  (Ψ : G) (α : P → P) (hα : ∀ x : (⊤ : Subgroup P), e ⟨α x, trivial⟩ = conjΓ Γ Ψ (e x))
  (τB : S' → S') (hB : S' → P)

include he hI hα in
/-- **Undo the transport** (`compat_tr` backwards): `BdryCompat` for `(tauTr σ τB, hTr e σ hB)` gives the
source condition `h_B⁻¹ α(I'_t) h_B ⊆ I'_{τ_B t}`. -/
theorem c1w_hBc_of_compat (hc : BdryCompat Γ I Ψ (tauTr σ τB) (hTr e σ hB)) :
    ∀ (t : S') (y : P), y ∈ I' t → (hB t)⁻¹ * α y * hB t ∈ I' (τB t) := by
  -- from Def_RP_EtArith_C1_TwC.lean (`tauTr`, `hTr`)
  intro t y hy
  have hg : ((e ⟨y, trivial⟩ : Γ) : G) ∈ I (σ t) := by
    rw [he]
    exact (hI t ⟨y, trivial⟩).1 hy
  -- `bdryCompat_mem` (CurveCoh_Pair) restates `hc` in the `Γ`-product form
  have h1 := bdryCompat_mem Γ I hc (σ t) (e ⟨y, trivial⟩) hg
  have e2 : tauTr σ τB (σ t) = σ (τB t) := by
    show σ (τB (σ.symm (σ t))) = σ (τB t)
    rw [Equiv.symm_apply_apply]
  have e3 : hTr e σ hB (σ t) = e ⟨hB t, trivial⟩ := by
    show e ⟨hB (σ.symm (σ t)), trivial⟩ = e ⟨hB t, trivial⟩
    rw [Equiv.symm_apply_apply]
  rw [e2, e3] at h1
  have hα' : e ⟨α y, trivial⟩ = conjΓ Γ Ψ (e ⟨y, trivial⟩) := hα ⟨y, trivial⟩
  have e1 : (⟨(hB t)⁻¹ * α y * hB t, trivial⟩ : (⊤ : Subgroup P)) =
      (⟨hB t, trivial⟩ : (⊤ : Subgroup P))⁻¹ * ⟨α y, trivial⟩ * ⟨hB t, trivial⟩ := rfl
  have h2 : ((e ⟨(hB t)⁻¹ * α y * hB t, trivial⟩ : Γ) : G) ∈ I (σ (τB t)) := by
    rw [e1, map_mul, map_mul, map_inv, hα']
    exact h1
  rw [he] at h2
  exact (hI (τB t) ⟨(hB t)⁻¹ * α y * hB t, trivial⟩).2 h2
-- real mathematics assumed here: none (pure group algebra; `hc` is the input whose transport-back is the claim)

end Tr

section Rep

-- real mathematics assumed here: none

-- real mathematics assumed here: none (`h0 : M^I = 0` is an input of this generic lemma, not equivalent to the conclusion)

-- real mathematics assumed here: none (`hinv` is the input; the lemma only conjugates by `γ`)

end Rep

end RamanujanPetersson.Degeneration

end


end


