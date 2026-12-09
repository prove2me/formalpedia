-- Prove2me | Definitions.hex_45.hex_48.Def_RPLib_FX_EtArithC2_013
-- name    : RPLib_FX_EtArithC2_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:18:13.829629+00:00
-- url     : https://prove2.me/theorems/4548d4f3-a03c-57e6-8031-aae634cfdc71
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 013
-- statement:
--   File 013 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C1_SigU`: S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C1_ArU`: S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_TrU`: S4-EtArith-C2 T5-U: the trace formula for `ρ_G` on `U = A¹ ∖ Z(g)` (pi1-model form)
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_08.hex_03.Def_RPLib_FX_EtArithC2_009
import Definitions.hex_27.hex_21.Def_RPLib_FX_EtArithC2_011
import Definitions.hex_03.hex_91.Def_RPLib_FX_EtArithC2_012

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 013

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_C1_SigU`: S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C1_ArU`: S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_TrU`: S4-EtArith-C2 T5-U: the trace formula for `ρ_G` on `U = A¹ ∖ Z(g)` (pi1-model form)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C1_SigU =====
section

/-!
# S4-EtArith-C1, U1 (SigU): PI1-SIGMA (i) on the punctured line `U = A¹ ∖ Z(g)`

`k = 𝔽_q`, `g ≠ 0`, `K ⊇ k` algebraically closed, `U = Spec K[T]_G` (`G = g.map _`), `Fg k g` the function
field of `k[T]_g` (EtPi1Punct). For `φ ∈ π₁(R_fin, Fg k g)` (transported to `π₁(k[T]_g)` by `pi1Congr hUg⁻¹`):
* `sigTU φ`: `σ̃ = ι⁻¹ ∘ φ ∘ ι` on `maxUnram K[T]_G FK` (B1's generic `sigT`);
* `adSigU φ`: `Ad(σ̃)` on `π₁(K[T]_G)`, `adSigU_apply`;
* **`cmpG_adSigU`**: `cmpG (σ̃ g σ̃⁻¹) = φ · cmpG g · φ⁻¹` in `π₁(R_fin, Fg k g)`;
* `adPi_sigTU`: FibSig's `Ad(s)` for `s = sigTU φ` is `adSigU φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArithC1

open Places Lefschetz CurveCoh EtPi1Geo EtPi1Punct EtArithB1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]

/-- **PI1-SIGMA (i) for `U`**: `cmpG (σ̃ g σ̃⁻¹) = φ · cmpG g · φ⁻¹`. -/
theorem cmpG_adSigU (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (x : Pi1 (AK K g) FK) :
    (cmpG p hg K FK (adSigU p hg K FK φ x) : Pi1 (Rfin k (Fg k g)) (Fg k g)) =
      φ * (cmpG p hg K FK x : Pi1 (Rfin k (Fg k g)) (Fg k g)) * φ⁻¹ := by
  letI := algAF hg; letI := algLA K g; letI := algLF K g FK; letI := algFF K FK hg
  haveI := isDomain_away hg; haveI := isFractionRing_AF hg; haveI := charP_Fg (g := g) p
  haveI := tower_LFF K FK hg; haveI := tower_LAF K FK (g := g); haveI := isAlgebraic_G K FK p hg
  haveI := isIntegral_LA K p (g := g)
  have h := cmp_adSig' p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg)
    (hq_A1 k p) (hcl_G K FK p (g := g)) ((pi1Congr (hUg hg)).symm φ) x
  show pi1Congr (hUg hg) (cmp p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg)
      (hq_A1 k p) (hcl_G K FK p (g := g)) (adSigU p hg K FK φ x) : Pi1 (Localization.Away g) (Fg k g)) =
    φ * pi1Congr (hUg hg) (cmp p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k) (hgen_G K FK p hg)
      (hq_A1 k p) (hcl_G K FK p (g := g)) x : Pi1 (Localization.Away g) (Fg k g)) * φ⁻¹
  rw [show adSigU p hg K FK φ x = adSig p (Localization.Away g) (Fg k g) FK (AK K g) (Fintype.card k)
    (hgen_G K FK p hg) (hq_A1 k p) (hcl_G K FK p (g := g)) ((pi1Congr (hUg hg)).symm φ) x from rfl, h,
    map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]

/-- For `s = sigTU φ`, FibSig's `Ad(s)` is `adSigU φ`. -/
theorem adPi_sigTU [IsDomain (AK K g)] (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (τK : FK ≃+* FK)
    (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
      algebraMap FK (maxUnram (AK K g) FK) (τK c)) (x : Pi1 (AK K g) FK) :
    adPi (AK K g) FK (sigTU p hg K FK φ) τK hs x = adSigU p hg K FK φ x :=
  AlgEquiv.ext fun y => (adSigU_apply p hg K FK φ x y).symm

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C1_ArU =====
section

/-!
# S4-EtArith-C1, U2 (ArU): the arithmetic representation of a lisse Weil sheaf on `U = A¹ ∖ Z(g)`

For a lisse Weil sheaf `(G, φ_G)` on `U = Spec K[T]_G` (finite `Λ`), with the Weil structure taken along
`σ̃ = sigTU φ` for a Frobenius lift `φ ∈ π₁(R_fin, Fg k g)` (B1's generic `ExtG` at `cmpG`):
* **`rhoArU`** `: π₁(R_fin, Fg k g) →* GL(G_η̄)`, `rhoArU_cmp` (`ρ ∘ cmpG = ρ_geo`), `rhoArU_phi` (`ρ(φ) = Φ_η`),
  `isOpen_ker_rhoArU`;
* **`rhoRU`** (as a `Representation`), `rhoRU_phiU`, **`rhoRU_comp`** (`rhoRU ∘ phiU = fibRep`),
  **`rhoRU_Psi`** (`rhoRU φ = Φ_η`);
* **`hα_U`**: `eTopU (Ad(σ̃)⁻¹ x) = φ⁻¹ (eTopU x) φ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtPi1Geo RamanujanPetersson.EtPi1Punct RamanujanPetersson.Lefschetz Polynomial Places

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

theorem PhiU_conjU (x : Pi1 (AK K g) FK) :
    PhiU (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ Λ G φG * rhoU (AK K g) FK Λ G hG x =
      rhoU (AK K g) FK Λ G hG ((adSigU p hg K FK φ).toMulEquiv x) *
        PhiU (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ Λ G φG := by
  rw [PhiU_conj, adPi_sigTU]
  rfl

/-- **The arithmetic monodromy representation on `U`** `π₁(R_fin, Fg k g) →* GL(G_η̄)` (finite `Λ`). -/
def rhoArU : Pi1 (Rfin k (Fg k g)) (Fg k g) →* (Module.End Λ (stalk Λ G (genPt (AK K g))))ˣ :=
  haveI := finite_units_stalk (AK K g) Λ G hG
  ExtG.extRep (cmpG p hg K FK) φ (adSigU p hg K FK φ).toMulEquiv (cmpG_adSigU p hg K FK φ)
    (rhoU (AK K g) FK Λ G hG) (PhiU (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ Λ G φG)
    (PhiU_conjU p hg K FK φ τA τK hs hτ Λ G φG hG) (isOpen_ker_rhoU (AK K g) FK Λ G hG)
    (ExtF.OM (Rfin k (Fg k g)) (Fg k g) k) (fun _ hM => ExtF.isOpen_OM _ _ k hM)
    (fun _ hM => ExtF.geo_le_OM _ _ k hM) (degU p φ hφ) (ExtF.dense_geo_frob _ _ k hφ)

theorem isOpen_ker_rhoArU :
    IsOpen ((rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).ker : Set (Pi1 (Rfin k (Fg k g)) (Fg k g))) :=
  haveI := finite_units_stalk (AK K g) Λ G hG
  ExtG.isOpen_ker_extRep _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `ρ ∘ cmpG = ρ_geo`. -/
theorem rhoArU_cmp (x : Pi1 (AK K g) FK) :
    rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG (cmpG p hg K FK x) = rhoU (AK K g) FK Λ G hG x :=
  haveI := finite_units_stalk (AK K g) Λ G hG
  ExtG.extRep_cmp _ _ _ _ _ _ _ _ _ _ _ _ _ x

/-- `ρ(φ) = Φ_η`. -/
theorem rhoArU_phi :
    rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG φ = PhiU (AK K g) FK τA (sigTU p hg K FK φ) τK hs hτ Λ G φG :=
  haveI := finite_units_stalk (AK K g) Λ G hG
  ExtG.extRep_phi _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **B1-style arithmetic representation on `U`** as a `Representation` of `π₁(R_fin, Fg k g)`. -/
def rhoRU : Representation Λ (Pi1 (Rfin k (Fg k g)) (Fg k g)) (stalk Λ G (genPt (AK K g))) :=
  (Units.coeHom (Module.End Λ (stalk Λ G (genPt (AK K g))))).comp (rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG)

theorem rhoRU_apply (x : Pi1 (Rfin k (Fg k g)) (Fg k g)) :
    rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG x =
      (rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG x : Module.End Λ (stalk Λ G (genPt (AK K g)))) := rfl

end RamanujanPetersson.EtArithC1

end


end

-- ===== S4.Def_RP_EtArith_C2_TrU =====
section

/-!
# S4-EtArith-C2 T5-U: the trace formula for `ρ_G` on `U = A¹ ∖ Z(g)` (pi1-model form)

For a lisse Weil sheaf `G` on `U = Spec K[T]_g` with C1's arithmetic representation `ρ_G = rhoRU` on
`π₁(R_fin, Fg k g)` (boundary `P¹ ∖ U`: the places of `Fg k g` over `x₀ = ∞`) over a finite local coefficient ring
`Λ` with principal maximal ideal, free over `ℤ/l^N`, and `G_η̄` free over `Λ`: for every `m > 0`,
* **`trace_formula_U`**: `coneTr ρ_G φ⁻¹ m = Σ_{a ∈ U(F_{q^m})} Tr(Frob_a | G_ā)` (alternating trace of the
  geometric Frobenius on the cone complex `K⁰ = G_η̄, K¹, K²`; no freeness of `H^i_c` needed);
* **`trace_formula_U_h1c`**: if the pi1-model `H²_c` vanishes, `H¹_c` is free and the point sum is
  `- h1cTr ρ_G φ⁻¹ m = - Tr(frob^m | H¹_c)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open CurveCoh CP4a PerfectCx EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithP
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct RamanujanPetersson.EtArithC1

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Fintype k] [CharP k p] [DecidableEq (RatFunc k)]
  {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (FK : Type) [Field FK] [Algebra (AK K g) FK] [IsFractionRing (AK K g) FK]
  [IsDomain (AK K g)] [IsIntegrallyClosed (AK K g)] [IsNoetherianRing (AK K g)]
  (φ : Pi1 (Rfin k (Fg k g)) (Fg k g)) (hφ : CurveCoh.IsFrobLift (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) φ)
  (τA : AK K g ≃+* AK K g) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTU p hg K FK φ (algebraMap FK (maxUnram (AK K g) FK) c) =
    algebraMap FK (maxUnram (AK K g) FK) (τK c))
  (hτ : ∀ a : AK K g, τK (algebraMap (AK K g) FK a) = algebraMap (AK K g) FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of (AK K g))))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G) (τk : K ≃+* K)

/-- `ρ_G` on `π₁(R_fin, Fg k g)` has open kernel. -/
theorem isOpen_ker_rhoRU :
    IsOpen ((rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).ker : Set (Pi1 (Rfin k (Fg k g)) (Fg k g))) := by
  have h : ((rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).ker : Set (Pi1 (Rfin k (Fg k g)) (Fg k g))) =
      ((rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG).ker : Set (Pi1 (Rfin k (Fg k g)) (Fg k g))) := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, rhoRU_apply]
    exact Units.val_eq_one
  rw [h]
  exact isOpen_ker_rhoArU p hg K FK φ hφ τA τK hs hτ Λ G φG hG

end RamanujanPetersson.EtArithC2

end

end


