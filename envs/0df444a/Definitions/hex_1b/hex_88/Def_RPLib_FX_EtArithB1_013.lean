-- Prove2me | Definitions.hex_1b.hex_88.Def_RPLib_FX_EtArithB1_013
-- name    : RPLib_FX_EtArithB1_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:02:20.047497+00:00
-- url     : https://prove2.me/theorems/1b88cbaa-d62e-5515-abb9-6b320a132352
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 013
-- statement:
--   File 013 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_7d.hex_01.Def_RPLib_FX_EtArithB1_012

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 013

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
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

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

/-- **The arithmetic monodromy representation** `π₁(A^1_{𝔽_q}) →* GL(G_η̄)` of `(G, φ_G)` (finite `Λ`). -/
def rhoArA1 : Pi1 Fq[X] (RatFunc Fq) →* (Module.End Λ (stalk Λ G (genPt k[X])))ˣ :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep (cmpA1 p Fq k FK) φ (adSigA1 p Fq k FK φ).toMulEquiv (cmpA1_adSigA1 p Fq k FK φ)
    (rhoU k[X] FK Λ G hG) (PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG)
    (phiA1_conj p Fq k FK φ τA τK hs hτ Λ G φG hG) (isOpen_ker_rhoU k[X] FK Λ G hG)
    (ExtF.OM Fq[X] (RatFunc Fq) Fq) (fun _ hM => ExtF.isOpen_OM _ _ Fq hM)
    (fun _ hM => ExtF.geo_le_OM _ _ Fq hM) (degA1 p Fq φ hφ) (ExtF.dense_geo_frob _ _ Fq hφ)

theorem isOpen_ker_rhoArA1 :
    IsOpen ((rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG).ker : Set (Pi1 Fq[X] (RatFunc Fq))) :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.isOpen_ker_extRep _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `ρ ∘ cmp = ρ_geo`. -/
theorem rhoArA1_cmp (g : Pi1 k[X] FK) :
    rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG (cmpA1 p Fq k FK g) = rhoU k[X] FK Λ G hG g :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep_cmp _ _ _ _ _ _ _ _ _ _ _ _ _ g

/-- `ρ(φ) = Φ_η`. -/
theorem rhoArA1_phi :
    rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG φ = PhiU k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ Λ G φG :=
  haveI := finite_units_stalk k[X] Λ G hG
  ExtG.extRep_phi _ _ _ _ _ _ _ _ _ _ _ _ _

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvD =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure

`jA1 : K_U(𝔽_q[X]) → Ω_genS(k[X])` is `ι⁻¹` (EtPi1Geo's `iotaA1`), then `genEmb`, then `sepE`;
`jB : proChart 𝔽_q[X] → B = integralClosure k[X] Ω_genS` its restriction. Equivariance:
* `jB_cmp`: `jB (cmp(g) • b) = galB (conj g) (jB b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jB_phi`: `jB (φ • b) = twB (jB b)` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS (sigTA1 φ)`);
* `jB_alg`: on `𝔽_q[X]` it is `𝔽_q[X] → k[X] → B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem jA1_cmp (g : Gal (genPt k[X])) (y : maxUnram Fq[X] (RatFunc Fq)) :
    jA1 p Fq k FK ((cmpA1 p Fq k FK (genToPi1 k[X] FK g) : Pi1 Fq[X] (RatFunc Fq)) y) =
      conj k[X] g (jA1 p Fq k FK y) := by
  rw [jA1_apply, cmpA1_apply, RingEquiv.symm_apply_apply, genEmb_genToPi1, conj_apply, jA1_apply,
    RingEquiv.symm_apply_apply]

theorem jA1_alg (a : Fq[X]) :
    jA1 p Fq k FK (algebraMap Fq[X] (maxUnram Fq[X] (RatFunc Fq)) a) =
      algebraMap k[X] (genS k[X]).Ω (map (algebraMap Fq k) a) := by
  rw [jA1_apply, iotaA1_symm_alg, ← iotaG_eq k[X] FK, ← sepE_symm_alg]
  exact RingEquiv.apply_symm_apply (sepE k[X]) _

variable (φ : Pi1 Fq[X] (RatFunc Fq)) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) = algebraMap FK (maxUnram k[X] FK) (τK c))

theorem jA1_phi (y : maxUnram Fq[X] (RatFunc Fq)) :
    jA1 p Fq k FK (φ y) = (tauS k[X] FK (sigTA1 p Fq k FK φ) τK hs).symm (jA1 p Fq k FK y) := by
  rw [tauS_symm_apply, jA1_apply, jA1_apply, RingEquiv.symm_apply_apply, sLift_genEmb, sigTA1_apply,
    RingEquiv.apply_symm_apply]

/-- **`jB : proChart 𝔽_q[X] → integralClosure k[X] Ω_genS`.** -/
def jB : proChart Fq[X] (RatFunc Fq) Fq[X] →+* integralClosure k[X] (genS k[X]).Ω :=
  ((jA1 p Fq k FK).comp (integralClosure Fq[X] (maxUnram Fq[X] (RatFunc Fq))).val.toRingHom).codRestrict
    (integralClosure k[X] (genS k[X]).Ω) fun b =>
      IsIntegral.map_of_comp_eq (mapRingHom (algebraMap Fq k)) (jA1 p Fq k FK)
        (RingHom.ext fun a => (jA1_alg p Fq k FK a).symm) b.2

theorem jB_coe (b : proChart Fq[X] (RatFunc Fq) Fq[X]) :
    ((jB p Fq k FK b : integralClosure k[X] (genS k[X]).Ω) : (genS k[X]).Ω) =
      jA1 p Fq k FK (b : maxUnram Fq[X] (RatFunc Fq)) := rfl

end RamanujanPetersson.EtArithB1

end


end


