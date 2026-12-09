-- Prove2me | Definitions.hex_74.hex_7f.Def_RPLib_FX_EtArithC2_015
-- name    : RPLib_FX_EtArithC2_015
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:18:42.706333+00:00
-- url     : https://prove2.me/theorems/747f80f6-e463-5168-a7f3-82bebca40082
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 015
-- statement:
--   File 015 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C2_Lev`: S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_08.hex_03.Def_RPLib_FX_EtArithC2_009

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 015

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

* `S4.Def_RP_EtArith_C2_Lev`: S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C2_Lev =====
section

/-!
# S4-EtArith-C2 T2: the pi1-model trace formula at one coefficient level

For a single continuous representation `ρ` of `Pi1 (Rfin Fq K) K` on a finite free module over a finite local ring
`Λ` with principal maximal ideal that is free over some `ℤ/l^N` (e.g. `O/l^n` for `O = O_λ`): for every sufficiently
divisible auxiliary degree `rr`, every valid point sum `Σ_{u ∈ U(𝔽_{q^m})} Tr(ρ(F_u)⁻¹ | M)` equals the alternating
trace of the geometric Frobenius `φ⁻¹ ^ m` on the cone complex (`K⁰ = M`, `K¹`, `K²`), i.e.
`Σ_i (-1)^i Tr(frob^m | curveH^i_c(ρ))` at the level of the perfect complex (no freeness of `H^i_c` needed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace EtArithC2

noncomputable section

open Places GalCover CurveCoh CP4a PerfectCx Lefschetz

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable {p e : ℕ} [Fact p.Prime] [CharP K p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

include hq he in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **T2 LEVEL: the pi1-model trace formula for one representation.** -/
theorem trace_level (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card Fq)
    [Fintype (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    [DecidableEq (BdryS (Rfin Fq K) K (Fintype.card Fq) (Rinf Fq K))]
    {N : ℕ} (hN : 0 < N) {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Finite Λ] [Algebra (ZMod (l ^ N)) Λ]
    [Module.Free (ZMod (l ^ N)) Λ] [Module.Finite (ZMod (l ^ N)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ})
    {M : Type} [AddCommGroup M] [Module Λ M] [Module.Free Λ M] [Module.Finite Λ M]
    (ρ : Representation Λ (Pi1 (Rfin Fq K) K) M) (hρ : IsOpen (ρ.ker : Set (Pi1 (Rfin Fq K) K)))
    {φ : Pi1 (Rfin Fq K) K} (hφ : IsFrobLift (Rfin Fq K) K (Fintype.card Fq) φ) {m : ℕ} (hm : 0 < m) :
    ∃ R, 0 < R ∧ ∀ rr, R ∣ rr → ∀ x, IsPtSum Fq K hq ρ m rr x →
      LinearMap.trace Λ M (ρ φ⁻¹ ^ m) -
        LinearMap.trace Λ _ (frob1 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) φ⁻¹
          (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) ^ m) +
        LinearMap.trace Λ _ (frob2 ρ (pi1geo (Rfin Fq K) K (Fintype.card Fq)) (bdryInf Fq K).inertia φ⁻¹
          (trueTau (bdryInf Fq K) φ⁻¹) (trueH (bdryInf Fq K) φ⁻¹) (trueCompat (bdryInf Fq K) φ⁻¹) ^ m) = x := by
  classical
  obtain ⟨Mf, hM, hMU, Gf, _, _, π, τ, hπM, hπ, hτ⟩ := exists_level (Rfin Fq K) K ρ hρ
  subst hτ
  have : Finite M := Module.finite_of_finite Λ
  obtain ⟨a, ha, ha'⟩ := exists_exact_nilp hϖ
  refine ⟨m * Fintype.card Gf, Nat.mul_pos hm Fintype.card_pos, fun rr hR x hx => ?_⟩
  obtain ⟨hQ, Ω, _, _, Fr, hFr, ιS, S, Fu, hS, hFu, rfl⟩ := hx
  let _ : Fintype (ConjClasses Gf) := Fintype.ofFinite _
  let _ : Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq)).map π) := Fintype.ofFinite _
  let _ : ∀ s, Fintype ((pi1geo (Rfin Fq K) K (Fintype.card Fq) ⊓ (bdryInf Fq K).inertia s).map π) :=
    fun _ => Fintype.ofFinite _
  have h := lefschetz_main_O Fq K hq he l N ((Fintype.card Gf).factorization l) hN hlq hϖ ha ha' hM hMU π hπM hπ
    hφ le_rfl τ hm hR hQ Fr hFr ιS S hS Fu hFu
  have hs : ∀ u, τ (π (Fu u))⁻¹ = (τ.comp π) (Fu u)⁻¹ := fun u => by rw [MonoidHom.comp_apply, map_inv π]
  simp only [hs] at h
  exact h

end

end EtArithC2
end RamanujanPetersson


end


