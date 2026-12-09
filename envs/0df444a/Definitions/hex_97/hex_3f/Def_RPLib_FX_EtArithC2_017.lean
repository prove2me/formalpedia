-- Prove2me | Definitions.hex_97.hex_3f.Def_RPLib_FX_EtArithC2_017
-- name    : RPLib_FX_EtArithC2_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:22:13.769879+00:00
-- url     : https://prove2.me/theorems/973f22a3-67eb-5d89-92e3-d0487c63f019
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 017
-- statement:
--   File 017 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_TrU`: S4-EtArith-C2 T5-U: the trace formula for `ρ_G` on `U = A¹ ∖ Z(g)` (pi1-model form)
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_74.hex_7f.Def_RPLib_FX_EtArithC2_015
import Definitions.hex_b1.hex_55.Def_RPLib_FX_EtArithC2_016

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 017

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

* `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_TrU`: S4-EtArith-C2 T5-U: the trace formula for `ρ_G` on `U = A¹ ∖ Z(g)` (pi1-model form)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_C2_PtSumU =====
section

/-!
# S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`

For C1's arithmetic representation `ρ_G = rhoRU` on `π₁(R_fin, Fg k g)` and every auxiliary degree `rr`,
`Σ_{a ∈ U(F_{q^m})} Tr(Frob_a | G_ā)` (`a ∈ K` with `τ^m a = a`, `g(a) ≠ 0`) is a valid Lefschetz point sum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open CurveCoh EtPi1Geo Lefschetz Polynomial Places
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithP
  RamanujanPetersson.EtArithB1 RamanujanPetersson.EtPi1Punct RamanujanPetersson.EtArithC1

section Gen

end Gen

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

include hτ in
/-- **T4d: the point sum on `U`.** `Σ_{a ∈ U(F_{q^m})} Tr(Frob_a | G_ā)` is a Lefschetz point sum of `ρ_G` at every
auxiliary degree `rr`. -/
theorem isPtSum_rhoRU [Module.Free Λ (stalk Λ G (genPt (AK K g)))]
    [Module.Finite Λ (stalk Λ G (genPt (AK K g)))] {e : ℕ} [CharP (Fg k g) p] (hq : Fintype.card k = p ^ e)
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτk : ∀ z, τk z = z ^ Fintype.card k) {m : ℕ} (hm : 0 < m) {rr : ℕ} (hQ : 1 < p ^ (e * rr))
    (T : Finset K) (hT : ∀ a, a ∈ T ↔ ((τk : K → K)^[m] a = a ∧ (g.map (algebraMap k K)).eval a ≠ 0)) :
    IsPtSum k (Fg k g) hq (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG) m rr
      (∑ a ∈ T, ptTrU K τA Λ G φG τk m a) := by
  obtain ⟨S, Fu, hS, hFu⟩ := exists_ptData k (Fg k g) hq hQ hφ hm ((τk : K →+* K) ^ m) (frPow_apply k K τk hτk m)
    (iotaSU hq rr hQ : _ →ₐ[k] K).toRingHom
  refine ⟨hQ, K, inferInstance, inferInstance, (τk : K →+* K) ^ m, frPow_apply k K τk hτk m,
    (iotaSU hq rr hQ : _ →ₐ[k] K).toRingHom, S, Fu, hS, hFu, ?_⟩
  rw [iotaSU_compat] at hS
  symm
  refine sum_rfinPtsU hg K τk hτk m S hS T hT _ _ fun u hu => ?_
  obtain ⟨hc, hfix⟩ := (hS u).1 hu
  obtain ⟨w, hw1, hw2, -⟩ := hFu u hu
  exact trace_rhoRU_inv p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk hτA hτk hm u hc hfix (Fu u) ⟨w, hw1, hw2⟩

end RamanujanPetersson.EtArithC2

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

include hτ in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
/-- **T5-U: the trace formula on `U = A¹ ∖ Z(g)` (pi1-model form).** -/
theorem trace_formula_U
    [Fintype (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    [DecidableEq (BdryS (Rfin k (Fg k g)) (Fg k g) (Fintype.card k) (Rinf k (Fg k g)))]
    {e : ℕ} (hq : Fintype.card k = p ^ e) (he : 0 < e)
    (l : ℕ) [Fact l.Prime] (hlq : ¬ l ∣ Fintype.card k) {N : ℕ} (hN : 0 < N) [IsLocalRing Λ]
    [Algebra (ZMod (l ^ N)) Λ] [Module.Free (ZMod (l ^ N)) Λ] [Module.Finite (ZMod (l ^ N)) Λ]
    {ϖ : Λ} (hϖ : IsLocalRing.maximalIdeal Λ = Ideal.span {ϖ})
    [Module.Free Λ (stalk Λ G (genPt (AK K g)))] [Module.Finite Λ (stalk Λ G (genPt (AK K g)))]
    (hτA : ∀ P : K[X], τA (algebraMap K[X] (AK K g) P) = algebraMap K[X] (AK K g) (P.map (τk : K →+* K)))
    (hτk : ∀ z, τk z = z ^ Fintype.card k) {m : ℕ} (hm : 0 < m)
    (T : Finset K) (hT : ∀ a, a ∈ T ↔ ((τk : K → K)^[m] a = a ∧ (g.map (algebraMap k K)).eval a ≠ 0)) :
    coneTr k (Fg k g) (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG) φ⁻¹ m =
      ∑ a ∈ T, ptTrU K τA Λ G φG τk m a := by
  haveI := charP_Fg (g := g) p
  have key := trace_level k (Fg k g) hq he l hlq hN hϖ (rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG)
    (isOpen_ker_rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG) hφ hm
  have hQ : 1 < p ^ (e * key.choose) :=
    Nat.one_lt_pow (Nat.mul_pos he key.choose_spec.1).ne' (Fact.out : p.Prime).one_lt
  exact key.choose_spec.2 _ dvd_rfl _
    (isPtSum_rhoRU p hg K FK φ hφ τA τK hs hτ Λ G φG hG τk hq hτA hτk hm hQ T hT)

end RamanujanPetersson.EtArithC2

end

end


