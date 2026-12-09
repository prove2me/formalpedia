-- Prove2me | Definitions.hex_c2.hex_b1.Def_RPLib_FX_EtArithC2_014
-- name    : RPLib_FX_EtArithC2_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:18:39.629227+00:00
-- url     : https://prove2.me/theorems/c2b14927-039a-5acb-b3d0-1d62072d50a5
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 014
-- statement:
--   File 014 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_C2_SpFr`: S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)
--   * `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
--   * `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
--   * `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_08.hex_03.Def_RPLib_FX_EtArithC2_009
import Definitions.hex_e4.hex_47.Def_RPLib_FX_EtArithC2_010
import Definitions.hex_27.hex_21.Def_RPLib_FX_EtArithC2_011
import Definitions.hex_03.hex_91.Def_RPLib_FX_EtArithC2_012

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 014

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

* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_C2_SpFr`: S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)
* `S4.Def_RP_EtArith_C2_PushFr`: S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly
* `S4.Def_RP_EtArith_C2_PtSumU`: S4-EtArith-C2 T4d: the Lefschetz point sum of `ρ_G` on `U = A¹ ∖ Z(g)`
* `S4.Def_RP_EtArith_C2_PushH`: S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

include hτ in
/-- **One step, explicit `g`**: `g(𝔓_x) = τ̃(𝔓_{σx})` and `spK (movePt x) ∘ stkT x = Φ_η ∘ g ∘ spK x`. -/
theorem spK_stkT' (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (h₀ : PtSep x)
    (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x))
    (c₀ : IsClosed ({ptCtr x} : Set (Spec (CommRingCat.of A))))
    (c₁ : IsClosed ({ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x)} : Set (Spec (CommRingCat.of A)))) :
    ∃ g : Gal (genPt A), (∀ b, b ∈ PP A (ptCtr x) ↔
      galB (conj A g) b ∈ P1 A K τA s τK hs hτ (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x))) ∧
      ∀ y, (spK k A Λ G _ h₁ c₁).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom y) =
      (phiIso A K τA s τK hs hτ Λ G φG).hom.hom (galRep Λ G (genPt A) g ((spK k A Λ G x h₀ c₀).hom y)) := by
  obtain ⟨g, hg⟩ := exists_conj_P1 A K τA s τK hs hτ (ptCtr x) _ (thK k A τk τA x h₀ h₁)
    (thK_chi k A τk τA x h₀ h₁)
  refine ⟨g, hg, fun y => ?_⟩
  have e : ((kPtStalkIso Λ x h₀).hom.app G).hom (((kPtStalkIso Λ x h₀).inv.app G).hom y) = y :=
    congrArg (fun f => f.hom y) ((kPtStalkIso Λ x h₀).inv_hom_id_app G)
  exact (congrArg (fun v => (spK k A Λ G _ h₁ c₁).hom ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom v)) e.symm).trans
    ((congrArg (spMap k A _ c₁ G).hom (kLink k A τk τA x h₀ h₁ Λ G φG _)).trans
      (sp_stkTg_of k A K τA s τK hs hτ (ptCtr x) _ c₀ c₁ (thK k A τk τA x h₀ h₁) (thK_chi k A τk τA x h₀ h₁) Λ g hg
        G φG _))

variable (hG : IsLisse Λ G)

include hτ in
/-- **The orbit, explicit `g_j`**: `spK x_i ∘ orbT i x = (Φ_η ρ(g_(i-1))) ⋯ (Φ_η ρ(g_0)) ∘ spK x`. -/
theorem spK_orbT' (i : ℕ) : ∀ (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))),
    ∃ gs : ℕ → Gal (genPt A), (∀ j < i, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      ∀ y, (spK k A Λ G _ (hS i) (hC i)).hom ((orbT τk (EtArithA.specAut τA) ⟨G, φG⟩ i x).hom y) =
      ((wordL (fun j => PhiU A K τA s τK hs hτ Λ G φG * rhoU A K Λ G hG (genToPi1 A K (gs j))) i :
        (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A)))
        ((spK k A Λ G x (hS 0) (hC 0)).hom y) := by
  induction i with
  | zero =>
    intro x hS hC
    refine ⟨fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero j), fun y => ?_⟩
    simp only [wordL_zero, Units.val_one, Module.End.one_apply]
    rfl
  | succ i ih =>
    intro x hS hC
    obtain ⟨gs', hgs', e'⟩ := ih (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x) (fun j => hS (j + 1))
      (fun j => hC (j + 1))
    obtain ⟨g, hg, eg⟩ := spK_stkT' k A K τA s τK hs hτ τk Λ G φG x (hS 0) (hS 1) (hC 0) (hC 1)
    let gs : ℕ → Gal (genPt A) := fun j => Nat.casesOn j g gs'
    refine ⟨gs, fun j hj => ?_, fun y => ?_⟩
    · cases j with
      | zero => exact hg
      | succ j => exact hgs' j (Nat.lt_of_succ_lt_succ hj)
    · rw [wordL_succ']
      refine (e' ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom y)).trans ?_
      rw [eg y]
      simp only [Units.val_mul, Module.End.mul_apply, coe_PhiU, coe_rhoU, EssSurj.fibRep_genToPi1, gs]
      rfl

include hτ in
/-- **`Frob_x` as an explicit word**: at a point over `F_(q^r)`, `spKL x` conjugates EtArith-P's arithmetic
Frobenius to `wordL (Φ_η ρ(g_j)) r`, with the prime conditions of all steps. -/
theorem spKL_conj_arithPt' (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))) :
    ∃ gs : ℕ → Gal (genPt A), (∀ j < r, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      (spKL k A Λ G hG x (hS 0) (hC 0)).conj
      ((arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP : _ ≃ₗ[Λ] _) : Module.End Λ _) =
      ((wordL (fun j => PhiU A K τA s τK hs hτ Λ G φG * rhoU A K Λ G hG (genToPi1 A K (gs j))) r :
        (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A))) := by
  obtain ⟨gs, hgs, e⟩ := spK_orbT' k A K τA s τK hs hτ τk Λ G φG hG r x hS hC
  refine ⟨gs, hgs, LinearMap.ext fun v => ?_⟩
  obtain ⟨y, rfl⟩ := (spKL k A Λ G hG x (hS 0) (hC 0)).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.coe_coe, arithPtL_apply]
  exact (spK_stkEq k A τA Λ G φG _ (hS 0) (hC 0) (hS r) (hC r) _).trans (e y)

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_C2_SpFr =====
section

/-!
# S4-EtArith-C2 I2c: Frobenius equivariance of specialization (any sheaf, not only lisse ones)

For a Weil sheaf `(G, φ_G)` on `Spec A` (`A` a finite type domain over `k = k̄`; no lisse-ness) and a `k`-point `x`
over `F_(q^r)` (`IsPtOver r x`) whose orbit points are separated and closed:
* `phiG g = Φ_η ∘ ρ(g)` for `g ∈ Gal(η)` (`Φ_η = phiIso`, EtArith-B1's Weil action on `G_η̄`);
* **`spK_orbT_gen`**: `sp_{x_i} ∘ orbT i x = phiG g_(i-1) ⋯ phiG g_0 ∘ sp_x` with B1's prime conditions `StepCond`;
* **`spK_arithPt_gen`**: `sp_x ∘ Frob_x = w ∘ sp_x` with `w = wordL (phiG ∘ g) r` (EtArith-P's arithmetic
  Frobenius `arithPtL`); **`spK_eigen`**: `sp_x` maps `c`-eigenvectors of `Frob_x` to `c`-eigenvectors of `w`.
This is B1's `spK_orbT'` / `spKL_conj_arithPt'` without the lisse hypothesis (`sp_x` need not be bijective).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtArithP RamanujanPetersson.EtArithB1

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [IsNoetherianRing A] (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

include hτ in
/-- **The orbit, any sheaf**: `sp_{x_i} ∘ orbT i x = phiG g_(i-1) ⋯ phiG g_0 ∘ sp_x`. -/
theorem spK_orbT_gen (i : ℕ) : ∀ (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))),
    ∃ gs : ℕ → Gal (genPt A), (∀ j < i, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      ∀ y, (spK k A Λ G _ (hS i) (hC i)).hom ((orbT τk (EtArithA.specAut τA) ⟨G, φG⟩ i x).hom y) =
      wordL (fun j => phiG A K τA s τK hs hτ Λ G φG (gs j)) i ((spK k A Λ G x (hS 0) (hC 0)).hom y) := by
  induction i with
  | zero =>
    intro x hS hC
    exact ⟨fun _ => 1, fun j hj => absurd hj (Nat.not_lt_zero j), fun y => rfl⟩
  | succ i ih =>
    intro x hS hC
    obtain ⟨gs', hgs', e'⟩ := ih (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x) (fun j => hS (j + 1))
      (fun j => hC (j + 1))
    obtain ⟨g, hg, eg⟩ := spK_stkT' k A K τA s τK hs hτ τk Λ G φG x (hS 0) (hS 1) (hC 0) (hC 1)
    let gs : ℕ → Gal (genPt A) := fun j => Nat.casesOn j g gs'
    refine ⟨gs, fun j hj => ?_, fun y => ?_⟩
    · cases j with
      | zero => exact hg
      | succ j => exact hgs' j (Nat.lt_of_succ_lt_succ hj)
    · rw [wordL_succ', Module.End.mul_apply]
      refine (e' ((stkT τk (EtArithA.specAut τA) ⟨G, φG⟩ x).hom y)).trans ?_
      rw [eg y]
      rfl

include hτ in
/-- **`sp_x ∘ Frob_x = w ∘ sp_x`** (any sheaf) at a point over `F_(q^r)`, `w = wordL (phiG ∘ g) r`. -/
theorem spK_arithPt_gen (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of A)))) :
    ∃ gs : ℕ → Gal (genPt A), (∀ j < r, StepCond k A K τA s τK hs hτ τk x gs j) ∧
      ∀ y, (spK k A Λ G x (hS 0) (hC 0)).hom (arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP y) =
      wordL (fun j => phiG A K τA s τK hs hτ Λ G φG (gs j)) r ((spK k A Λ G x (hS 0) (hC 0)).hom y) := by
  obtain ⟨gs, hgs, e⟩ := spK_orbT_gen k A K τA s τK hs hτ τk Λ G φG r x hS hC
  refine ⟨gs, hgs, fun y => ?_⟩
  rw [arithPtL_apply]
  exact (spK_stkEq k A τA Λ G φG _ (hS 0) (hC 0) (hS r) (hC r) _).trans (e y)

end RamanujanPetersson.EtArithC2

end


end

-- ===== S4.Def_RP_EtArith_C2_PushFr =====
section

/-!
# S4-EtArith-C2 I1b: Frobenius at a puncture, `(j_* G)_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly

Setting of C2 SpIP: `j : U = Spec A ⟶ P¹` open, `s` closed with chart `A¹ = Spec k[X]` and `p1Pt k s`, `H` on the
chart, `G` lisse on `U`, `e : G|_V ≅ H|_V`; now `H` carries a Weil structure `φH` for `σ = specAut τA` on `A¹`, and
`x : Spec k ⟶ A¹` is a `k`-point over `F_(q^r)` centred at `p1Pt k s`.
* `kSt : H_{kPt x} ≅ H_{p1Pt k s}` (`kPtStalkIso`), `spP1_kSt`: `spP1 ∘ kSt = genP1 ∘ sp_x` (B1 `spK`);
* `frobGen = genP1 ∘ Φ_H ∘ genP1⁻¹` on `G_η̄` and `genP1_phiG`: `genP1 ∘ (Φ_H ρ_H(g)) = frobGen ρ_G(θ g) ∘ genP1`
  (`θ = thetaP1 j s`, so the geometric part acts through `Gal(η_U)` and `π₁(U)`);
* **`spP1_arithPt`**: `spP1 (Frob_x y) = w (spP1 y)`, `w = ∏_{i<r} frobGen ∘ ρ_G(θ g_i)`, with EtArith-B1's
  Frobenius conditions `StepCond` for the `g_i` at `x` (any `H`, I2 + Frobenius);
* **I1 for `j_* G`** (`H = pushC j s G`, `e = eC`, any Weil structure `φ` on it): `pushKEquiv :
  (j_* G)_{kPt x} ≃ₗ (G_η̄)^{I_s}` (bijective: C2 PushSt) and **`pushSt_arithPt`**: it carries `Frob_x` to `w`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

variable (K0 : Type) [Field K0] [Algebra (Polynomial k) K0] [IsFractionRing (Polynomial k) K0]
  (τA : Polynomial k ≃+* Polynomial k) (s0 : maxUnram (Polynomial k) K0 ≃+* maxUnram (Polynomial k) K0)
  (τK : K0 ≃+* K0)
  (hs0 : ∀ c : K0, s0 (algebraMap K0 (maxUnram (Polynomial k) K0) c) =
    algebraMap K0 (maxUnram (Polynomial k) K0) (τK c))
  (hτ : ∀ a : Polynomial k, τK (algebraMap (Polynomial k) K0 a) = algebraMap (Polynomial k) K0 (τA a))
  (τk : k ≃+* k) (φH : (pull (EtArithA.specAut τA).hom Λ).obj H ≅ H)

include hτ in
/-- **Frobenius at a puncture through `spP1`**: `spP1 (Frob_x y) = w (spP1 y)` (any `H` with a Weil structure). -/
theorem spP1_arithPt (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ A1 k)
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ i, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x i))
    (hC : ∀ i, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x i)} : Set (A1 k)))
    (hxs : ptCtr x = p1Pt k s) :
    ∃ gs : ℕ → Gal (GenBr.genPt (Polynomial k)),
      (∀ i < r, EtArithB1.StepCond k (Polynomial k) K0 τA s0 τK hs0 hτ τk x gs i) ∧
      ∀ y : ((EtArithA.kPt x).stalkF Λ).obj H, (spP1 K j s hs H G hG e ((kSt s H x (hS 0) hxs).hom.hom
          (arithPtL τk (EtArithA.specAut τA) ⟨H, φH⟩ r x hP y)) : stalk Λ G (GenBr.genPt A)) =
        frobWord j s H G e K0 τA s0 τK hs0 hτ φH gs r
          (spP1 K j s hs H G hG e ((kSt s H x (hS 0) hxs).hom.hom y)) := by
  obtain ⟨gs, hgs, hw⟩ := spK_arithPt_gen k (Polynomial k) K0 τA s0 τK hs0 hτ τk Λ H φH r x hP hS hC
  refine ⟨gs, hgs, fun y => ?_⟩
  rw [spP1_kSt K j s hs H G hG e x (hS 0) hxs (hC 0), spP1_kSt K j s hs H G hG e x (hS 0) hxs (hC 0), hw y]
  exact wordL_conj (genP1 j s H G e).hom.hom _ _
    (fun i v => genP1_phiG j s H G e K0 τA s0 τK hs0 hτ φH (gs i) v) r _

/-! ### I1 for `j_* G` -/

end RamanujanPetersson.EtArithC2

end


end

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

variable {k : Type} [Field k] [Fintype k] [DecidableEq (RatFunc k)] {g : k[X]} (hg : g ≠ 0) (K : Type) [Field K]
  [Algebra k K] (τk : K ≃+* K)

theorem frPow_uU (hτk : ∀ z, τk z = z ^ Fintype.card k) (m : ℕ) (a : K)
    (ha : (g.map (algebraMap k K)).eval a ≠ 0) (hfix : (τk : K → K)^[m] a = a) :
    ((τk : K →+* K) ^ m).comp (uU hg a ha) = uU hg a ha := by
  refine rfinU_hom_ext hg (fun c => ?_) ?_
  · rw [RingHom.comp_apply, ← RingHom.comp_apply (uU hg a ha), uU_compat]
    exact frPow_algebraMap k K τk hτk m c
  · rw [RingHom.comp_apply, uU_X, RingHom.coe_pow, RingEquiv.coe_toRingHom, hfix]

/-- **Points of `U` over `F_{q^m}` as `R_fin`-points**: a sum over the `k`-points `u` of `Spec R_fin` fixed by
`τ^m` is a sum over the `a ∈ K` with `τ^m a = a`, `g(a) ≠ 0` (`a = u(T)`). -/
theorem sum_rfinPtsU {M : Type} [AddCommMonoid M] (hτk : ∀ z, τk z = z ^ Fintype.card k) (m : ℕ)
    (S : Finset (Rfin k (Fg k g) →+* K))
    (hS : ∀ u, u ∈ S ↔ (u.comp (algebraMap k (Rfin k (Fg k g))) = algebraMap k K ∧ ((τk : K →+* K) ^ m).comp u = u))
    (T : Finset K) (hT : ∀ a, a ∈ T ↔ ((τk : K → K)^[m] a = a ∧ (g.map (algebraMap k K)).eval a ≠ 0))
    (f : (Rfin k (Fg k g) →+* K) → M) (f' : K → M) (hff : ∀ u ∈ S, f u = f' (u (tR hg X))) :
    ∑ u ∈ S, f u = ∑ a ∈ T, f' a := by
  refine Finset.sum_bij' (fun u _ => u (tR hg X)) (fun a ha => uU hg a ((hT a).1 ha).2)
    (fun u hu => ?_) (fun a ha => ?_) (fun u hu => ?_) (fun a ha => uU_X hg a _) hff
  · obtain ⟨hc, hfix⟩ := (hS u).1 hu
    refine (hT _).2 ⟨?_, evalG_ne_zero hg u hc⟩
    have h := RingHom.congr_fun hfix (tR hg X)
    rwa [RingHom.comp_apply, RingHom.coe_pow, RingEquiv.coe_toRingHom] at h
  · exact (hS _).2 ⟨uU_compat hg a _, frPow_uU hg K τk hτk m a _ ((hT a).1 ha).1⟩
  · exact (eq_uU hg u ((hS u).1 hu).1).symm

end Gen

end RamanujanPetersson.EtArithC2

end

end

-- ===== S4.Def_RP_EtArith_C2_PushH =====
section

/-!
# S4-EtArith-C2 I1c: `H_x̄ ≅ (G_η̄)^{I(x)}` Frobenius-equivariantly for `H` on `A¹` with `H ≅ j_* (H|_U)` at `x`

Setting of C2 SpIP (`H` on the chart `A¹` at `s`, `G` lisse on `U`, `e : G|_V ≅ H|_V`):
* `uC : H ⟶ pushC j s G` (= `j_* G` on the chart), the adjunct of `e⁻¹` (the unit `H ⟶ j_* j^* H` up to `e`), with
  `he_uC` (it matches `e` and `eC`) and **`spP1_uC`**: `spP1` of `j_* G` after `uC_x̄` is `spP1` of `H`;
* **`spP1_bijective_of_uC`**: if `uC` is bijective on the stalk at `x = p1Pt k s` (`H` is the middle extension at
  `x`), then `spP1 : H_x̄ ⟶ (G_η̄)^{I_s}` is bijective; `spP1EquivOf` the resulting `≃ₗ`;
* with a Weil structure `φH` on `H` and a `k`-point `x` over `F_(q^r)` centred at `p1Pt k s`: `kEquivH :
  H_{kPt x} ≃ₗ (G_η̄)^{I_s}` and **`kEquivH_arithPt`**: it carries `Frob_x` to the Frobenius word of C2 PushFr.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithC2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtSpecial RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtArithP

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] (j : Spec (CommRingCat.of A) ⟶ P1 k)
  [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k))) {Λ : Type} [CommRing Λ]
  (H : EtSh Λ (A1 k)) (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G)
  (e : (res (pullback.snd (p1Chart k s) j) Λ).obj G ≅ (res (pullback.fst (p1Chart k s) j) Λ).obj H)

variable (hu : Function.Bijective (((geomPtAt (p1Pt k s)).stalkF Λ).map (uC j s H G e)).hom)

variable (K0 : Type) [Field K0] [Algebra (Polynomial k) K0] [IsFractionRing (Polynomial k) K0]
  (τA : Polynomial k ≃+* Polynomial k) (s0 : maxUnram (Polynomial k) K0 ≃+* maxUnram (Polynomial k) K0)
  (τK : K0 ≃+* K0)
  (hs0 : ∀ c : K0, s0 (algebraMap K0 (maxUnram (Polynomial k) K0) c) =
    algebraMap K0 (maxUnram (Polynomial k) K0) (τK c))
  (hτ : ∀ a : Polynomial k, τK (algebraMap (Polynomial k) K0 a) = algebraMap (Polynomial k) K0 (τA a))
  (τk : k ≃+* k) (φH : (pull (EtArithA.specAut τA).hom Λ).obj H ≅ H)

include hτ in
/-- **I1 for the middle extension `H`**: `kEquivH (Frob_x y) = w (kEquivH y)`, `w` the Frobenius word of PushFr. -/
theorem kEquivH_arithPt (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ A1 k)
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ i, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x i))
    (hC : ∀ i, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x i)} : Set (A1 k)))
    (hxs : ptCtr x = p1Pt k s) :
    ∃ gs : ℕ → Gal (GenBr.genPt (Polynomial k)),
      (∀ i < r, EtArithB1.StepCond k (Polynomial k) K0 τA s0 τK hs0 hτ τk x gs i) ∧
      ∀ y : ((EtArithA.kPt x).stalkF Λ).obj H,
        (kEquivH K j s hs H G hG e hu x (hS 0) hxs (arithPtL τk (EtArithA.specAut τA) ⟨H, φH⟩ r x hP y) :
          stalk Λ G (GenBr.genPt A)) =
        frobWord j s H G e K0 τA s0 τK hs0 hτ φH gs r (kEquivH K j s hs H G hG e hu x (hS 0) hxs y) := by
  obtain ⟨gs, hgs, hw⟩ := spP1_arithPt K j s hs H G hG e K0 τA s0 τK hs0 hτ τk φH r x hP hS hC hxs
  refine ⟨gs, hgs, fun y => ?_⟩
  refine (kEquivH_val K j s hs H G hG e hu x (hS 0) hxs _).trans ((hw y).trans ?_)
  exact congrArg _ (kEquivH_val K j s hs H G hG e hu x (hS 0) hxs y).symm

end RamanujanPetersson.EtArithC2

end


end


