-- Prove2me | Definitions.hex_64.hex_f6.Def_RPLib_FX_EtArithB1_017
-- name    : RPLib_FX_EtArithB1_017
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:09:20.951812+00:00
-- url     : https://prove2.me/theorems/64f62531-2f49-53aa-91ac-de9da5388782
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 017
-- statement:
--   File 017 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_7a.hex_3a.Def_RPLib_FX_EtArithB1_016

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 017

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_CurvE =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)

For a lisse Weil sheaf `(G, φ_G)` on `A¹_k` (finite `Λ`, Weil structure along `σ̃ = sigTA1 φ`) and a `k`-point `x`
over `F_(q^r)` (`IsPtOver r x`, orbit points separable with closed centres), with `u = pre x ∘ (𝔽_q[X] → k[X])`
the place of `x` and `Fr = τ_k^r`:
* **`exists_frobWord`**: the word `E = ∏ φ·cmp(g_j)` of the explicit Frobenius chain is a Frobenius element at
  `u` (`Lefschetz.IsFrobPt`), and `rhoArA1 E = spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArA1_of_isFrobPt`**, **`charpoly_rhoArA1_of_isFrobPt`**: for EVERY Frobenius element `F` at `u`
  (S4-CurveCoh / S4-GalCover / Lefschetz), `rhoArA1 F` is conjugate to the transported stalk Frobenius and
  `charpoly (rhoArA1 F) = charpoly (arithPt x)` (EtArith-P's arithmetic Frobenius at `x`);
* `finite_range_place`: `range u` is finite when `τA` fixes `𝔽_q[X]` and `τ_k` is a `Q`-power map, `Q > 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ)
  (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) =
    algebraMap FK (maxUnram k[X] FK) (τK c))
  (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))
  (τk : k ≃+* k) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X])))
  (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

include hτ in
/-- **Agreement with the Frobenius elements at places**: `charpoly (rhoArA1 F) = charpoly (arithPt x)` for every
Frobenius element `F` at the place of `x`. -/
theorem charpoly_rhoArA1_of_isFrobPt [Module.Free Λ (stalk Λ G (genPt k[X]))]
    [Module.Finite Λ (stalk Λ G (genPt k[X]))] (r : ℕ) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k[X]))
    [Module.Free Λ (((EtArithA.kPt x).stalkF Λ).obj G)] [Module.Finite Λ (((EtArithA.kPt x).stalkF Λ).obj G)]
    (hP : IsPtOver (EtArithA.sigK τk) (EtArithA.specAut τA) r x)
    (hS : ∀ j, PtSep (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j))
    (hC : ∀ j, IsClosed ({ptCtr (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x j)} :
      Set (Spec (CommRingCat.of k[X]))))
    (hfin : (Set.range (placeA1 Fq k x)).Finite) (F : Pi1 Fq[X] (RatFunc Fq))
    (hF : IsFrobPt Fq[X] (RatFunc Fq) ((τk : k →+* k) ^ r) (placeA1 Fq k x) F) :
    LinearMap.charpoly ((rhoArA1 p Fq k FK φ hφ τA τK hs hτ Λ G φG hG F : (Module.End Λ (stalk Λ G (genPt k[X])))ˣ) :
      Module.End Λ (stalk Λ G (genPt k[X]))) =
      LinearMap.charpoly ((arithPtL τk (EtArithA.specAut τA) ⟨G, φG⟩ r x hP).toLinearMap :
        Module.End Λ (((EtArithA.kPt x).stalkF Λ).obj G)) := by
  obtain ⟨u, hu, he⟩ := isConj_rhoArA1_of_isFrobPt p Fq k FK φ hφ τA τK hs hτ τk Λ G φG hG r x hP hS hC hfin F hF
  rw [charpoly_units_conj Λ hu, he, LinearEquiv.charpoly_conj]

end RamanujanPetersson.EtArithB1

end


end


