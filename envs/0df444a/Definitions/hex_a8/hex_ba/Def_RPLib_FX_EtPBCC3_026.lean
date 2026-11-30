-- Prove2me | Definitions.hex_a8.hex_ba.Def_RPLib_FX_EtPBCC3_026
-- name    : RPLib_FX_EtPBCC3_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T13:59:25.437987+00:00
-- url     : https://prove2.me/theorems/a8bad409-dbca-55bf-b701-acc90e18afab
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 026
-- statement:
--   File 026 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
--   * `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
--   * `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_62.hex_42.Def_RPLib_FX_EtPBCC3_022
import Definitions.hex_52.hex_49.Def_RPLib_FX_EtPBCC3_024
import Definitions.hex_81.hex_c0.Def_RPLib_FX_EtPBCC3_025

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 026

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1H0`: S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)
* `S4.Def_RP_EtPBC_C3_LinA`: S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear
* `S4.Def_RP_EtLeray_RelSh`: S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1H0 =====
section

/-!
# S4-EtCompact, part 30: `H^0_c(A^1, Λ) = 0` and `H^1_c(A^1, Λ) ≃ H^1(P^1, Λ)` (O8a, file 4)

* `smulEnd r F : F ⟶ F` (multiplication by `r : Λ`); its stalk maps are `r • 𝟙` (`stalk_smulEnd`).
* `exists_lift_unitSh`: if `ρ : A ⟶ B` is epi, `A ≅ Λ_X` and `B` has zero stalks off one point `x0`, every
  `ψ : Λ_X ⟶ B` lifts through `ρ` (stalk at `x0` is cyclic on `1`).
* `resC_zero_surjective`: `H^0_c(S) → H^0_c(S \ O)` is onto when `cut S F ≅ Λ_X` and `S \ O` is at most a point;
  hence `extO` is injective in degree `1` (`extO_one_injective_of`).
* `P1.hcA1_zero_eq_zero`, **`A1.hc_zero_eq_zero`**: `H^0_c(A^1, Λ) = 0` (any field).
* **`A1.hcEquivP1One`**: `H^1_c(A^1, Λ) ≃+ H^1(P^1, Λ)` (`K` algebraically closed).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section Smul

end Smul

section Lift

end Lift

section Res

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- ... hence extension by zero is injective in degree `1`. -/
theorem extO_one_injective_of (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)
    (e : unitSh Λ X ≅ cut Λ S F) (x0 : X) (hSO : S \ (O : Set X) ⊆ {x0}) :
    Function.Injective (extO F hS O 1) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (bdSet_extO_exact F hS O 0 a).1 ha
  obtain ⟨c, rfl⟩ := resC_zero_surjective F hS O e x0 hSO b
  exact (resC_bdSet_exact F hS O 0 _).2 ⟨c, rfl⟩

end Res

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinA =====
section

/-!
# S4-EtPBC-C3, part 2: the Kummer step of the trace, `Λ`-linear

* `kappa_smul`: `κ(r • c) = r • κ(c)` (naturality `kappa_comp` along `r • 𝟙`);
* **`h1EquivL A K hG : H¹(Spec A, G) ≃ₗ[Λ] H¹_cont(π₁, G_η̄)`** (the `Λ`-linear `h1Equiv`).
`Gm.nonempty_h1EquivL` is in `Def_RP_EtPBC_C3_LinG`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

section Kappa

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

variable {G : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisse Λ G)

theorem h1EquivL_apply (x : H Λ G 1) : h1EquivL A K hG x = h1Equiv A K hG x := rfl

end Kappa

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtLeray_RelSh =====
section

/-!
# S4-EtLeray, part 18: relative one-row Leray for `R(g ∘ f)_! = R g_! ∘ R f_!` (D2 geometry)

For `X := X0 ×_S Y`, `f : X ⟶ Y` the base change of `f0 : X0 ⟶ S` (computed by `c0.baseChange g`) and
`g ∘ f : X ⟶ S` (computed by `c0.prod d`), with `R^q f_! F = 0` for `q ≠ i`:
* **`relLerayIso`**: `R^(m+i)(g ∘ f)_! F ≅ R^m g_!(R^i f_! F)` (a named sheaf isomorphism);
* **`isZero_rshriek_prod_lt`**: `R^n(g ∘ f)_! F = 0` for `n < i`;
* **`hc_eq_zero_of_lt`**: `H^n_c(X, F) = 0` for `n < i`;
* the `A^(n+1) ⟶ A^n ⟶ Spec K` instances `anRelIso`, `isZero_rshriek_an_lt`, `hc_an_eq_zero_of_lt`.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

section D2

variable {Λ : Type u} [CommRing Λ]
variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
variable {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
  (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
  (F : EtSh Λ (pullback f0 g)) (i : ℕ)
  (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F))

/-- **Relative one-row Leray** (D2 geometry): `R^(m+i)(g ∘ f)_! F ≅ R^m g_!(R^i f_! F)`. -/
def relLerayIso (m : ℕ) :
    ((c0.prod d).Rshriek Λ (m + i)).obj F ≅ (d.Rshriek Λ m).obj (((c0.baseChange g).Rshriek Λ i).obj F) :=
  haveI : PreservesFiniteLimits (push (prodPr c0 d) Λ) :=
    haveI := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits; inferInstance
  haveI : PreservesFiniteLimits (push d.fbar Λ) :=
    haveI := (pullAdj d.fbar Λ).rightAdjoint_preservesLimits; inferInstance
  haveI : (push (prodPr c0 d) Λ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pullAdj (prodPr c0 d) Λ)
  (rderPrIso c0 d (m + i)).app (((c0.prod d).ext Λ).obj F) ≪≫
    relRowIso (push (prodPr c0 d) Λ) (push d.fbar Λ) i _ (isZero_rderPr c0 d gZ hP F i hF) m ≪≫
    ((push d.fbar Λ).rightDerived m).mapIso (keyIso c0 d gZ hP i F)

include gZ hP hF in
/-- **Vanishing below the row**: `R^n(g ∘ f)_! F = 0` for `n < i`. -/
theorem isZero_rshriek_prod_lt (n : ℕ) (hn : n < i) : IsZero (((c0.prod d).Rshriek Λ n).obj F) :=
  haveI : PreservesFiniteLimits (push (prodPr c0 d) Λ) :=
    haveI := (pullAdj (prodPr c0 d) Λ).rightAdjoint_preservesLimits; inferInstance
  haveI : PreservesFiniteLimits (push d.fbar Λ) :=
    haveI := (pullAdj d.fbar Λ).rightAdjoint_preservesLimits; inferInstance
  haveI : (push (prodPr c0 d) Λ).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (pullAdj (prodPr c0 d) Λ)
  (isZero_relRow_lt (push (prodPr c0 d) Λ) (push d.fbar Λ) i _ (isZero_rderPr c0 d gZ hP F i hF) n hn).of_iso
    ((rderPrIso c0 d n).app _)

end D2

section An

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (n : ℕ) (F : EtSh Λ (An K (n + 1))) (i : ℕ)
  (hF : ∀ q : ℕ, q ≠ i → IsZero (((An.projCpt K n).Rshriek Λ q).obj F))

include p l hl m hΛ hF in
/-- **Relative one-row Leray for `A^(n+1) ⟶ A^n ⟶ Spec K`**:
`R^(k+i)(A^(n+1) → Spec K)_! F ≅ R^k(A^n → Spec K)_!(R^i pr_! F)`. -/
def anRelIso (k : ℕ) :
    ((An.cpt K (n + 1)).Rshriek Λ (k + i)).obj F ≅
      ((An.cpt K n).Rshriek Λ k).obj (((An.projCpt K n).Rshriek Λ i).obj F) :=
  haveI := (anZ_noeth_loft K n).2
  relLerayIso (A1.cpt K) (An.cpt K n) ((An.cpt K n).i ≫ (An.cpt K n).fbar)
    (fun x hx _ => good_an K Λ p l hl m hΛ n x hx) F i hF k

include p l hl m hΛ hF in
/-- `R^k(A^(n+1) → Spec K)_! F = 0` for `k < i`. -/
theorem isZero_rshriek_an_lt (k : ℕ) (hk : k < i) : IsZero (((An.cpt K (n + 1)).Rshriek Λ k).obj F) :=
  haveI := (anZ_noeth_loft K n).2
  isZero_rshriek_prod_lt (A1.cpt K) (An.cpt K n) ((An.cpt K n).i ≫ (An.cpt K n).fbar)
    (fun x hx _ => good_an K Λ p l hl m hΛ n x hx) F i hF k hk

end An

end RamanujanPetersson.EtLeray

end

end


