-- Prove2me | Definitions.hex_07.hex_90.Def_RPLib_FX_MoA_006
-- name    : RPLib_FX_MoA_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:24:39.350318+00:00
-- url     : https://prove2.me/theorems/07907d11-4e74-526c-b7bd-37e83c13cbed
-- title:
--   Katz's fourth-moment reduction, library file 006
-- statement:
--   File 006 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--   * `S4.Def_RP_FourierA_P8Fib2`: S4-FourierA, part 8: fibres of the relative `A^2_S = A^2_K ×_K S`
--   * `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
--   * `S4.Def_RP_FourierA_P8Map2`: S4-FourierA, part 10a: the map `1 × g : A^2_{S'} ⟶ A^2_S`
--   * `S4.Def_RP_FourierA_P8Res2`: S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`
--   * `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001

/-!
# Katz's fourth-moment reduction, library file 006

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Van5`: S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`
* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
* `S4.Def_RP_FourierA_P8Fib2`: S4-FourierA, part 8: fibres of the relative `A^2_S = A^2_K ×_K S`
* `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
* `S4.Def_RP_FourierA_P8Map2`: S4-FourierA, part 10a: the map `1 × g : A^2_{S'} ⟶ A^2_S`
* `S4.Def_RP_FourierA_P8Res2`: S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`
* `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_B_Van5 =====
section

/-!
# S4-EtPD2-B, part 1b: `H^n_c(A^1 × Y, F) = 0` for `n > 4`

For `A^1 × Y ⊆ P^1 × Z_d` (`(A1.cpt K).prod d`, `d` any compactification of `Y` over `K = K̄`):
* `good_prZ`: PBC for `P^1 × Z_d ⟶ Z_d` at the closed points;
* **`hc_eq_zero_of_gt`**: `H^n_c(A^1 × Y, F) = 0` for `n > 4` when every sheaf on `P_d` has `H^q = 0` for `q > 2`
  (vanishing-range Leray, S4-EtArtinVan `H_eq_zero_of_range`, with `R^q pr_! = 0` for `q ≥ 3`).
The instances for `A^2 = An K 2` and `A^1 × A^1` are in `Def_RP_EtPD2_B_Van5A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

section Gen

variable {Y : Scheme.{0}} [IsNoetherian Y] {gY : Y ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gY]
  (d : Cpt gY) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)]

include p l hl m hΛ in
/-- PBC for `P^1 × Z_d ⟶ Z_d` at the closed points. -/
theorem good_prZ (x : d.Z) (hx : IsClosed ({x} : Set d.Z)) :
    PBCGood Λ (prZ (A1.cpt K) d) (geomPtAt x) :=
  haveI := isIso_geomPtAt (d.i ≫ d.fbar) x hx
  good_cptOver K Λ p l hl m hΛ (d.i ≫ d.fbar) (geomPtAt x)

end Gen

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_FourierA_P8Ab1 =====
section

/-!
# S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`

`A^1 = An K 1`, `A^2 = An K 2 = A^1 ×_K A^1` (S4-EtCompact `An`), coordinates `T1` (base) and `T2` (fibre of
`An.proj K 1`), constants `c_j ∈ Γ(Spec K, ⊤)`.
* `h_eq_zero_of_isZero`, `subsingleton_hc_of_isZero`: cohomology of a zero sheaf vanishes;
* `isZero_rshriek_lpsiLin_unit`: `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit;
* `hc_an_lt`: low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`;
* `kerA1 c = L_psi(c·T)` on `A^1`, **`subsingleton_hc_an1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`;
* `kerA2 c1 c2 = L_psi(c1·T1 + c2·T2)` on `A^2` (used in part 7b).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section Zero

end Zero

section Unit

end Unit

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- `L_psi(c1·T1 + c2·T2)` on `A^2 = An K 2`. -/
abbrev kerA2 (c1 c2 : Γ(Spec (CommRingCat.of K), ⊤)) : EtSh Λ (An K 2) :=
  Lpsi Fq Λ ψ (An K 2) (ιP Fq K (An.toSpecK K 1))
    (linP K (An.toSpecK K 1) (linP K (An.toSpecK K 0) 0 c1) ((An.toSpecK K 1).appTop.hom c2))

end An

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Fib2 =====
section

/-!
# S4-FourierA, part 8: fibres of the relative `A^2_S = A^2_K ×_K S`

`S` over `Spec K`, `s` a `K`-rational geometric point, `A^2_S` with the compactification
`(An.cpt K 2).baseChange gS`.
* `fibSec2 K gS s : A^2_K ⟶ A^2_S` (`fibSec2_fst`, `fibSec2_snd`, `fibSec2_toSpecK`);
* `valK K gS s a ∈ Γ(Spec K, ⊤)`: the value of `a ∈ Γ(S, ⊤)` at `s`; `valK_ne_zero` on `S.basicOpen a`;
* `T1A`, `T2A`: the coordinates of `A^2_K`; `lin2 K gS a1 a2 = a1·T1 + a2·T2` on `A^2_S`; `ι2`;
* **`fibKer2Iso`**: `fibSec2^* L_psi(a1·T1 + a2·T2) ≅ kerA2 (a1(s)) (a2(s))`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C2

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

/-- The coordinate `T1` of `A^2_K` (pulled back from `A^1_K`). -/
abbrev T1A : Γ(An K 2, ⊤) := liftP K (An.toSpecK K 1) (tP K (An.toSpecK K 0))

/-- The coordinate `T2` of `A^2_K` (the fibre coordinate of `A^2_K ⟶ A^1_K`). -/
abbrev T2A : Γ(An K 2, ⊤) := tP K (An.toSpecK K 1)

/-- `a1·T1 + a2·T2` on `A^2_S`. -/
def lin2 (a1 a2 : Γ(S, ⊤)) : Γ(pullback (An.toSpecK K 2) gS, ⊤) :=
  (pullback.fst (An.toSpecK K 2) gS).appTop.hom (T1A K) * (pullback.snd (An.toSpecK K 2) gS).appTop.hom a1 +
    (pullback.fst (An.toSpecK K 2) gS).appTop.hom (T2A K) * (pullback.snd (An.toSpecK K 2) gS).appTop.hom a2

/-- The `F_q`-structure of `A^2_S`. -/
abbrev ι2 (Fq : Type) [Field Fq] [Algebra Fq K] : Fq →+* Γ(pullback (An.toSpecK K 2) gS, ⊤) :=
  ιOf Fq K (pullback.snd (An.toSpecK K 2) gS ≫ gS)

theorem appTop_id_apply {X : Scheme.{0}} (x : Γ(X, ⊤)) : (𝟙 X : X ⟶ X).appTop.hom x = x := by
  simp [Scheme.Hom.appTop]

/-- `kerA2`'s linear form is `c1·T1 + c2·T2`. -/
theorem kA2_eq (c1 c2 : Γ(Spec (CommRingCat.of K), ⊤)) :
    linP K (An.toSpecK K 1) (linP K (An.toSpecK K 0) 0 c1) ((An.toSpecK K 1).appTop.hom c2) =
      T1A K * (An.toSpecK K 2).appTop.hom c1 + T2A K * (An.toSpecK K 2).appTop.hom c2 := by
  have e0 : liftP K (An.toSpecK K 0) 0 = 0 := map_zero (pullback.snd (A1.toSpecK K) (An.toSpecK K 0)).appTop.hom
  have e3 : liftP K (An.toSpecK K 1) (tP K (An.toSpecK K 0) * liftP K (An.toSpecK K 0) c1) =
      liftP K (An.toSpecK K 1) (tP K (An.toSpecK K 0)) *
        liftP K (An.toSpecK K 1) (liftP K (An.toSpecK K 0) c1) :=
    map_mul (pullback.snd (A1.toSpecK K) (An.toSpecK K 1)).appTop.hom _ _
  show liftP K (An.toSpecK K 1) (liftP K (An.toSpecK K 0) 0 +
      tP K (An.toSpecK K 0) * liftP K (An.toSpecK K 0) c1) +
      tP K (An.toSpecK K 1) * liftP K (An.toSpecK K 1) ((An.toSpecK K 1).appTop.hom c2) = _
  rw [e0, zero_add, e3]
  rfl

variable (s : GeomPt S) [IsIso (s.pt ≫ gS)]

/-- The fibre section `A^2_K ≅ (A^2_S)_s ⟶ A^2_S`. -/
def fibSec2 : An K 2 ⟶ pullback (An.toSpecK K 2) gS :=
  (fibBCIso (An.cpt K 2) gS s).eX.inv ≫ cptιX ((An.cpt K 2).baseChange gS) s

theorem fibSec2_fst : fibSec2 K gS s ≫ pullback.fst (An.toSpecK K 2) gS = 𝟙 (An K 2) := by
  rw [fibSec2, Category.assoc, ← fibBCIso_eX, Iso.inv_hom_id]

theorem fibSec2_snd : fibSec2 K gS s ≫ pullback.snd (An.toSpecK K 2) gS =
    ((fibBCIso (An.cpt K 2) gS s).eX.inv ≫ cptfs ((An.cpt K 2).baseChange gS) s) ≫ s.pt := by
  rw [fibSec2, Category.assoc, Category.assoc, cptιX_comp]

theorem fibSec2_toSpecK : fibSec2 K gS s ≫ pullback.snd (An.toSpecK K 2) gS ≫ gS = An.toSpecK K 2 := by
  rw [← pullback.condition, ← Category.assoc, fibSec2_fst, Category.id_comp]

/-- The value of `a ∈ Γ(S, ⊤)` at the `K`-rational geometric point `s`. -/
def valK (a : Γ(S, ⊤)) : Γ(Spec (CommRingCat.of K), ⊤) :=
  (inv (s.pt ≫ gS)).appTop.hom (s.pt.appTop.hom a)

theorem pt_appTop_valK (a : Γ(S, ⊤)) : s.pt.appTop.hom a = (s.pt ≫ gS).appTop.hom (valK K gS s a) := by
  rw [valK, ← appTop_comp_apply, IsIso.hom_inv_id, appTop_id_apply]

theorem valK_ne_zero (a : Γ(S, ⊤)) (hs : s.center ∈ S.basicOpen a) : valK K gS s a ≠ 0 := by
  intro h0
  apply pt_appTop_ne_zero s a hs
  rw [pt_appTop_valK K gS s a, h0, map_zero]

theorem fibSec2_liftS (a : Γ(S, ⊤)) :
    (fibSec2 K gS s).appTop.hom ((pullback.snd (An.toSpecK K 2) gS).appTop.hom a) =
      (An.toSpecK K 2).appTop.hom (valK K gS s a) := by
  have hm : ((fibBCIso (An.cpt K 2) gS s).eX.inv ≫ cptfs ((An.cpt K 2).baseChange gS) s) ≫ s.pt ≫ gS =
      An.toSpecK K 2 := by
    rw [← Category.assoc, ← fibSec2_snd, Category.assoc]
    exact fibSec2_toSpecK K gS s
  rw [← appTop_comp_apply, fibSec2_snd, appTop_comp_apply, pt_appTop_valK K gS s a, ← appTop_comp_apply, hm]

theorem fibSec2_lin2 (a1 a2 : Γ(S, ⊤)) :
    (fibSec2 K gS s).appTop.hom (lin2 K gS a1 a2) =
      linP K (An.toSpecK K 1) (linP K (An.toSpecK K 0) 0 (valK K gS s a1))
        ((An.toSpecK K 1).appTop.hom (valK K gS s a2)) := by
  have hf : ∀ x, (fibSec2 K gS s).appTop.hom ((pullback.fst (An.toSpecK K 2) gS).appTop.hom x) = x := fun x => by
    rw [← appTop_comp_apply, fibSec2_fst, appTop_id_apply]
  rw [kA2_eq, lin2, map_add, map_mul, map_mul, hf, hf, fibSec2_liftS, fibSec2_liftS]

theorem fibSec2_ι2 (Fq : Type) [Field Fq] [Algebra Fq K] :
    (fibSec2 K gS s).appTop.hom.comp (ι2 K gS Fq) = ιP Fq K (An.toSpecK K 1) := by
  rw [ι2, ιOf_comp, fibSec2_toSpecK]
  rfl

variable [IsAlgClosed K] (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] (Λ : Type)
  [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)

/-- **The fibre of `L_psi(a1·T1 + a2·T2)` at `s`** is `L_psi(a1(s)·T1 + a2(s)·T2)` on `A^2_K`. -/
def fibKer2Iso (a1 a2 : Γ(S, ⊤)) :
    (pull (fibSec2 K gS s) Λ).obj (Lpsi Fq Λ ψ _ (ι2 K gS Fq) (lin2 K gS a1 a2)) ≅
      kerA2 Fq K Λ ψ (valK K gS s a1) (valK K gS s a2) :=
  pullLpsiIso Fq Λ ψ (fibSec2 K gS s) _ _ ≪≫
    lpsiCongr Fq Λ ψ (fibSec2_ι2 K gS s Fq) (fibSec2_lin2 K gS s a1 a2)

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Stk2 =====
section

/-!
# S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`

`c = (An.cpt K 2).baseChange gS`, the compactification of `A^2_S = A^2_K ×_K S ⟶ S`.
* `isTower_an2`: `c.fbar` is a tower over `K`;
* `subsingleton_fib2_of_sec`, `isZero_stalk_rshriek_an2_of_fib`: the stalk of `R^q c_! F` at a `K`-rational geometric
  point `s` vanishes when `H^q_c(A^2_K, fibSec2^* F) = 0` (the `n = 2` form of S4-EtOrth `subsingleton_fib_of_sec`);
* `subsingleton_hc_kerA2`: `H^q_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` if `q ≠ 4` or `(c1, c2) ≠ 0`;
* **`isZero_stalk_lin2`**: the stalk of `R^q c_! L_psi(a1·T1 + a2·T2)` at a closed `x` is `0` when `q ≠ 4` or
  `x ∈ D(a1) ∪ D(a2)`;
* **`p8_isZero_two`**: `R^q c_! L_psi(a1·T1 + a2·T2) = 0` for `q ≠ 4`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

theorem subsingleton_fib2_of_sec (K : Type) [Field K] (Λ : Type) [CommRing Λ] {S : Scheme.{0}}
    (gS : S ⟶ Spec (CommRingCat.of K)) (s : GeomPt S) [IsIso (s.pt ≫ gS)]
    (F : EtSh Λ (pullback (An.toSpecK K 2) gS)) (q : ℕ)
    (h : Subsingleton ((An.cpt K 2).Hc Λ Set.univ ((pull (fibSec2 K gS s) Λ).obj F) q)) :
    Subsingleton ((fibCpt ((An.cpt K 2).baseChange gS) s).Hc Λ Set.univ
      ((pull (cptιX ((An.cpt K 2).baseChange gS) s) Λ).obj F) q) := by
  have e2 : (pull (fibBCIso (An.cpt K 2) gS s).eX.hom Λ).obj ((pull (fibSec2 K gS s) Λ).obj F) ≅
      (pull (cptιX ((An.cpt K 2).baseChange gS) s) Λ).obj F :=
    (pullCompIso Λ (fibBCIso (An.cpt K 2) gS s).eX.hom (fibSec2 K gS s)).symm.app F ≪≫
      (pullCongr Λ (by simp [fibSec2])).app F
  exact ((hcIso Λ _ e2 q).symm.trans
    (hcTr (fibBCIso (An.cpt K 2) gS s) Λ ((pull (fibSec2 K gS s) Λ).obj F) q).symm).injective.subsingleton

section Stalk

end Stalk

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Map2 =====
section

/-!
# S4-FourierA, part 10a: the map `1 × g : A^2_{S'} ⟶ A^2_S`

* `bcMap2 K gS g : A^2_{S'} ⟶ A^2_S` with `bcMap2_fst`, `bcMap2_snd`;
* `bcMap2_eq`: the first projection of `A^2_S ×_S S'` is `bcbcIso`'s source iso followed by `bcMap2`;
* `bcMap2_lin2`, `bcMap2_ι2`: `(1 × g)^*` of `a1·T1 + a2·T2` and of the `F_q`-structure.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

variable (K : Type) [Field K] {S S' : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (g : S' ⟶ S)

set_option backward.isDefEq.respectTransparency false in
/-- `1 × g : A^2_{S'} ⟶ A^2_S`. -/
abbrev bcMap2 : pullback (An.toSpecK K 2) (g ≫ gS) ⟶ pullback (An.toSpecK K 2) gS :=
  pullback.map _ _ _ _ (𝟙 _) g (𝟙 _) (by simp) (by simp)

set_option backward.isDefEq.respectTransparency false in
theorem bcMap2_fst :
    bcMap2 K gS g ≫ pullback.fst (An.toSpecK K 2) gS = pullback.fst (An.toSpecK K 2) (g ≫ gS) := by
  simp [bcMap2]

set_option backward.isDefEq.respectTransparency false in
theorem bcMap2_snd :
    bcMap2 K gS g ≫ pullback.snd (An.toSpecK K 2) gS = pullback.snd (An.toSpecK K 2) (g ≫ gS) ≫ g := by
  simp [bcMap2]

set_option backward.isDefEq.respectTransparency false in
theorem bcMap2_eq :
    pullback.fst (pullback.snd (An.toSpecK K 2) gS) g =
      (bcbcIso (An.cpt K 2) gS g rfl).eX.hom ≫ bcMap2 K gS g := by
  apply pullback.hom_ext
  · simp [bcMap2]
    rw [bcbcIso_eX_fst]
  · simpa [bcMap2, bcbcIso_eX_snd_assoc] using
      (pullback.condition (f := pullback.snd (An.toSpecK K 2) gS) (g := g))

theorem bcMap2_lin2 (a1 a2 : Γ(S, ⊤)) :
    (bcMap2 K gS g).appTop.hom (lin2 K gS a1 a2) = lin2 K (g ≫ gS) (g.appTop.hom a1) (g.appTop.hom a2) := by
  simp only [lin2, map_add, map_mul]
  rw [← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply, bcMap2_fst,
    bcMap2_snd, appTop_comp_apply, appTop_comp_apply]

theorem bcMap2_ι2 (Fq : Type) [Field Fq] [Algebra Fq K] :
    (bcMap2 K gS g).appTop.hom.comp (ι2 K gS Fq) = ι2 K (g ≫ gS) Fq := by
  rw [ιOf_comp, ← Category.assoc, bcMap2_snd, Category.assoc]

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_FourierA_P8Res2 =====
section

/-!
# S4-FourierA, part 10c: `R^4 pr_! L_psi(a1·T1 + a2·T2)` restricted to `V(a1, a2)`

* `bcAn2LpsiIso`: `g^* R^q c_! L_psi(a1·T1 + a2·T2) ≅ R^q c'_! L_psi(g^*a1·T1 + g^*a2·T2)`;
* `lin2_zero_zero`, `r4Unit`: `R^4 c_! Λ ≅ Λ_S` on `A^2_S ⟶ S` (S4-EtPBC-C3 `An.rTr` with the twist trivialized);
* **`p8ResTwo`**: for `g : S' ⟶ S` with `g^* a1 = g^* a2 = 0`, `g^* R^4 c_! L_psi(a1·T1 + a2·T2) ≅ Λ_S'`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

theorem lin2_zero_zero (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) :
    lin2 K gS 0 0 = 0 := by
  simp [lin2]

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_Olz =====
section

/-!
# S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`

`good_an24` (proper base change for `prZ (An.cpt K 2) (An.cpt K 4)`), `orthF a1 a2 W`
`= L_ψ(lin2 a1 a2) ⊗ pr₂^*W` and its vanishing `orthF_zero` outside degree 4.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Ler

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1))
  (a1 a2 : Γ(An K 4, ⊤))

/-- The sheaf `L_ψ(lin2 a1 a2) ⊗ pr₂^*W` on `A² × A⁴`. -/
def orthF (W : EtSh Λ (An K 4)) : EtSh Λ (pullback (An.toSpecK K 2) (An.toSpecK K 4)) :=
  Lpsi Fq Λ ψ _ (ι2 K (An.toSpecK K 4) Fq) (lin2 K (An.toSpecK K 4) a1 a2) ⊗
    (pull (pullback.snd (An.toSpecK K 2) (An.toSpecK K 4)) Λ).obj W

end Ler

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Rws =====
section

/-!
# S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`

Along `a2Iso : A² ≅ Spec K[z₀, z₁]` (`z₀ ↦ T1A`, `z₁ ↦ T2A`):
* **`rowGIso`**: `a2^*(auxR F N e 1) ≅ R¹ pr_! famSh (famFn X^N X X^e T1A T2A) F`;
* **`rowGbIso`**: `a2^*(auxRbar F N e) ≅ R¹ pr_! famSh (famFn (-X^N) (-X) (-X^e) T1A T2A) F^∨`;
* the transported vanishing `rowG_van`, `rowGb_van` (`q ≠ 1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B

section Fn

end Fn

section Rows

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (N e : ℕ)

/-- The family function of `G` on the tower model. -/
abbrev fnG : Γ(pullback (A1.toSpecK K) (An.toSpecK K 2), ⊤) :=
  famFn K (An.toSpecK K 2) (X ^ N) X (X ^ e) (T1A K) (T2A K)

/-- The family function of `Ḡ` on the tower model. -/
abbrev fnGb : Γ(pullback (A1.toSpecK K) (An.toSpecK K 2), ⊤) :=
  famFn K (An.toSpecK K 2) (-X ^ N) (-X) (-X ^ e) (T1A K) (T2A K)

end Rows

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Mdt =====
section

/-!
# S4-MomentA, file 27: the data of the fourth moment

The four rows `G, G, Ḡ, Ḡ` as a family over the tower model of `A²`:
`momFn N e j = famFn (±T^N) (±T) (±T^e) T1A T2A` and `momM F j = F, F, F^∨, F^∨, ...`
(sign `+` for `j < 2`), with the hypotheses of the chain `chainK`:
`mom_hv` (rows only in degree 1), `mom_hG` (free stalks of the rows), `mom_hM` (free stalks of `M j`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4

section Dat

variable (K : Type) [Field K]

/-- `a, a, -a, -a, -a, ...` -/
def sgnN (a : K[X]) : ℕ → K[X]
  | 0 => a
  | 1 => a
  | _ + 2 => -a

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ]

/-- `F, F, F^∨, F^∨, ...` -/
def momM (F : EtSh Λ (A1 K)) : ℕ → EtSh Λ (A1 K)
  | 0 => F
  | 1 => F
  | _ + 2 => dualSh F

/-- The family functions of the four rows. -/
abbrev momFn (N e : ℕ) : ℕ → Γ(pullback (A1.toSpecK K) (An.toSpecK K 2), ⊤) := fun j =>
  famFn K (An.toSpecK K 2) (sgnN K (X ^ N) j) (sgnN K X j) (sgnN K (X ^ e) j) (T1A K) (T2A K)

end Dat

section Hyp

end Hyp

end RamanujanPetersson.MomentA

end

end


