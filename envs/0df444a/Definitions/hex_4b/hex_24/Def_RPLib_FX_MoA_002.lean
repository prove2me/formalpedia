-- Prove2me | Definitions.hex_4b.hex_24.Def_RPLib_FX_MoA_002
-- name    : RPLib_FX_MoA_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:22:54.430397+00:00
-- url     : https://prove2.me/theorems/4b24b5c2-4679-5f48-b538-aac2907a3f72
-- title:
--   Katz's fourth-moment reduction, library file 002
-- statement:
--   File 002 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
--   * `S4.Def_RP_MomentA_Chc`: S4-MomentA, file 13: the chain of `r` Leray steps
--   * `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_f8.hex_91.Def_RPLib_FX_EtLerayHcL_002
import Definitions.hex_21.hex_f0.Def_RPLib_FX_FourB_002

/-!
# Katz's fourth-moment reduction, library file 002

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLeray_An`: S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)
* `S4.Def_RP_MomentA_Chc`: S4-MomentA, file 13: the chain of `r` Leray steps
* `S4.Def_RP_MomentA_Olz`: S4-MomentA, file 22a: inputs of the second Leray `A² × A⁴ ⟶ A⁴`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLeray_An =====
section

/-!
# S4-EtLeray, part 14: compact-support Leray for `A^(n+1) ⟶ A^n` (O4)

`An.cpt K (n + 1) = (A1.cpt K).prod (An.cpt K n)` and `An.projCpt K n = (A1.cpt K).baseChange (An.toSpecK K n)`,
so `hcLerayEquiv` applies; proper base change at the closed points comes from `EtPBC.good_cptOver`.
* `anZ_noeth_loft`: the closures `Z_n` are Noetherian and of finite type over `K`;
* `good_an`: `PBCGood` for `P^1 ×_K Z_n ⟶ Z_n` at every closed point;
* **`anLerayEquiv`**: `H^k_c(A^n, R^i pr_! F) ≃+ H^(k+i)_c(A^(n+1), F)` when `R^q pr_! F = 0` for `q ≠ i`;
* **`isZero_rshriek_an`**: `R^q pr_! F = 0` once the compact-support cohomology of the fibres over the closed
  points vanishes in degree `q`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K]

variable [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **Compact-support Leray for `A^(n+1) ⟶ A^n`** (one row): `H^k_c(A^n, R^i pr_! F) ≃+ H^(k+i)_c(A^(n+1), F)`
when `R^q pr_! F = 0` for `q ≠ i`. -/
def anLerayEquiv (n : ℕ) (F : EtSh Λ (An K (n + 1))) (i : ℕ)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((An.projCpt K n).Rshriek Λ q).obj F)) (k : ℕ) :
    (An.cpt K n).Hc Λ Set.univ (((An.projCpt K n).Rshriek Λ i).obj F) k ≃+
      (An.cpt K (n + 1)).Hc Λ Set.univ F (k + i) :=
  haveI := (anZ_noeth_loft K n).2
  hcLerayEquiv (A1.cpt K) (An.cpt K n) ((An.cpt K n).i ≫ (An.cpt K n).fbar)
    (fun x hx _ => good_an K Λ p l hl m hΛ n x hx) F i hF k

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_MomentA_Chc =====
section

/-!
# S4-MomentA, file 13: the chain of `r` Leray steps

* **`rowG k`** `= R^1 pr_!(L_ψ(Fn k) ⊗ pr_T^*(M k))` on `S`, **`proG r`** `= rowG 0 ⊗ ... ⊗ rowG (r-1)`;
* **`chainK`**: `H^n_c(S, proG r ⊗ H) ≅ H^(n+r)_c(ovX d r, P_r^*H ⊗ ovW r)` -- `r` coordinates traded
  for `r` degrees (for `r = 4`, `A⁶ ⟶ A²` of Katz pp. 29-32).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Chain

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  {gS : S ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gS] (d : Cpt gS) [IsNoetherian d.Z]
  [LocallyOfFiniteType (d.i ≫ d.fbar)]
  (Fn : ℕ → Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : ℕ → EtSh Λ (A1 K))

/-- The `k`-th row `R^1 pr_!(L_ψ(Fn k) ⊗ pr_T^*(M k))` on the base. -/
def rowG (k : ℕ) : EtSh Λ S :=
  ((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS (Fn k) (M k))

/-- The product `rowG 0 ⊗ ... ⊗ rowG (r-1)`, left-associated. -/
def proG : ℕ → EtSh Λ S
  | 0 => unitSh Λ S
  | r + 1 => proG r ⊗ rowG Fq K Λ ψ Fn M r

end Chain

end RamanujanPetersson.MomentA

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

include p l hl m hΛ in
theorem good_an24 (x : (An.cpt K 4).Z) (hx : IsClosed ({x} : Set (An.cpt K 4).Z)) :
    PBCGood Λ (EtLeray.prZ (An.cpt K 2) (An.cpt K 4)) (geomPtAt x) :=
  kunGood Λ K p l hl m hΛ (𝟙 _) (An.cpt K 2) (C2.isTower_An K 1) (An.cpt K 4) (C2.isTower_An K 3) x hx

end Ler

end RamanujanPetersson.MomentA

end

end


