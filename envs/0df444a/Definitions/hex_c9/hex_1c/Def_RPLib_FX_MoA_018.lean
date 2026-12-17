-- Prove2me | Definitions.hex_c9.hex_1c.Def_RPLib_FX_MoA_018
-- name    : RPLib_FX_MoA_018
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T05:30:33.461571+00:00
-- url     : https://prove2.me/theorems/c91cae91-33b6-537b-b13f-a758d4dbc8e0
-- title:
--   Katz's fourth-moment reduction, library file 018
-- statement:
--   File 018 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--   * `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_7d.hex_2e.Def_RPLib_FX_MoA_001
import Definitions.hex_b8.hex_73.Def_RPLib_FX_MoA_011
import Definitions.hex_2d.hex_b6.Def_RPLib_FX_MoA_014

/-!
# Katz's fourth-moment reduction, library file 018

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
* `S4.Def_RP_MomentA_Mdt`: S4-MomentA, file 27: the data of the fourth moment
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Bcr =====
section

/-!
# S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf

With `hg : g ≫ gS₀ = gS` (so `g : S ⟶ S₀` over `Spec K`):
* `bcM_eq`: `bcM` is `FourierA.bcMap`;
* **`bcFamRIso`**: `g^* R^q pr_!(L_ψ(Fn) ⊗ pr_T^*M) ≅ R^q pr_!(L_ψ(bcM^♯ Fn) ⊗ pr_T^*M)`;
* **`isZero_bcFam`**: the rows that vanish over `S₀` vanish over `S`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth

section Bcr

end Bcr

section BcrIso

end BcrIso

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S S₀ : Scheme.{0}} [IsNoetherian S]
  [IsNoetherian S₀] (gS₀ : S₀ ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS₀]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

omit [Algebra.IsAlgebraic Fq K] in
include p l hl m hΛ in
/-- **The vanishing rows of a family sheaf survive base change.** -/
theorem isZero_bcFam (q : ℕ) (Fn : Γ(pullback (A1.toSpecK K) gS₀, ⊤)) (M : EtSh Λ (A1 K))
    (hv : IsZero (((A1.cptOver K gS₀).Rshriek Λ q).obj (famSh Fq K Λ ψ gS₀ Fn M))) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj
      (famSh Fq K Λ ψ gS ((bcM K gS₀ gS g hg).appTop.hom Fn) M)) :=
  IsZero.of_iso (Functor.map_isZero (pull g Λ) hv)
    (bcFamRIso Fq K Λ ψ p l hl m hΛ gS₀ gS g hg q Fn M).symm

end Fam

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtPD2B

section Fn

end Fn

section Rows

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime]
  (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (N e : ℕ)

omit [Algebra.IsAlgebraic Fq K] in
include p l hl m hΛ in
theorem rowG_van (F : EtSh Λ (A1 K)) (q : ℕ)
    (hv : IsZero (auxR Fq K Λ ψ F N e q)) :
    IsZero (((A1.cptOver K (An.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (An.toSpecK K 2) (fnG K N e) F)) := by
  have h := isZero_bcFam Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom
    (a2Iso_toSpecK K) q (g2Fn K N e) F hv
  rwa [bc_g2Fn] at h

omit [Algebra.IsAlgebraic Fq K] in
include p l hl m hΛ in
theorem rowGb_van (F : EtSh Λ (A1 K)) (q : ℕ)
    (hv : IsZero (((A1.cptOver K (AnP.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (AnP.toSpecK K 2) (-(g2Fn K N e)) (dualSh F)))) :
    IsZero (((A1.cptOver K (An.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (An.toSpecK K 2) (fnGb K N e) (dualSh F))) := by
  have h := isZero_bcFam Fq K Λ ψ p l hl m hΛ (AnP.toSpecK K 2) (An.toSpecK K 2) (a2Iso K).hom
    (a2Iso_toSpecK K) q (-(g2Fn K N e)) (dualSh F) hv
  rwa [bc_neg_g2Fn] at h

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtCupA RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.FourierA RamanujanPetersson.EtPD2B RamanujanPetersson.EtPBC.C4

section Dat

end Dat

section Hyp

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0)
  (m : ℕ) (hΛ' : ((l ^ m : ℕ) : Λ) = 0)
  (F : EtSh Λ (A1 K)) (hF : IsLisseProj Λ F) (N e : ℕ) (hN : 1 < N) (he : e < N)
  (hpN : ¬ ringChar Fq ∣ N) (hψ : ∃ a, IsUnit (ψ a - 1)) (hFb : EtH2W.UpperTriv K F (N : ℚ))

include p hl hΛ' hF hN he hpN hψ hFb in
theorem mom_hv : ∀ k q : ℕ, q ≠ 1 →
    IsZero (((A1.cptOver K (An.toSpecK K 2)).Rshriek Λ q).obj
      (famSh Fq K Λ ψ (An.toSpecK K 2) (momFn K N e k) (momM K Λ F k)))
  | 0, q, hq => rowG_van Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F q
      (auxR_van Fq K Λ ψ p l hl m hΛ' F hF N e hN he hpN hψ hFb q hq)
  | 1, q, hq => rowG_van Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F q
      (auxR_van Fq K Λ ψ p l hl m hΛ' F hF N e hN he hpN hψ hFb q hq)
  | _ + 2, q, hq => rowGb_van Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') N e F q
      (auxRbar_van Fq K Λ ψ p l hl m hΛ' F hF N e hN he hpN hψ hFb q hq)

end Hyp

end RamanujanPetersson.MomentA

end

end


