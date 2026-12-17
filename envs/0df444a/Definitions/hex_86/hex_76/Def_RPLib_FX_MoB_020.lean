-- Prove2me | Definitions.hex_86.hex_76.Def_RPLib_FX_MoB_020
-- name    : RPLib_FX_MoB_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:00:23.134782+00:00
-- url     : https://prove2.me/theorems/8676a0fe-12c1-53c7-bb34-6317698f5883
-- title:
--   Katz's fourth-moment reduction, library file 020
-- statement:
--   File 020 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCupB_A4o`: S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`
--   * `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_cb.hex_d1.Def_RPLib_FX_MoB_007

/-!
# Katz's fourth-moment bound, library file 020

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCupB_A4o`: S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`
* `S4.Def_RP_EtCupB_Cns`: S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCupB_A4o =====
section

/-!
# S4-EtCup-B, file 46: A4 for the relative line `pr : A¹_S ⟶ S`

* **`isIso_a4Over`**: `a4Gen : R¹ pr_! G ⟶ Hom(R¹ pr_! F, Λ(-1))` is an isomorphism for a perfect pairing `e : F ⊗ G ⟶ Λ`;
* **`relDual`**: the isomorphism `R¹ pr_! G ≅ Hom(R¹ pr_! F, Λ(-1))` (the consumers' form).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray
  RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth

section Main

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (l : ℕ)
  [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m) (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}}
  [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

/-! `isIso_a4Over` takes atomic arguments only: a nested proof with compound arguments would be abstracted from the definition below
and checked a second time (10 s). -/

/-- **The consumers' form of A4**: `R¹ pr_! G ≅ Hom(R¹ pr_! F, Λ(-1))` for a perfect pairing `e : F ⊗ G ⟶ Λ`. -/
def relDual {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (pullback (A1.toSpecK K) gS)) (he : IsIso (curry e)) (hW : FibWInf K gS F)
    (hRF : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F))
    (hRG : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj G))
    (hL : IsLisse Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F)) :
    ((A1.cptOver K gS).Rshriek Λ 1).obj G ≅
      homSh (((A1.cptOver K gS).Rshriek Λ 1).obj F) (tw K Λ (l ^ m) S (-1)) :=
  dualGen p K Λ l hl m hΛ gS (A1.cptOver K gS) (C2.isTower_A1Over K gS)
    (kunHyp_over p Fq K Λ l hl m hΛ gS hF hG hW hRF) (trOver K Λ p l hl m hΛ gS) e
    (isIso_a4Over p Fq K Λ l hl hlp m hm hΛ gS hF hG e he hW hRF hRG hL)

/-- `relDual` is the adjoint of the cup product. -/
theorem relDual_hom {F G : EtSh Λ (pullback (A1.toSpecK K) gS)} (hF : IsLisseProj Λ F) (hG : IsLisseProj Λ G)
    (e : F ⊗ G ⟶ unitSh Λ (pullback (A1.toSpecK K) gS)) (he : IsIso (curry e)) (hW : FibWInf K gS F)
    (hRF : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F))
    (hRG : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj G))
    (hL : IsLisse Λ (((A1.cptOver K gS).Rshriek Λ 1).obj F)) :
    (relDual p Fq K Λ l hl hlp m hm hΛ gS hF hG e he hW hRF hRG hL).hom =
      a4Gen K Λ p l hl m hΛ gS (A1.cptOver K gS) (C2.isTower_A1Over K gS) (trOver K Λ p l hl m hΛ gS)
        (kunHyp_over p Fq K Λ l hl m hΛ gS hF hG hW hRF) e :=
  rfl

end Main

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Cns =====
section

/-!
# S4-EtCup-B, file 50: the duality of the consumers' families (S4-MomentA)

* **`famDual`**: `R¹ pr_!(L_ψ(-f) ⊗ pr^*M^∨) ≅ Hom(R¹ pr_!(L_ψ(f) ⊗ pr^*M), Λ(-1))` on `S`, for `W∞` fibres;
* **`auxDual`**: the case of Katz's auxiliary sheaves `G = R¹ pr_!(pr^*F ⊗ L_ψ(T^N + aT + bT^e))` on `A²`;
* `auxDualU`: `Ḡ ≅ G^∨` (the geometric form, `Λ(-1)` trivialised).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

/-! KERNEL RULE s18 (S4-EtCup-A): the universe polymorphic library uses `UnivLE.self`, not `UnivLE.zero`. -/
attribute [-instance] UnivLE.zero

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C3
  RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtCompact RamanujanPetersson.EtCupA RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtFinite Polynomial

variable (p : ℕ) [Fact p.Prime] (Fq K : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)] [Field K]
  [IsAlgClosed K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K] [ExpChar K p] [PerfectRing K p]
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [Finite Λ] [Module.Injective Λ Λ] (ψ : AddChar Fq Λ)
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (hlp : l ≠ p) (m : ℕ) (hm : 0 < m)

/-- **The duality of a family of twists** `L_ψ(f) ⊗ pr^*M` over `S`. -/
def famDual (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gS] (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) {M : EtSh Λ (A1 K)} (hM : IsLisseProj Λ M)
    (hW : FibWInf K gS (famSh Fq K Λ ψ gS Fn M))
    (hRF : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS Fn M)))
    (hRG : FreeClosedStalks Λ (((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS (-Fn) (dualSh M))))
    (hL : IsLisse Λ (((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS Fn M))) :
    ((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS (-Fn) (dualSh M)) ≅
      homSh (((A1.cptOver K gS).Rshriek Λ 1).obj (famSh Fq K Λ ψ gS Fn M)) (tw K Λ (l ^ m) S (-1)) :=
  relDual p Fq K Λ l hl hlp m hm hΛ gS (isLisseProj_famSh Fq K Λ ψ gS Fn hM) (isLisseProj_famSh Fq K Λ ψ gS (-Fn) hM.dual)
    (famPair Fq K Λ ψ gS Fn (evU M))
    (isIso_curry_famPair Fq K Λ ψ gS Fn hM.dual (evU M) (isIso_curry_evU (A1.toSpecK K) hM)) hW hRF hRG hL

end RamanujanPetersson.EtCupB

end

end


