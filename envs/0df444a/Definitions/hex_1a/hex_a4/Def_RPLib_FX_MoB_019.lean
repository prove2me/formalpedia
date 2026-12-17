-- Prove2me | Definitions.hex_1a.hex_a4.Def_RPLib_FX_MoB_019
-- name    : RPLib_FX_MoB_019
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:58:28.465831+00:00
-- url     : https://prove2.me/theorems/1aa4e7ed-2865-5f2e-9f54-a9f0d8f60f45
-- title:
--   Katz's fourth-moment reduction, library file 019
-- statement:
--   File 019 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_MomentB_Mo1`: S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_b8.hex_82.Def_RPLib_FX_MoB_002
import Definitions.hex_7d.hex_11.Def_RPLib_FX_MoB_003
import Definitions.hex_d1.hex_9a.Def_RPLib_FX_MoB_006
import Definitions.hex_cb.hex_d1.Def_RPLib_FX_MoB_007
import Definitions.hex_f3.hex_eb.Def_RPLib_FX_MoB_011

/-!
# Katz's fourth-moment bound, library file 019

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_MomentB_Mo1`: S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

variable {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] (F : EtSh Λ X)

variable {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- The boundary map `H^n_E(S \ O) → H^(n+1)_E(S ∩ O)`. -/
def bdE (n : ℕ) : HE E F (S \ (O : Set X)) n →+ HE E F (S ∩ (O : Set X)) (n + 1) :=
  ((heEquiv E F (wvSet_U hS O) (n + 1)).symm.toAddMonoidHom.comp (excEδ E F S O n)).comp
    (heEquiv E F (wvSet_Z hS O) n).toAddMonoidHom

/-- **Excision for `HE`, exactness at `H^(n+1)_E(S ∩ O)`.** -/
theorem bdE_extOE_exact (n : ℕ) : Function.Exact (bdE E F hS O n) (extOE E F hS O (n + 1)) :=
  exact_conj (heEquiv E F (wvSet_Z hS O) n) (heEquiv E F (wvSet_U hS O) (n + 1))
    (heEquiv E F (wvSet_cut hS) (n + 1)) (excE_exact₁ E F S O n)

end ExcE

namespace Cpt

end Cpt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_MomentB_Mo1 =====
section

/-!
# S4-MomentB, item 6a (part c1): `|(End (End G_η̄))_{π₁}| ≤ |(((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)_η̄)_{π₁}|`

For `G`, `Ḡ` lisse-projective on `Spec A` with `Ḡ ≅ G^∨` (in the application `G = auxR`,
`Ḡ = auxRbar`, `EtCupB.auxDualU`), the generic stalk of `E' = ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ` (the sheaf of
MomentA's `momentIso`) maps onto `End (End G_η̄)` equivariantly (`phiEE` after `tens3`, `piGen`),
so in a basis `b` of `G_η̄` with monodromy matrices `s`:
`|(End_Λ (Matrix d d Λ))_{π₁}| ≤ |(E'_η̄)_{π₁}|` (`card_coinvConj_le_moment`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Representation

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] [Finite Λ]

/-- **`|(End_Λ (Matrix d d Λ))_{π₁}| ≤ |(E'_η̄)_{π₁}|`**, `E' = ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ`, `Ḡ ≅ G^∨`. -/
theorem card_coinvConj_le_moment {G Gb : EtSh Λ (Spec (CommRingCat.of A))} (hG : IsLisseProj Λ G)
    (hGb : IsLisseProj Λ Gb) (eb : Gb ≅ dualSh G) {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt A))) (s : Pi1 A K →* GL d Λ)
    (hσ : ∀ γ, LinearMap.toMatrix b b (EssSurj.fibRep A K G hG.isLisse γ) = (s γ : Matrix d d Λ))
    [Finite (Coinvariants (EssSurj.fibRep A K (((G ⊗ G) ⊗ Gb) ⊗ Gb)
      (((hG.tens hG).tens hGb).tens hGb).isLisse))] :
    Nat.card (Coinvariants (linHom (conjRepS Λ s) (conjRepS Λ s))) ≤
      Nat.card (Coinvariants (EssSurj.fibRep A K (((G ⊗ G) ⊗ Gb) ⊗ Gb)
        (((hG.tens hG).tens hGb).tens hGb).isLisse)) :=
  card_coinvEndEnd_le b (EssSurj.fibRep A K G hG.isLisse) s hσ _
    (phiEE (piGen A hG eb).toLinearMap ∘ₗ (tens3 A G Gb).toLinearMap)
    (fun γ => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [tens3_fibRep A K hG hGb γ x]
      exact LinearMap.congr_fun (phiEE_equivariant (EssSurj.fibRep A K G hG.isLisse)
        (EssSurj.fibRep A K Gb hGb.isLisse) (piGen A hG eb).toLinearMap
        (fun γ f => piGen_fibRep A K hG hGb eb γ f) γ) (tens3 A G Gb x))
    ((phiEE_surjective b _ (piGen A hG eb).surjective).comp (tens3 A G Gb).surjective)

end RamanujanPetersson.MomentB

end

end


