-- Prove2me | Definitions.hex_a4.hex_21.Def_WeilConjectures_Etale_TruncationShriekCohomologyIsosHeavy
-- name    : WeilConjectures_Etale_TruncationShriekCohomologyIsosHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:46.473381+00:00
-- url     : https://prove2.me/theorems/a421a6a6-d27a-5014-b17f-85d0b547aaa7
-- title:
--   Three natural isomorphisms for reading compactly supported cohomology in the derived category
-- statement:
--   Let $j:U\to P$ be an open immersion, $\bar f:P\to S$, $q\in\mathbb Z$ and $n\in\mathbb N$. `truncationShriekCohomologyIsos j fbar q n` is a triple of natural isomorphisms:
--
--   - $\tau_{\ge q}\tau_{\le q}K\cong H^q(K)[-q]$ on $D^+(P_{\mathrm{et}})$;
--   - $H^q(j_!L)\cong j_!H^q(L)$ for $L\in D^+(U_{\mathrm{et}})$;
--   - $H^n\big(R\bar f_*(j_!F)\big)\cong R^n\bar f_*(j_!F)$ for abelian sheaves $F$ on $U$.
--
--   **Formalization Note.** Companion file: the three isomorphisms are separately published results imported as statements.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Remark 12.4 (tag 08J5), p. 42. M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Théorie des topos et cohomologie étale des schémas, tome 3, re-edition (Exposés IX–XIX), Exposé XVII, 5.1.3 and (5.1.8.3), PDF p. 221, 224. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_db.Def_DerivedCategory_Plus_CohomologyToTruncGE
import Definitions.hex_b3.hex_64.Def_WeilConjectures_Etale_CompactSupportHigherReadIso
import Definitions.hex_bd.hex_f2.Def_WeilConjectures_Etale_ShriekPlusHomologyIsoHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Three natural isomorphisms for reading compactly supported cohomology in the derived category -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The isomorphisms `τ_{≥ q} τ_{≤ q} ≅ H^q[-q]`, `H^q ∘ j_! ≅ j_! ∘ H^q` and `H^n(R f̄_* j_! F) ≅ R^n f̄_* j_! F`. -/
def WeilConjectures.Etale.truncationShriekCohomologyIsos
    {U P S : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (fbar : P ⟶ S) (q : ℤ) (n : ℕ) :
    letI exactShriek : PreservesFiniteLimits (shriek j) :=
      preservesFiniteLimits_of_natIso ((shriekShAdj j).leftAdjointUniq (shriekAdj j))
    (DerivedCategory.Plus.TStructure.t.truncLE q ⋙
        DerivedCategory.Plus.TStructure.t.truncGE q ≅
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf P) q ⋙
        DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) q) ×
    (pullPlus (shriek j) ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf P) q ≅
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf U) q ⋙ shriek j) ×
    (shriek j ⋙ DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0 ⋙
        (smallEtalePushforward fbar).rightDerivedFunctorPlus ⋙
          DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (n : ℤ) ≅
      RfShriek.higher j fbar n) := by
  letI exactShriek : PreservesFiniteLimits (shriek j) :=
    preservesFiniteLimits_of_natIso ((shriekShAdj j).leftAdjointUniq (shriekAdj j))
  exact ⟨DerivedCategory.Plus.cohomologySliceNatIso
      (A := SmallEtaleAbelianSheaf P) q,
    WeilConjectures.Etale.shriekPlusHomologyIso j q,
    WeilConjectures.Etale.compactSupportHigherReadIso j fbar n⟩


