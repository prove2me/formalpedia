-- Prove2me | solution 1 for GlobalTheory.Pass.potDRL_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:06.713358+00:00
-- url     : https://prove2.me/submissions/8083f447-77a8-460a-9c35-8a18d9ab4524

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_83.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExtStatement
import Definitions.hex_0c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotDRLOfTied
import Theorems.hex_d5.hex_23.Thm_GlobalTheory_DRFil_isDR_of_isCrys
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Per_CrisDR_isDR_of_isCrys
import Theorems.hex_a3.hex_2a.Thm_GlobalTheory_T_restrict_crystalline_deRham_finiteExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
open GlobalTheory GlobalTheory.Pass
namespace GlobalTheory.Pass
theorem _root_.solution : ∀ (L : LocTheory) (A : ∀ (l : ℕ) [Fact l.Prime], LocAinf l (L l)), (∀ (l : ℕ) [Fact l.Prime], Nonempty (LocTied l (L l) (A l))) → PotDRL L := by
  intro L A hT l _ K K' LL h R hc
  obtain ⟨T⟩ := hT l
  exact (GlobalTheory.T.restrict_crystalline_deRham_finiteExt l (L l) (A l) T K K' LL h R.V R.ρ).2.2
    (GlobalTheory.Per.CrisDR.isDR_of_isCrys l (L l) (A l) T K' LL R.V _ hc).1
end GlobalTheory.Pass
