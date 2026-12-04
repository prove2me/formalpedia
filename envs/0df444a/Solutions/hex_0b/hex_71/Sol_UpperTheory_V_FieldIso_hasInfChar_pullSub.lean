-- Prove2me | solution 1 for UpperTheory.V.FieldIso.hasInfChar_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:23:36.224658+00:00
-- url     : https://prove2.me/submissions/429bb503-398c-4927-b632-f69327ced0e2

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CuspRep
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.FieldIso
variable {E F : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field F] [NumberField F] [IsTotallyComplex F] {a : ℕ}
variable (j : E ≃+* F)
namespace UpperTheory.V.FieldIso
theorem _root_.solution (π : CuspSub F a) (τ : F →+* ℂ) (m : Multiset ℂ) :
    (pullSub j π).HasInfChar (τ.comp (j : E →+* F)) m ↔ π.HasInfChar τ m := by
  refine and_congr_right fun _ => forall_congr' fun u => ⟨fun h φ hφ => (pull a j).injective ?_, ?_⟩
  · rw [← cap_pull, map_smul]
    exact h _ ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨φ, hφ, rfl⟩
    change cap _ u (pull a j φ) = _ • pull a j φ
    rw [cap_pull, h φ hφ, map_smul]
end UpperTheory.V.FieldIso
