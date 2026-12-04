-- Prove2me | solution 1 for UpperTheory.V.FieldIso.isRegAlg_pullSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:36:42.459237+00:00
-- url     : https://prove2.me/submissions/b74c4009-c4ad-4da1-bdc4-e5592e6005d8

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_61.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_InfinitesimalCharacterPullback_HasInfCharPullSub
import Theorems.hex_0b.hex_71.Thm_UpperTheory_V_FieldIso_hasInfChar_pullSub
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution {π : CuspSub F a} (h : (CG.mk π).IsRegAlg) : (CG.mk (pullSub j π)).IsRegAlg := by
  rw [CG.isRegAlg_iff] at h ⊢
  intro τ
  obtain ⟨σ, rfl⟩ := exists_comp j τ
  have e : (CG.mk (pullSub j π)).infChar (σ.comp (j : E →+* F)) = (CG.mk π).infChar σ := by
    by_cases h1 : ∃ m, (CG.mk π).HasInfChar σ m
    · obtain ⟨m, hm⟩ := h1
      rw [hm.infChar_eq]
      exact CG.HasInfChar.infChar_eq (π := CG.mk (pullSub j π)) ((hasInfChar_pullSub j π σ m).2 hm)
    · rw [CG.infChar, CG.infChar, dif_neg h1, dif_neg]
      rintro ⟨m, hm⟩
      exact h1 ⟨m, (hasInfChar_pullSub j π σ m).1 hm⟩
  rw [e]
  exact h σ
end UpperTheory.V.FieldIso
