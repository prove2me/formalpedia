-- Prove2me | solution 1 for GlobalTheory.DefiniteClassFinite.exists_finset_double_cosets_Umax
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:35:33.731001+00:00
-- url     : https://prove2.me/submissions/056afc5f-b126-40dd-9ba5-360c3c5cd8b9

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Theorems.hex_51.hex_ec.Thm_GlobalTheory_DefiniteClassFinite_back_fwd
import Theorems.hex_d2.hex_b3.Thm_GlobalTheory_DefiniteClassFinite_back_smul
import Theorems.hex_c9.hex_20.Thm_GlobalTheory_DefiniteClassFinite_back_mem_GQ
import Theorems.hex_22.hex_43.Thm_GlobalTheory_DefiniteClassFinite_isOpen_Kmax
import Theorems.hex_f8.hex_dd.Thm_GlobalTheory_DefiniteClassFinite_herm_one
import Theorems.hex_4f.hex_a9.Thm_GlobalTheory_AdelicU_isCMExt_of_isCMField
import Theorems.hex_c0.hex_b0.Thm_GlobalTheory_Mem_ClassFinite_exists_finset_classes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.DefiniteClassFinite
variable (L : Type) [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.DefiniteClassFinite
theorem _root_.solution (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) :
    ∃ T : Finset (Formalism.AUTREP.GAf L n), ∀ g : Formalism.AUTREP.GAf L n,
      ∃ (γ : ReciprocityTheory.Aut.GQ L n) (t : Formalism.AUTREP.GAf L n) (u : Formalism.AUTREP.GAf L n),
        t ∈ T ∧ u ∈ ReciprocityTheory.Aut.Umax L n ∧ g = (γ : Formalism.AUTREP.GAf L n) * t * u := by
  classical
  obtain ⟨S, hS⟩ := GlobalTheory.Mem.ClassFinite.exists_finset_classes _ L (sig L)
    (GlobalTheory.AdelicU.isCMExt_of_isCMField L) n (Jn L n) (herm_one L n) (Kmax L n) (isOpen_Kmax L n)
  refine ⟨S.image (back L n), fun g => ?_⟩
  obtain ⟨γ, s, hs, k, hk, e⟩ := hS (fwd L n g)
  refine ⟨⟨back L n γ.1, back_mem_GQ L n γ⟩, back L n s, back L n k,
    Finset.mem_image_of_mem _ hs, hk, ?_⟩
  have := congrArg (back L n) e
  rw [back_fwd, back_smul, map_mul, ← mul_assoc] at this
  exact this
end GlobalTheory.DefiniteClassFinite
