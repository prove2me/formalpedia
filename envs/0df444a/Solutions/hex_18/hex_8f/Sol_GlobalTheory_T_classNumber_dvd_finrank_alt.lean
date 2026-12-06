-- Prove2me | solution 1 for GlobalTheory.T.classNumber_dvd_finrank_alt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:07:44.11842+00:00
-- url     : https://prove2.me/submissions/4def5994-ba91-4d86-9d33-aac9642b0383

import Mathlib
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrank
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer
import Definitions.hex_f0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdFinrankStatement
import Theorems.hex_7b.hex_9a.Thm_GlobalTheory_Mem_ClassDvd_classNumber_dvd_finrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
set_option maxHeartbeats 1000000
theorem solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (𝔮 : Ideal (𝓞 K)), 𝔮 ≠ ⊥ → IsRayField K L 𝔮 → classNumber K ∣ Module.finrank K L := by
  first | exact @GlobalTheory.Mem.ClassDvd.classNumber_dvd_finrank | exact GlobalTheory.Mem.ClassDvd.classNumber_dvd_finrank | (intros; apply GlobalTheory.Mem.ClassDvd.classNumber_dvd_finrank <;> assumption)
