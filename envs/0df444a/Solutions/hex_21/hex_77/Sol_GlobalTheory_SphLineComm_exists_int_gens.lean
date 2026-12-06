-- Prove2me | solution 1 for GlobalTheory.SphLineComm.exists_int_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:51:40.635352+00:00
-- url     : https://prove2.me/submissions/814775ef-2d9b-42d9-b0e9-ad9d5f712e94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjNeZero
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_b5.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitQuotientFiniteReps
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.SphLineComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.SphLineComm
theorem _root_.solution {d : ℕ} (L : Submodule (𝓞 E) (Fin d → E)) (hL : L.IsLattice E) :
    ∃ (r : ℕ) (g : Fin r → Fin d → E), (∀ j, g j ∈ L) ∧ ∀ x ∈ L, ∃ c : Fin r → ℤ, ∑ j, c j • g j = x := by
  have hfg : (L.restrictScalars ℤ).FG := hL.fg.restrictScalars
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  refine ⟨r, g, fun j => ?_, fun x hx => ?_⟩
  · have : g j ∈ L.restrictScalars ℤ := hg ▸ Submodule.subset_span ⟨j, rfl⟩
    exact this
  · have : x ∈ Submodule.span ℤ (Set.range g) := hg ▸ hx
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 this
end GlobalTheory.SphLineComm
