-- Prove2me | solution 1 for GlobalTheory.StabHaar.stabEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:12.017562+00:00
-- url     : https://prove2.me/submissions/03b8d662-98aa-41fc-a826-7efe86c4399e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Theorems.hex_e9.hex_dd.Thm_GlobalTheory_StabHaar_exists_haar_idele
import Theorems.hex_43.hex_45.Thm_GlobalTheory_StabHaar_exists_haar_of_isCompact
import Theorems.hex_be.hex_bf.Thm_GlobalTheory_StabHaar_isClosed_stabK
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_61.hex_de.Thm_GlobalTheory_T_isClosed_adelic_lattice_closure
import Theorems.hex_98.hex_72.Thm_GlobalTheory_T_relatively_compact_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StabHaar
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.StabHaar
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → GlobalTheory.ThK.StabEx := by
  intro _ F E _ _ _ _ _ σ B n X r s hB hX
  have hc : IsCompact ((stabK (σ := σ) B X : Subgroup (UA σ X.J)) : Set (UA σ X.J)) := by
    obtain ⟨C, hC, hsub⟩ := GlobalTheory.T.relatively_compact_stabilizer F E σ B n X r s hB hX
    exact hC.of_isClosed_subset (isClosed_stabK B X (GlobalTheory.T.isClosed_adelic_lattice_closure F E n X hX.lat)) hsub
  obtain ⟨μK, hμK⟩ := exists_haar_of_isCompact _ hc
  obtain ⟨μ, hμ⟩ := exists_haar_idele (F := F) (E := E)
  exact ⟨stabK B X, μK, μ, isStab_stabK B X, hc, hμK, hμ⟩
end GlobalTheory.StabHaar
