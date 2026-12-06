-- Prove2me | solution 2 for PositivityTheory.RL.fockEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:09:25.815335+00:00
-- url     : https://prove2.me/submissions/ecfecee1-1df1-4a28-bbd8-972ab969008d

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_26.hex_60.Thm_PositivityTheory_RL_Fock_iota_injective
import Theorems.hex_a1.hex_3d.Thm_PositivityTheory_RL_Fock_Heis_exists_fockMap
import Theorems.hex_86.hex_e0.Thm_PositivityTheory_RL_Fock_exists_heis
import Theorems.hex_28.hex_62.Thm_PositivityTheory_RL_Fock_iota_sumPl
import Theorems.hex_5b.hex_1f.Thm_Formalism_HC_Frame_iota_injective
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
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory.RL
open scoped TensorProduct Matrix Classical
open Fock NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
namespace PositivityTheory.RL
theorem _root_.solution : GlobalTheory.RealLift.DerEx → GlobalTheory.RealLift.FockEx := by
  intro hD F E _ _ _ _ _ σ α β κ _ _ _ _ _ P Q R S ψ τ JA JB d a b A C h hψ hfr
  obtain ⟨H, -, hH⟩ := exists_heis hD d h hψ hfr
  obtain ⟨φ, h1, h2⟩ := H.exists_fockMap
  refine ⟨φ.comp (iota (InfinitePlace F) (Ln P Q R S)).toLinearMap, h1.comp iota_injective, fun u hu c hc T => ?_⟩
  have e := hH u hu c hc (φ (iota (InfinitePlace F) (Ln P Q R S) T))
  rw [h2, ← iota_sumPl] at e
  exact e
end PositivityTheory.RL
