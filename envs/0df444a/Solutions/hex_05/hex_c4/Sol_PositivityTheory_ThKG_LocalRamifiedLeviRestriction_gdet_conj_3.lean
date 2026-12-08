-- Prove2me | solution 3 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.gdet_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:28:57.886501+00:00
-- url     : https://prove2.me/submissions/a9cc35e4-bd61-4a36-81bb-e790f20d29f6

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ChgApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
open PositivityTheory.KCo PositivityTheory.ThK
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
variable {P g g' : GL (Fin n) k} {Q h h' : GL (Fin d) k} {ν α β : kˣ →* ℂˣ} (s : ℂ) (Φ : Matrix (Fin n) (Fin d) k → ℂ)
  (Y : Matrix (Fin n) (Fin d) k)
theorem solution (b g : GL (Fin n) k) : gdet (b⁻¹ * g * b) = gdet g := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold gdet; first | rfl | omega | ring | norm_num | simp_all | grind)
