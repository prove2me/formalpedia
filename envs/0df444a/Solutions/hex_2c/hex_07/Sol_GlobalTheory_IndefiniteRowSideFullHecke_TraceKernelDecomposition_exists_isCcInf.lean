-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition.exists_isCcInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:23:38.454573+00:00
-- url     : https://prove2.me/submissions/33bb8102-6dd0-4864-a7f5-5a469e99b87b

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_29.hex_e3.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TraceKernelDecomposition
import Theorems.hex_20.hex_bd.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceKernelDecomposition_isCcInf_indicator
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_30.hex_77.Thm_GlobalTheory_Ker_CongTop_adelicUnitary_top_cong
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.Mem.Th
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
theorem _root_.solution (θ : InfF D) (V : HSp D) (hV : V.gram = 1) : ∃ f, IsCcInf θ V f ∧ f 1 = 1 := by
  obtain ⟨K, hK, ho, -, hc⟩ := (GlobalTheory.Ker.CongTop.adelicUnitary_top_cong D V).2.2.2.2.2.2
    (Submodule.span _ (Set.range (Pi.basisFun D.host.E (Fin V.rank)))) 1
    ⟨Submodule.fg_span (Set.finite_range _), by
      rw [Submodule.span_span_of_tower, (Pi.basisFun D.host.E (Fin V.rank)).span_eq]⟩ one_pos
  refine ⟨_, isCcInf_indicator θ V ho (hc hV) fun k hk => (hK k).2 ?_, Set.indicator_of_mem K.one_mem _⟩
  have h1 := (hK 1).1 K.one_mem
  have e : (finHom V k).1 = (finHom V 1).1 := by rw [map_one, show finHom V k = 1 from hk]
  unfold GlobalTheory.Ker.CongK at h1 ⊢
  rw [GlobalTheory.Ker.CongTop.fmt_eq] at h1 ⊢
  rwa [e]
end GlobalTheory.IndefiniteRowSideFullHecke.TraceKernelDecomposition
