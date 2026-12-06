-- Prove2me | solution 1 for GlobalTheory.FrameCompact.isCompact_frameRange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:08.153523+00:00
-- url     : https://prove2.me/submissions/86040da5-4825-4066-8bf2-50fff9cfc2b2

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoundedSubgroupOfIndefiniteUnitaryEqMaximalCompaStatement
import Definitions.hex_01.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsMaxCompactRealPointsOfOrthonormalFrames
import Theorems.hex_b0.hex_c2.Thm_GlobalTheory_FrameCompact_continuous_comps
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ac.hex_a3.Thm_GlobalTheory_Mem_DerClosed_continuousOn_secInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
noncomputable section
open GlobalTheory GlobalTheory.FrameCompact
open GlobalTheory.SmoothForms Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
  {ε : D.what₂.Tau → Fin V.rank → Bool} {fr : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.FrameCompact
theorem _root_.solution (hθ : IsInfFam θ) (R : RealPoints θ V) (h : IsFrameFam V ε fr) :
    IsCompact ((frameHom R h).range : Set (GA D V)) := by
  have hc : Continuous (frameHom R h) :=
    (GlobalTheory.Mem.DerClosed.continuousOn_secInf hθ V).comp_continuous continuous_comps (comps_unit R h)
  rw [MonoidHom.coe_range]
  exact _root_.isCompact_range hc
end GlobalTheory.FrameCompact
