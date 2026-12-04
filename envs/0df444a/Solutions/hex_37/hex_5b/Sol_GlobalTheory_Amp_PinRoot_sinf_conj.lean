-- Prove2me | solution 1 for GlobalTheory.Amp.PinRoot.sinf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:45:45.934886+00:00
-- url     : https://prove2.me/submissions/1cb83b35-d32a-414b-9a81-55aa25058c9b

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_50.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RootPatterns
import Definitions.hex_b3.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RootHaarLoc
import Definitions.hex_f5.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGPinLoc
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Definitions.hex_c5.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientHaar_HaarMeasureUniqueness
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalisedMeasureEqProdBesselRootMeasures
import Theorems.hex_ab.hex_ec.Thm_GlobalTheory_Amp_PinRoot_ninf_mul
import Theorems.hex_f6.hex_17.Thm_GlobalTheory_Amp_PinRoot_ninf_inv
import Theorems.hex_17.hex_2d.Thm_Formalism_L2_SG_Pf_Sinf_conj_ninf
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.PinRoot
open Formalism.QuantumDeterminants Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace GlobalTheory.Amp.PinRoot
theorem _root_.solution {a : X.B.I.Ginf} (ha : a ∈ X.SinfU u) {n : X.B.I.Ginf} (hn : n ∈ X.NinfU u) :
    a * n * a⁻¹ ∈ X.NinfU u := by
  obtain ⟨h, hh, m, hm, rfl⟩ := Formalism.L2.SG.Pf.Sinf.levi X u ha
  have hmn : m * n * m⁻¹ ∈ X.NinfU u := ninf_mul X u (ninf_mul X u hm hn) (ninf_inv X u hm)
  have hc := Formalism.L2.SG.Pf.Sinf.conj_ninf X u hh hmn
  have e : h * m * n * (h * m)⁻¹ = h * (m * n * m⁻¹) * h⁻¹ := by group
  rw [e]
  exact hc
end GlobalTheory.Amp.PinRoot
