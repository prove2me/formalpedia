-- Prove2me | Definitions.hex_2a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralComparisonTransportedDivisionLatticeChan
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralComparisonTransportedDivisionLatticeChan
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:19:05.833816+00:00
-- url     : https://prove2.me/theorems/2abc3c9d-ed96-5a35-82eb-eac091195f4f
-- title:
--   Spectral Comparison Transported Division Lattice Chan
-- statement:
--   Definitions and structural lemmas for Spectral Comparison Transported Division Lattice Chan, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpectralComparisonTransportedDivisionLatticeChan.lean

import Mathlib
import Definitions.hex_78.hex_00.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RelabelledWeight
import Definitions.hex_26.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsReOfDiv
import Definitions.hex_7b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinXSpectralRedivisionFullChoices
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultREqReL
import Definitions.hex_4c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvEvHolds
import Definitions.hex_36.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvRowJ
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Mem.R3.Tr Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists Formalism.MainNotions Formalism.L2.Forms Formalism.L2.SG.PackageTie2 MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe GlobalTheory.Mem.Top.Bl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SRe
end GlobalTheory.Mem.SRe
end


