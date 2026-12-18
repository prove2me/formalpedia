-- Prove2me | Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SEta
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SEta
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T10:05:55.016239+00:00
-- url     : https://prove2.me/theorems/2e73b41a-1b27-536a-b231-9639aabede81
-- title:
--   SEta
-- statement:
--   Definitions and structural lemmas for SEta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SEta.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideEigenThetaMatchStatement
import Definitions.hex_5e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaEventuallyAgreesStatement
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarClosedIntegralLatticeAllStatement
import Definitions.hex_e0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentIntegralAllStatement
import Definitions.hex_83.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPlacesSplitAllStatement
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebotarevSplitAllStatement
import Definitions.hex_a6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisRepsCuspidalAllStatement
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
namespace GlobalTheory.StEta
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
end GlobalTheory.StEta
end


