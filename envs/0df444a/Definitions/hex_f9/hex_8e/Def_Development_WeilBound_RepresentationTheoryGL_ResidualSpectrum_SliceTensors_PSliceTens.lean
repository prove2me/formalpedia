-- Prove2me | Definitions.hex_f9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTens
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T16:49:15.709487+00:00
-- url     : https://prove2.me/theorems/f98ebf35-fffe-59d9-9bc5-40a19b109c78
-- title:
--   PSlice Tens
-- statement:
--   Definitions and structural lemmas for PSlice Tens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceTens.lean

import Definitions.hex_e3.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceTensA
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_4d.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofiniteOfCapelliMonic
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl
namespace PositivityTheory.Rg.Rs
end PositivityTheory.Rg.Rs
end


