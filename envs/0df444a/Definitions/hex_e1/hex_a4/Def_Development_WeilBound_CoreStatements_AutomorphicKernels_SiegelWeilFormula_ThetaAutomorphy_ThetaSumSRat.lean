-- Prove2me | Definitions.hex_e1.hex_a4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaSumSRat
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaSumSRat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:53:17.210608+00:00
-- url     : https://prove2.me/theorems/e1a42988-8b5a-52c7-8821-fee2343c3abf
-- title:
--   Theta Sum SRat
-- statement:
--   Definitions and structural lemmas for Theta Sum SRat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/ThetaSumSRat.lean

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_6c.hex_c6.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalDarbouxFixesThetaDistribution
import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.SiegelWeilFormula.Tauto
end


