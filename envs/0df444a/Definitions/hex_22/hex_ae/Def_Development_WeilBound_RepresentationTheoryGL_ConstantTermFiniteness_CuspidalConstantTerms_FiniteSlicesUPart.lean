-- Prove2me | Definitions.hex_22.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesUPart
-- name    : Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_FiniteSlicesUPart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:48:47.204583+00:00
-- url     : https://prove2.me/theorems/22aeff79-ee16-5c2d-8d02-dfbb3069ab95
-- title:
--   Finite Slices UPart
-- statement:
--   Definitions and structural lemmas for Finite Slices UPart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ConstantTermFiniteness/CuspidalConstantTerms/FiniteSlicesUPart.lean

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_43.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FrameFamilyRightTranslateStatement
import Definitions.hex_e1.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDecompositionUnipotentLeviStatement
import Definitions.hex_a0.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviDecompositionHermitianCentralizerStatement
import Definitions.hex_d7.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLeviStatement
import Definitions.hex_33.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariantStatement
import Definitions.hex_be.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchimedeanIwasawaMinimalParabolicStatement
import Definitions.hex_3a.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_CuspidalConstantTerms_CoeffSpanCompMem
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Rg
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Rg
end


