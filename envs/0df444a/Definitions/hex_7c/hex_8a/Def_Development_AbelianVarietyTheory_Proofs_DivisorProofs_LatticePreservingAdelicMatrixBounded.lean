-- Prove2me | Definitions.hex_7c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingAdelicMatrixBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingAdelicMatrixBounded
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:11:51.378687+00:00
-- url     : https://prove2.me/theorems/7c8a5362-329e-5fbe-92a6-10311627a9b2
-- title:
--   Lattice Preserving Adelic Matrix Bounded
-- statement:
--   Definitions and structural lemmas for Lattice Preserving Adelic Matrix Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticePreservingAdelicMatrixBounded.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_f8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatLevel
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_9e.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousTensMap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.EntriesCompact
open PI.UnitaryGroupMassFormula.MeasWCore Formalism.L2.SG.Measures
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end SlopeTestRemainingChoices
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
def intAt (v : Pl F) : Subring (Af F) :=
  (HeightOneSpectrum.adicCompletionIntegers F v).toSubring.comap (evalV F v).toRingHom
end GlobalTheory.EntriesCompact


