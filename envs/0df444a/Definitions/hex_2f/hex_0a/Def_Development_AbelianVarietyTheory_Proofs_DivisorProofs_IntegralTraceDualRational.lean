-- Prove2me | Definitions.hex_2f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTraceDualRational
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTraceDualRational
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:18.291375+00:00
-- url     : https://prove2.me/theorems/2f0a0b7f-6552-5531-95ec-3eab381fada5
-- title:
--   Integral Trace Dual Rational
-- statement:
--   Definitions and structural lemmas for Integral Trace Dual Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralTraceDualRational.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_66.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerate
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_01.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiFinRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
open GlobalTheory.BoxLattice GlobalTheory.EvAdm
noncomputable section
namespace GlobalTheory.BoxLattice.DualRat
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def vec (a : F) (i : κ) (k : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) : κ → F :=
  Pi.single i (a * integralBasis F k)
end GlobalTheory.BoxLattice.DualRat


